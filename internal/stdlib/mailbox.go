package stdlib

import (
	"errors"
	"fmt"
	"sync"
	"sync/atomic"

	"fml/internal/runtime"
)

// ErrMailboxStopped is returned when operating on a stopped or exited MailboxProcessor actor.
var ErrMailboxStopped = errors.New("mailbox actor stopped")

type mailboxEnvelope struct {
	msg     runtime.Value
	replyCh chan runtime.Value
}

var envelopePool = sync.Pool{
	New: func() any {
		return &mailboxEnvelope{}
	},
}

// replyChanPool recycles single-slot reply channels. A channel is ONLY returned
// to this pool after its single reply has been consumed (or if the envelope was
// never sent to the actor), guaranteeing it is empty and unreferenced by any
// replyToken.
var replyChanPool = sync.Pool{
	New: func() any {
		return make(chan runtime.Value, 1)
	},
}

// mailboxReplyToken packs the per-RPC reply state (atomic once guard, channel,
// BuiltinVal, and 2-tuple backing array) into a single compact struct so
// double-reply calls remain permanently idempotent even after ch is recycled.
type mailboxReplyToken struct {
	replied atomic.Bool
	ch      chan runtime.Value
	fn      runtime.BuiltinVal
	pair    [2]runtime.Value
}

func (t *mailboxReplyToken) reply(_ *runtime.VM, rArgs []runtime.Value) (runtime.Value, error) {
	if t.replied.CompareAndSwap(false, true) {
		ch := t.ch
		t.ch = nil
		ch <- runtime.Deref(rArgs[0])
	}
	return runtime.Unit, nil
}

// MailboxActor implements an F# MailboxProcessor actor on a Go goroutine and a
// buffered channel. Each actor keeps an isolated VM state snapshot to avoid
// lock contention and recycles message envelopes with sync.Pool.
type MailboxActor struct {
	ch       chan *mailboxEnvelope
	stopOnce sync.Once
	stopCh   chan struct{}

	errMu   sync.RWMutex
	exitErr error
}

func newMailboxActor(parentVM *runtime.VM, bodyFn runtime.Value) *MailboxActor {
	actor := &MailboxActor{
		ch:     make(chan *mailboxEnvelope, 256),
		stopCh: make(chan struct{}),
	}

	// Snapshot Globals for the actor goroutine so concurrent execution is race-free.
	actorVM := parentVM.CloneForWorker()

	inboxVal := wrapActor(actor)
	go func() {
		defer actor.Stop()
		defer func() {
			if r := recover(); r != nil {
				actor.setExitErr(fmt.Errorf("MailboxProcessor actor panicked: %v", r))
			}
		}()
		if _, err := actorVM.Apply(bodyFn, inboxVal); err != nil {
			actor.setExitErr(err)
		}
	}()
	return actor
}

func (a *MailboxActor) Stop() {
	a.stopOnce.Do(func() {
		close(a.stopCh)
	})
}

func (a *MailboxActor) setExitErr(err error) {
	if err == nil {
		return
	}
	a.errMu.Lock()
	if a.exitErr == nil {
		a.exitErr = err
	}
	a.errMu.Unlock()
}

// ExitErr returns the error or recovered panic that terminated the actor, if any.
func (a *MailboxActor) ExitErr() error {
	a.errMu.RLock()
	err := a.exitErr
	a.errMu.RUnlock()
	return err
}

func (a *MailboxActor) stoppedErr(op string) error {
	if err := a.ExitErr(); err != nil {
		return fmt.Errorf("%s: %w: %w", op, ErrMailboxStopped, err)
	}
	return fmt.Errorf("%s: %w", op, ErrMailboxStopped)
}

func vmCtxDone(vm *runtime.VM) <-chan struct{} {
	if vm != nil && vm.Ctx != nil {
		return vm.Ctx.Done()
	}
	return nil
}

func formatMailboxPayload(any) string { return "<MailboxProcessor>" }

func wrapActor(a *MailboxActor) *runtime.DisposableVal {
	return &runtime.DisposableVal{
		Inner: &runtime.NativeVal{
			Kind:    "MailboxProcessor",
			Payload: a,
			Format:  formatMailboxPayload,
		},
		OnDispose: a.Stop,
	}
}

func unwrapActor(v runtime.Value) (*MailboxActor, error) {
	v = runtime.Deref(v)
	nv, ok := v.(*runtime.NativeVal)
	if !ok || nv.Payload == nil {
		return nil, fmt.Errorf("expected MailboxProcessor actor, got %v", v)
	}
	actor, ok := nv.Payload.(*MailboxActor)
	if !ok {
		return nil, fmt.Errorf("invalid MailboxProcessor payload")
	}
	return actor, nil
}

// RegisterMailbox binds `Mailbox` (`Start`, `Post`, `Receive`, `PostAndAsyncReply`, `Reply`) into vm.
func RegisterMailbox(vm *runtime.VM) {
	mbStart := &runtime.BuiltinVal{
		Name:  "Mailbox.Start",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			actor := newMailboxActor(v, fn)
			return wrapActor(actor), nil
		},
	}

	mbPost := &runtime.BuiltinVal{
		Name:  "Mailbox.Post",
		Arity: 2,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			actor, err := unwrapActor(args[0])
			if err != nil {
				return nil, err
			}
			ctxDone := vmCtxDone(execVM)
			select {
			case <-actor.stopCh:
				return nil, actor.stoppedErr("Mailbox.Post")
			case <-ctxDone:
				return nil, fmt.Errorf("Mailbox.Post: %w", runtime.ErrExecutionCancelled)
			default:
			}
			env := envelopePool.Get().(*mailboxEnvelope)
			env.msg = runtime.Deref(args[1])
			env.replyCh = nil
			select {
			case actor.ch <- env:
				return runtime.Unit, nil
			case <-actor.stopCh:
				env.msg = nil
				env.replyCh = nil
				envelopePool.Put(env)
				return nil, actor.stoppedErr("Mailbox.Post")
			case <-ctxDone:
				env.msg = nil
				env.replyCh = nil
				envelopePool.Put(env)
				return nil, fmt.Errorf("Mailbox.Post: %w", runtime.ErrExecutionCancelled)
			}
		},
	}

	mbReceive := &runtime.BuiltinVal{
		Name:  "Mailbox.Receive",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			actor, err := unwrapActor(args[0])
			if err != nil {
				return nil, err
			}
			ctxDone := vmCtxDone(execVM)
			select {
			case <-actor.stopCh:
				return nil, actor.stoppedErr("Mailbox.Receive")
			case <-ctxDone:
				return nil, fmt.Errorf("Mailbox.Receive: %w", runtime.ErrExecutionCancelled)
			default:
			}
			select {
			case env := <-actor.ch:
				msg := env.msg
				replyCh := env.replyCh
				env.msg = nil
				env.replyCh = nil
				envelopePool.Put(env)
				if replyCh != nil {
					tok := &mailboxReplyToken{ch: replyCh}
					tok.fn = runtime.BuiltinVal{
						Name:  "ReplyChannel.Reply",
						Arity: 1,
						Fn:    tok.reply,
					}
					tok.pair[0] = msg
					tok.pair[1] = &tok.fn
					return runtime.TupleVal{Elems: tok.pair[:]}, nil
				}
				return msg, nil
			case <-actor.stopCh:
				return nil, actor.stoppedErr("Mailbox.Receive")
			case <-ctxDone:
				return nil, fmt.Errorf("Mailbox.Receive: %w", runtime.ErrExecutionCancelled)
			}
		},
	}

	mbPostAndAsyncReply := &runtime.BuiltinVal{
		Name:  "Mailbox.PostAndAsyncReply",
		Arity: 2,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			actor, err := unwrapActor(args[0])
			if err != nil {
				return nil, err
			}
			ctxDone := vmCtxDone(execVM)
			select {
			case <-actor.stopCh:
				return nil, actor.stoppedErr("Mailbox.PostAndAsyncReply")
			case <-ctxDone:
				return nil, fmt.Errorf("Mailbox.PostAndAsyncReply: %w", runtime.ErrExecutionCancelled)
			default:
			}
			msgVal := runtime.Deref(args[1])
			replyCh := replyChanPool.Get().(chan runtime.Value)
			env := envelopePool.Get().(*mailboxEnvelope)
			env.msg = msgVal
			env.replyCh = replyCh
			select {
			case actor.ch <- env:
			case <-actor.stopCh:
				env.msg = nil
				env.replyCh = nil
				envelopePool.Put(env)
				replyChanPool.Put(replyCh)
				return nil, actor.stoppedErr("Mailbox.PostAndAsyncReply")
			case <-ctxDone:
				env.msg = nil
				env.replyCh = nil
				envelopePool.Put(env)
				replyChanPool.Put(replyCh)
				return nil, fmt.Errorf("Mailbox.PostAndAsyncReply: %w", runtime.ErrExecutionCancelled)
			}
			select {
			case reply := <-replyCh:
				replyChanPool.Put(replyCh)
				return reply, nil
			case <-actor.stopCh:
				// The actor may have replied immediately before returning and closing stopCh.
				select {
				case reply := <-replyCh:
					replyChanPool.Put(replyCh)
					return reply, nil
				default:
				}
				return nil, actor.stoppedErr("Mailbox.PostAndAsyncReply")
			case <-ctxDone:
				return nil, fmt.Errorf("Mailbox.PostAndAsyncReply: %w", runtime.ErrExecutionCancelled)
			}
		},
	}

	defineModuleRecord(vm, "Mailbox", map[string]runtime.Value{
		"Start":             mbStart,
		"Post":              mbPost,
		"Receive":           mbReceive,
		"PostAndAsyncReply": mbPostAndAsyncReply,
	})

	replyFn := &runtime.BuiltinVal{
		Name:  "ReplyChannel.Reply",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return v.Apply(runtime.Deref(args[0]), runtime.Deref(args[1]))
		},
	}
	defineModuleRecord(vm, "ReplyChannel", map[string]runtime.Value{
		"Reply": replyFn,
	})
}
