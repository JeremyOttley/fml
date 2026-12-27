package stdlib

import (
	"context"
	"errors"
	"strings"
	"sync"
	"testing"
	"time"

	"fml/internal/runtime"
)

func TestMailboxProcessor(t *testing.T) {
	t.Parallel()
	// Spawn a stateful accumulator actor that processes 3 Post messages
	// and replies to a final PostAndAsyncReply request.
	src := `
let agent = Mailbox.Start (fn inbox ->
    let rec loop state =
        let m1 = Mailbox.Receive inbox
        let m2 = Mailbox.Receive inbox
        let req = Mailbox.Receive inbox
        let msg = fst req
        let reply = snd req
        reply (state + m1 + m2 + msg)
    in loop 100
)
Mailbox.Post agent 10
Mailbox.Post agent 20
let finalTotal = Mailbox.PostAndAsyncReply agent 30
finalTotal
`
	res := runWithStdlib(t, src)
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 160 {
		t.Fatalf("expected actor reply 160, got %v", res)
	}
}

func TestMailboxStopDisposalAndErrors(t *testing.T) {
	t.Parallel()
	t.Run("stop_unblocks_receive_and_post", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		RegisterMailbox(vm)

		// Start an actor that blocks on Receive, then stop it gracefully via DisposeValue.
		done := make(chan struct{})
		bodyFn := &runtime.BuiltinVal{
			Name:  "actor_body",
			Arity: 1,
			Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
				defer close(done)
				recv := v.Globals[v.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)
				_, _ = recv.Fn(v, []runtime.Value{args[0]})
				return runtime.Unit, nil
			},
		}
		mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
		mbPost := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Post")].(*runtime.BuiltinVal)
		mbPostReply := vm.Globals[vm.Prog.Strings.InternString("Mailbox.PostAndAsyncReply")].(*runtime.BuiltinVal)
		mbRecv := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)

		actorVal, err := mbStart.Fn(vm, []runtime.Value{bodyFn})
		if err != nil {
			t.Fatalf("Mailbox.Start failed: %v", err)
		}
		if s := actorVal.String(); s != "<MailboxProcessor>" {
			t.Fatalf("unexpected actor String(): %q", s)
		}

		// Dispose invokes MailboxActor.Stop() and unblocks the goroutine's Receive.
		runtime.DisposeValue(actorVal)
		runtime.DisposeValue(actorVal) // idempotent
		<-done

		// Post, Receive, and PostAndAsyncReply after Stop return ErrMailboxStopped cleanly without blocking.
		if _, err := mbPost.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 1}}); !errors.Is(err, ErrMailboxStopped) {
			t.Fatalf("Post after stop expected ErrMailboxStopped, got %v", err)
		}
		if _, err := mbRecv.Fn(vm, []runtime.Value{actorVal}); !errors.Is(err, ErrMailboxStopped) {
			t.Fatalf("Receive after stop expected ErrMailboxStopped, got %v", err)
		}
		if _, err := mbPostReply.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 2}}); !errors.Is(err, ErrMailboxStopped) {
			t.Fatalf("PostAndAsyncReply after stop expected ErrMailboxStopped, got %v", err)
		}
	})

	t.Run("unwrap_actor_errors", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		RegisterMailbox(vm)
		badValues := []runtime.Value{
			runtime.IntVal{V: 123},
			&runtime.NativeVal{Kind: "MailboxProcessor", Payload: "wrong-type"},
		}
		for _, fnName := range []string{"Mailbox.Post", "Mailbox.Receive", "Mailbox.PostAndAsyncReply"} {
			fn := vm.Globals[vm.Prog.Strings.InternString(fnName)].(*runtime.BuiltinVal)
			for _, bad := range badValues {
				args := []runtime.Value{bad}
				if fn.Arity == 2 {
					args = append(args, runtime.IntVal{V: 1})
				}
				if _, err := fn.Fn(vm, args); err == nil {
					t.Fatalf("%s expected error for %v", fnName, bad)
				}
			}
		}
	})

	t.Run("let_use_mailbox_auto_disposes", func(t *testing.T) {
		src := `
let run () =
    let use agent = Mailbox.Start (fn inbox ->
        let req = Mailbox.Receive inbox
        let msg = fst req
        let reply = snd req
        reply (msg * 2)
        let _ignored = Mailbox.Receive inbox
        ()
    )
    Mailbox.PostAndAsyncReply agent 21
run ()
`
		res := runWithAllStdlib(t, src)
		if iv, ok := res.(runtime.IntVal); !ok || iv.V != 42 {
			t.Fatalf("expected 42, got %v", res)
		}
	})

	t.Run("reply_channel_module_and_failwith", func(t *testing.T) {
		src := `
let actor = Mailbox.Start (fn inbox ->
    let req = Mailbox.Receive inbox
    let v = fst req
    let ch = snd req
    ReplyChannel.Reply ch (v + 10)
)
let a = Mailbox.PostAndAsyncReply actor 32
let b = try failwith "boom" with | Failure msg -> if msg = "boom" then 1 else 0
let c = List.reduce (fn x y -> x + y) [1; 2; 3]
let d = Option.get (Some 4)
a + b + c + d
`
		res := runWithAllStdlib(t, src)
		// 42 + 1 + 6 + 4 = 53
		if iv, ok := res.(runtime.IntVal); !ok || iv.V != 53 {
			t.Fatalf("expected 53, got %v", res)
		}
	})
}

func TestMailboxActorExitErrorAndPanicUnblocksReply(t *testing.T) {
	t.Parallel()

	runWithDeadline := func(t *testing.T, fn func() (runtime.Value, error)) (runtime.Value, error) {
		t.Helper()
		type result struct {
			v   runtime.Value
			err error
		}
		ch := make(chan result, 1)
		go func() {
			v, err := fn()
			ch <- result{v: v, err: err}
		}()
		select {
		case r := <-ch:
			return r.v, r.err
		case <-time.After(2 * time.Second):
			t.Fatalf("deadlock: operation did not complete within 2s")
			return nil, nil
		}
	}

	t.Run("normal_exit_before_reply_returns_error", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		RegisterMailbox(vm)
		mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
		mbRecv := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)
		mbPostReply := vm.Globals[vm.Prog.Strings.InternString("Mailbox.PostAndAsyncReply")].(*runtime.BuiltinVal)

		bodyFn := &runtime.BuiltinVal{
			Name:  "exit_without_reply",
			Arity: 1,
			Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
				_, _ = mbRecv.Fn(v, []runtime.Value{args[0]})
				// Exit normally without calling reply.
				return runtime.Unit, nil
			},
		}
		actorVal, err := mbStart.Fn(vm, []runtime.Value{bodyFn})
		if err != nil {
			t.Fatalf("Mailbox.Start failed: %v", err)
		}
		_, err = runWithDeadline(t, func() (runtime.Value, error) {
			return mbPostReply.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 1}})
		})
		if !errors.Is(err, ErrMailboxStopped) {
			t.Fatalf("expected ErrMailboxStopped when actor exits without replying, got %v", err)
		}
	})

	t.Run("actor_error_before_reply_propagates_error", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		RegisterMailbox(vm)
		mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
		mbRecv := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)
		mbPostReply := vm.Globals[vm.Prog.Strings.InternString("Mailbox.PostAndAsyncReply")].(*runtime.BuiltinVal)

		bodyFn := &runtime.BuiltinVal{
			Name:  "error_without_reply",
			Arity: 1,
			Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
				_, _ = mbRecv.Fn(v, []runtime.Value{args[0]})
				return nil, errors.New("actor-boom")
			},
		}
		actorVal, err := mbStart.Fn(vm, []runtime.Value{bodyFn})
		if err != nil {
			t.Fatalf("Mailbox.Start failed: %v", err)
		}
		_, err = runWithDeadline(t, func() (runtime.Value, error) {
			return mbPostReply.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 1}})
		})
		if !errors.Is(err, ErrMailboxStopped) || !strings.Contains(err.Error(), "actor-boom") {
			t.Fatalf("expected ErrMailboxStopped containing 'actor-boom', got %v", err)
		}
	})

	t.Run("actor_panic_recovered_and_unblocks_reply", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		RegisterMailbox(vm)
		mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
		mbRecv := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)
		mbPostReply := vm.Globals[vm.Prog.Strings.InternString("Mailbox.PostAndAsyncReply")].(*runtime.BuiltinVal)

		bodyFn := &runtime.BuiltinVal{
			Name:  "panic_without_reply",
			Arity: 1,
			Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
				_, _ = mbRecv.Fn(v, []runtime.Value{args[0]})
				panic("actor-panic-boom")
			},
		}
		actorVal, err := mbStart.Fn(vm, []runtime.Value{bodyFn})
		if err != nil {
			t.Fatalf("Mailbox.Start failed: %v", err)
		}
		_, err = runWithDeadline(t, func() (runtime.Value, error) {
			return mbPostReply.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 1}})
		})
		if !errors.Is(err, ErrMailboxStopped) || !strings.Contains(err.Error(), "actor-panic-boom") {
			t.Fatalf("expected ErrMailboxStopped containing 'actor-panic-boom', got %v", err)
		}
	})

	t.Run("fml_failwith_in_actor_caught_by_try_with", func(t *testing.T) {
		src := `
let actor = Mailbox.Start (fn inbox ->
    let _req = Mailbox.Receive inbox
    failwith "fml-actor-crash"
)
try
    let _res = Mailbox.PostAndAsyncReply actor 1
    "unexpected"
with
| Failure msg -> msg
`
		res := runWithAllStdlib(t, src)
		sv, ok := res.(runtime.StringVal)
		if !ok || !strings.Contains(sv.V, "fml-actor-crash") {
			t.Fatalf("expected Failure message containing 'fml-actor-crash', got %v", res)
		}
	})
}

func TestMailboxDoubleReplyNoDeadlock(t *testing.T) {
	t.Parallel()
	src := `
let use agent = Mailbox.Start (fn inbox ->
    let rec loop () =
        let req = Mailbox.Receive inbox
        let msg = fst req
        let reply = snd req
        reply (msg + 1)
        reply (msg + 999)
        ReplyChannel.Reply reply (msg + 888)
        loop ()
    in loop ()
)
let a = Mailbox.PostAndAsyncReply agent 10
let b = Mailbox.PostAndAsyncReply agent 20
(a, b)
`
	done := make(chan runtime.Value, 1)
	go func() {
		done <- runWithAllStdlib(t, src)
	}()
	select {
	case res := <-done:
		if res.String() != "(11, 21)" {
			t.Fatalf("expected (11, 21), got %v", res)
		}
	case <-time.After(2 * time.Second):
		t.Fatalf("deadlock: double ReplyChannel.Reply blocked")
	}
}

func TestMailboxContextCancellation(t *testing.T) {
	t.Parallel()

	t.Run("receive_unblocks_on_ctx_cancel", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		ctx, cancel := context.WithCancel(context.Background())
		vm.SetContext(ctx)
		RegisterMailbox(vm)
		mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
		mbRecv := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)

		// Actor that stays idle without receiving; we call Receive directly on vm.
		blockCh := make(chan struct{})
		defer close(blockCh)
		actorVal, err := mbStart.Fn(vm, []runtime.Value{&runtime.BuiltinVal{
			Name:  "idle",
			Arity: 1,
			Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
				<-blockCh
				return runtime.Unit, nil
			},
		}})
		if err != nil {
			t.Fatalf("Mailbox.Start failed: %v", err)
		}
		defer runtime.DisposeValue(actorVal)

		errCh := make(chan error, 1)
		go func() {
			_, err := mbRecv.Fn(vm, []runtime.Value{actorVal})
			errCh <- err
		}()
		time.Sleep(20 * time.Millisecond)
		cancel()
		select {
		case err := <-errCh:
			if !errors.Is(err, runtime.ErrExecutionCancelled) {
				t.Fatalf("expected ErrExecutionCancelled, got %v", err)
			}
		case <-time.After(2 * time.Second):
			t.Fatalf("deadlock: Receive did not honor vm.Ctx cancellation")
		}
	})

	t.Run("post_and_async_reply_unblocks_on_ctx_cancel", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		ctx, cancel := context.WithCancel(context.Background())
		vm.SetContext(ctx)
		RegisterMailbox(vm)
		mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
		mbRecv := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)
		mbPostReply := vm.Globals[vm.Prog.Strings.InternString("Mailbox.PostAndAsyncReply")].(*runtime.BuiltinVal)

		blockCh := make(chan struct{})
		defer close(blockCh)
		actorVal, err := mbStart.Fn(vm, []runtime.Value{&runtime.BuiltinVal{
			Name:  "never_reply",
			Arity: 1,
			Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
				_, _ = mbRecv.Fn(v, []runtime.Value{args[0]})
				<-blockCh
				return runtime.Unit, nil
			},
		}})
		if err != nil {
			t.Fatalf("Mailbox.Start failed: %v", err)
		}
		defer runtime.DisposeValue(actorVal)

		errCh := make(chan error, 1)
		go func() {
			_, err := mbPostReply.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 7}})
			errCh <- err
		}()
		time.Sleep(20 * time.Millisecond)
		cancel()
		select {
		case err := <-errCh:
			if !errors.Is(err, runtime.ErrExecutionCancelled) {
				t.Fatalf("expected ErrExecutionCancelled, got %v", err)
			}
		case <-time.After(2 * time.Second):
			t.Fatalf("deadlock: PostAndAsyncReply did not honor vm.Ctx cancellation")
		}
	})

	t.Run("post_on_full_queue_unblocks_on_ctx_cancel", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		ctx, cancel := context.WithCancel(context.Background())
		vm.SetContext(ctx)
		RegisterMailbox(vm)
		mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
		mbPost := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Post")].(*runtime.BuiltinVal)

		blockCh := make(chan struct{})
		defer close(blockCh)
		actorVal, err := mbStart.Fn(vm, []runtime.Value{&runtime.BuiltinVal{
			Name:  "never_drain",
			Arity: 1,
			Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
				<-blockCh
				return runtime.Unit, nil
			},
		}})
		if err != nil {
			t.Fatalf("Mailbox.Start failed: %v", err)
		}
		defer runtime.DisposeValue(actorVal)

		// Fill the 256-slot buffer so the next Post blocks.
		for i := 0; i < 256; i++ {
			if _, err := mbPost.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: int64(i)}}); err != nil {
				t.Fatalf("Post %d failed: %v", i, err)
			}
		}

		errCh := make(chan error, 1)
		go func() {
			_, err := mbPost.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 999}})
			errCh <- err
		}()
		time.Sleep(20 * time.Millisecond)
		cancel()
		select {
		case err := <-errCh:
			if !errors.Is(err, runtime.ErrExecutionCancelled) {
				t.Fatalf("expected ErrExecutionCancelled, got %v", err)
			}
		case <-time.After(2 * time.Second):
			t.Fatalf("deadlock: Post did not honor vm.Ctx cancellation")
		}
	})
}

func TestM5F11MailboxPooledReplySafety(t *testing.T) {
	t.Parallel()
	vm := newMinimalStdlibVM()
	RegisterMailbox(vm)
	mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
	mbRecv := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)
	mbPostReply := vm.Globals[vm.Prog.Strings.InternString("Mailbox.PostAndAsyncReply")].(*runtime.BuiltinVal)

	// Actor that echoes msg*10 and deliberately double-replies on EVERY request to
	// verify pooled reply channels can never be corrupted by duplicate reply calls.
	bodyFn := &runtime.BuiltinVal{
		Name:  "double_reply_echo",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			for {
				reqVal, err := mbRecv.Fn(v, []runtime.Value{args[0]})
				if err != nil {
					return runtime.Unit, nil
				}
				tup := reqVal.(runtime.TupleVal)
				msg := tup.Elems[0].(runtime.IntVal).V
				replyFn := tup.Elems[1]
				if _, err := v.Apply(replyFn, runtime.IntVal{V: msg * 10}); err != nil {
					return nil, err
				}
				// Second reply must be a permanent no-op even after caller recycles replyCh.
				_, _ = v.Apply(replyFn, runtime.IntVal{V: -999999})
			}
		},
	}

	actorVal, err := mbStart.Fn(vm, []runtime.Value{bodyFn})
	if err != nil {
		t.Fatalf("Mailbox.Start failed: %v", err)
	}
	defer runtime.DisposeValue(actorVal)

	// 8 concurrent callers performing 100 RPCs each (800 total RPCs).
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			wVM := vm.CloneForWorker()
			for i := 1; i <= 100; i++ {
				in := int64(id*1000 + i)
				got, err := mbPostReply.Fn(wVM, []runtime.Value{actorVal, runtime.IntVal{V: in}})
				if err != nil {
					t.Errorf("goroutine %d rpc %d failed: %v", id, i, err)
					return
				}
				if iv, ok := got.(runtime.IntVal); !ok || iv.V != in*10 {
					t.Errorf("goroutine %d rpc %d cross-talk/corruption: got %v want %d", id, i, got, in*10)
					return
				}
			}
		}(g)
	}
	wg.Wait()
}

func BenchmarkM5F11MailboxPostAndAsyncReply(b *testing.B) {
	vm := newMinimalStdlibVM()
	RegisterMailbox(vm)
	mbStart := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Start")].(*runtime.BuiltinVal)
	mbRecv := vm.Globals[vm.Prog.Strings.InternString("Mailbox.Receive")].(*runtime.BuiltinVal)
	mbPostReply := vm.Globals[vm.Prog.Strings.InternString("Mailbox.PostAndAsyncReply")].(*runtime.BuiltinVal)

	bodyFn := &runtime.BuiltinVal{
		Name:  "bench_echo",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			recvArgs := []runtime.Value{args[0]}
			for {
				reqVal, err := mbRecv.Fn(v, recvArgs)
				if err != nil {
					return runtime.Unit, nil
				}
				tup := reqVal.(runtime.TupleVal)
				if _, err := v.Apply(tup.Elems[1], tup.Elems[0]); err != nil {
					return nil, err
				}
			}
		},
	}

	actorVal, err := mbStart.Fn(vm, []runtime.Value{bodyFn})
	if err != nil {
		b.Fatalf("Mailbox.Start failed: %v", err)
	}
	defer runtime.DisposeValue(actorVal)

	callArgs := []runtime.Value{actorVal, runtime.IntVal{V: 7}}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := mbPostReply.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}
