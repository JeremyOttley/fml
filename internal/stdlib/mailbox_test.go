package stdlib

import (
	"testing"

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

		// Post, Receive, and PostAndAsyncReply after Stop return Unit cleanly without blocking.
		if v, err := mbPost.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 1}}); err != nil || v != runtime.Unit {
			t.Fatalf("Post after stop failed: v=%v err=%v", v, err)
		}
		if v, err := mbRecv.Fn(vm, []runtime.Value{actorVal}); err != nil || v != runtime.Unit {
			t.Fatalf("Receive after stop failed: v=%v err=%v", v, err)
		}
		if v, err := mbPostReply.Fn(vm, []runtime.Value{actorVal, runtime.IntVal{V: 2}}); err != nil || v != runtime.Unit {
			t.Fatalf("PostAndAsyncReply after stop failed: v=%v err=%v", v, err)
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
