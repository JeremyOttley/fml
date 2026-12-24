package stdlib

import (
	"context"
	"errors"
	"io"
	"reflect"
	"strings"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/types"
)

func wp14NewVM() *runtime.VM {
	prog := ir.NewProgram(64, nil)
	vm := runtime.NewVM(prog)
	vm.Stdout = io.Discard
	RegisterAll(vm)
	return vm
}

func wp14GetMember(t *testing.T, vm *runtime.VM, modName, fieldName string) runtime.Value {
	t.Helper()
	sym := vm.Prog.Strings.InternString(modName + "." + fieldName)
	v, ok := vm.Globals[sym]
	if !ok {
		t.Fatalf("member %s.%s not registered", modName, fieldName)
	}
	return v
}

func wp14Call(vm *runtime.VM, fn runtime.Value, args ...runtime.Value) (runtime.Value, error) {
	cur := fn
	var err error
	for _, a := range args {
		cur, err = vm.Apply(cur, a)
		if err != nil {
			return nil, err
		}
	}
	return cur, nil
}

func wp14RunFML(t *testing.T, src string) (runtime.Value, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		return nil, err
	}
	chk := types.NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	if _, err := chk.Infer(root); err != nil {
		return nil, err
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	ir.Optimize(prog)
	vm := runtime.NewVM(prog)
	vm.Stdout = io.Discard
	RegisterAll(vm)
	return vm.Run()
}

// TestWP14_FormatAllOpaquePayloads verifies string()/NativeVal.String() on every
// opaque stdlib type so all format*Payload helpers are exercised and well-formed.
func TestWP14_FormatAllOpaquePayloads(t *testing.T) {
	t.Parallel()

	src := `
let a = Async.Return 42
let ch = Chan.create 1
let sc = Chan.onDefault (fn () -> 0)
let d = Format.text "hello"
let sq = Seq.ofList [1; 2; 3]
let mp = Map.add "k" 1 Map.empty
let st = Set.add 1 Set.empty
let mb = Mailbox.Start (fn self -> ignore self)
(string a, string sc, string d, string sq, string mp, string st, string mb)
`
	val, err := wp14RunFML(t, src)
	if err != nil {
		t.Fatalf("wp14RunFML failed: %v", err)
	}
	tup, ok := runtime.Deref(val).(runtime.TupleVal)
	if !ok || len(tup.Elems) != 7 {
		t.Fatalf("expected 7-tuple, got %T (%v)", val, val)
	}
	wantSubstr := []string{"<async>", "<SelectCase>", "hello", "<seq>", "map[count=1]", "set[count=1]", "<MailboxProcessor>"}
	for i, want := range wantSubstr {
		got := runtime.Deref(tup.Elems[i]).(runtime.StringVal).V
		if !strings.Contains(got, want) {
			t.Errorf("elem %d: got %q, want substring %q", i, got, want)
		}
	}
}

// TestWP14_ChanSelectEdgeAndNegativePaths exercises closed-channel select,
// default/timeout/cancel/retry paths, safeReflectSelect panic recovery, and receiver errors.
func TestWP14_ChanSelectEdgeAndNegativePaths(t *testing.T) {
	t.Parallel()

	vm := wp14NewVM()
	chanCreate := wp14GetMember(t, vm, "Chan", "create")
	chanSend := wp14GetMember(t, vm, "Chan", "send")
	chanTrySend := wp14GetMember(t, vm, "Chan", "trySend")
	chanRecv := wp14GetMember(t, vm, "Chan", "receive")
	chanRecvOpt := wp14GetMember(t, vm, "Chan", "receiveOption")
	chanTryRecv := wp14GetMember(t, vm, "Chan", "tryReceive")
	chanClose := wp14GetMember(t, vm, "Chan", "close")
	chanIsClosed := wp14GetMember(t, vm, "Chan", "isClosed")
	chanLen := wp14GetMember(t, vm, "Chan", "len")
	chanCap := wp14GetMember(t, vm, "Chan", "cap")
	chanOnRecv := wp14GetMember(t, vm, "Chan", "onReceive")
	chanOnRecvOpt := wp14GetMember(t, vm, "Chan", "onReceiveOption")
	chanOnSend := wp14GetMember(t, vm, "Chan", "onSend")
	chanOnTimeout := wp14GetMember(t, vm, "Chan", "onTimeout")
	chanOnDefault := wp14GetMember(t, vm, "Chan", "onDefault")
	chanSelect := wp14GetMember(t, vm, "Chan", "select")

	// Chan.create unit (unbuffered) and invalid arg
	unbuf, err := wp14Call(vm, chanCreate, runtime.Unit)
	if err != nil {
		t.Fatalf("Chan.create (): %v", err)
	}
	if capV, err := wp14Call(vm, chanCap, unbuf); err != nil || capV.(runtime.IntVal).V != 0 {
		t.Errorf("unbuffered cap = (%v, %v)", capV, err)
	}
	if _, err := wp14Call(vm, chanCreate, runtime.StringVal{V: "bad"}); err == nil {
		t.Errorf("expected error for Chan.create \"bad\"")
	}

	// Receiver type error checks across Chan.*
	bad := runtime.IntVal{V: 123}
	if _, err := wp14Call(vm, chanSend, bad, runtime.IntVal{V: 1}); err == nil {
		t.Errorf("expected error for Chan.send bad receiver")
	}
	if _, err := wp14Call(vm, chanTrySend, bad, runtime.IntVal{V: 1}); err == nil {
		t.Errorf("expected error for Chan.trySend bad receiver")
	}
	if _, err := wp14Call(vm, chanRecv, bad); err == nil {
		t.Errorf("expected error for Chan.receive bad receiver")
	}
	if _, err := wp14Call(vm, chanRecvOpt, bad); err == nil {
		t.Errorf("expected error for Chan.receiveOption bad receiver")
	}
	if _, err := wp14Call(vm, chanTryRecv, bad); err == nil {
		t.Errorf("expected error for Chan.tryReceive bad receiver")
	}
	if _, err := wp14Call(vm, chanClose, bad); err == nil {
		t.Errorf("expected error for Chan.close bad receiver")
	}
	if _, err := wp14Call(vm, chanIsClosed, bad); err == nil {
		t.Errorf("expected error for Chan.isClosed bad receiver")
	}
	if _, err := wp14Call(vm, chanLen, bad); err == nil {
		t.Errorf("expected error for Chan.len bad receiver")
	}
	if _, err := wp14Call(vm, chanCap, bad); err == nil {
		t.Errorf("expected error for Chan.cap bad receiver")
	}
	if _, err := wp14Call(vm, chanOnRecv, bad, runtime.Unit); err == nil {
		t.Errorf("expected error for Chan.onReceive bad receiver")
	}
	if _, err := wp14Call(vm, chanOnRecvOpt, bad, runtime.Unit); err == nil {
		t.Errorf("expected error for Chan.onReceiveOption bad receiver")
	}
	if _, err := wp14Call(vm, chanOnSend, bad, runtime.Unit, runtime.Unit); err == nil {
		t.Errorf("expected error for Chan.onSend bad receiver")
	}
	if _, err := wp14Call(vm, chanOnTimeout, runtime.StringVal{V: "bad"}, runtime.Unit); err == nil {
		t.Errorf("expected error for Chan.onTimeout non-int")
	}

	idHandler := &runtime.BuiltinVal{
		Name:  "id",
		Arity: 1,
		Fn:    func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) { return args[0], nil },
	}
	constHandler := func(n int64) runtime.Value {
		return &runtime.BuiltinVal{
			Name:  "const",
			Arity: 1,
			Fn:    func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) { return runtime.IntVal{V: n}, nil },
		}
	}

	// Chan.select negative inputs: non-list, empty list, bad SelectCase, nil SelectCase payload, multiple defaults
	if _, err := wp14Call(vm, chanSelect, runtime.IntVal{V: 1}); err == nil {
		t.Errorf("expected error for non-list Chan.select")
	}
	if _, err := wp14Call(vm, chanSelect, runtime.EmptyList); err == nil {
		t.Errorf("expected error for empty Chan.select")
	}
	if _, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{runtime.IntVal{V: 1}})); err == nil {
		t.Errorf("expected error for non-SelectCase in Chan.select")
	}
	badSC := &runtime.NativeVal{Kind: "SelectCase", Payload: (*chanSelectCase)(nil)}
	if _, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{badSC})); err == nil {
		t.Errorf("expected error for nil SelectCase payload")
	}
	def1, _ := wp14Call(vm, chanOnDefault, constHandler(1))
	def2, _ := wp14Call(vm, chanOnDefault, constHandler(2))
	if _, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{def1, def2})); err == nil {
		t.Errorf("expected error for multiple onDefault cases")
	}

	// Closed channel: onSend only -> ErrChanClosed; onSend + onDefault -> default wins
	closedCh := runtime.NewChanVal(1)
	closedCh.Close()
	sendClosedCase, _ := wp14Call(vm, chanOnSend, closedCh, runtime.IntVal{V: 7}, constHandler(77))
	if _, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{sendClosedCase})); !errors.Is(err, runtime.ErrChanClosed) {
		t.Errorf("expected ErrChanClosed for closed-only onSend, got %v", err)
	}
	if res, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{sendClosedCase, def1})); err != nil || res.(runtime.IntVal).V != 1 {
		t.Errorf("expected default on closed onSend + onDefault, got (%v, %v)", res, err)
	}

	// Closed channel: onReceive -> ErrChanClosed; onReceiveOption -> None
	recvClosedCase, _ := wp14Call(vm, chanOnRecv, closedCh, idHandler)
	if _, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{recvClosedCase})); !errors.Is(err, runtime.ErrChanClosed) {
		t.Errorf("expected ErrChanClosed for closed onReceive, got %v", err)
	}
	recvOptClosedCase, _ := wp14Call(vm, chanOnRecvOpt, closedCh, idHandler)
	resOpt, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{recvOptClosedCase}))
	if err != nil {
		t.Fatalf("closed onReceiveOption failed: %v", err)
	}
	if adt, ok := resOpt.(runtime.ADTVal); !ok || adt.TagName != "None" {
		t.Errorf("expected None for closed onReceiveOption, got %v", resOpt)
	}

	// Open channel: onReceiveOption receives Some(val)
	openBuf := runtime.NewChanVal(1)
	_ = openBuf.TrySend(runtime.IntVal{V: 55})
	recvOptOpen, _ := wp14Call(vm, chanOnRecvOpt, openBuf, idHandler)
	resSome, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{recvOptOpen}))
	if err != nil {
		t.Fatalf("open onReceiveOption failed: %v", err)
	}
	if adt, ok := resSome.(runtime.ADTVal); !ok || adt.TagName != "Some" || adt.Payload.(runtime.IntVal).V != 55 {
		t.Errorf("expected Some 55, got %v", resSome)
	}

	// Timeout <= 0 (closedSignalCh immediate) and positive timeout (timer)
	blockCh := runtime.NewChanVal(0)
	recvBlock, _ := wp14Call(vm, chanOnRecv, blockCh, idHandler)
	zeroTimeout, _ := wp14Call(vm, chanOnTimeout, runtime.IntVal{V: 0}, constHandler(9))
	if res, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{recvBlock, zeroTimeout})); err != nil || res.(runtime.IntVal).V != 9 {
		t.Errorf("expected zero timeout result 9, got (%v, %v)", res, err)
	}
	shortTimeout, _ := wp14Call(vm, chanOnTimeout, runtime.IntVal{V: 5}, constHandler(10))
	if res, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{recvBlock, shortTimeout})); err != nil || res.(runtime.IntVal).V != 10 {
		t.Errorf("expected 5ms timeout result 10, got (%v, %v)", res, err)
	}

	// Concurrent close while blocked in onSend -> triggers closedStart..closedEnd retry branch
	closingCh := runtime.NewChanVal(0)
	sendClosing, _ := wp14Call(vm, chanOnSend, closingCh, runtime.IntVal{V: 1}, constHandler(11))
	go func() {
		time.Sleep(5 * time.Millisecond)
		closingCh.Close()
	}()
	if _, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{sendClosing})); !errors.Is(err, runtime.ErrChanClosed) {
		t.Errorf("expected ErrChanClosed after concurrent close during onSend, got %v", err)
	}

	// Cancelled vm.Ctx in Chan.select, Chan.receive, Chan.receiveOption
	cancelCtx, cancel := context.WithCancel(context.Background())
	cancel()
	vm.Ctx = cancelCtx
	if _, err := wp14Call(vm, chanSelect, runtime.SliceToList([]runtime.Value{recvBlock})); !errors.Is(err, runtime.ErrExecutionCancelled) {
		t.Errorf("expected ErrExecutionCancelled in Chan.select, got %v", err)
	}
	if _, err := wp14Call(vm, chanRecv, blockCh); !errors.Is(err, runtime.ErrExecutionCancelled) {
		t.Errorf("expected ErrExecutionCancelled in Chan.receive, got %v", err)
	}
	if _, err := wp14Call(vm, chanRecvOpt, blockCh); !errors.Is(err, runtime.ErrExecutionCancelled) {
		t.Errorf("expected ErrExecutionCancelled in Chan.receiveOption, got %v", err)
	}
	vm.Ctx = nil

	// safeReflectSelect panic recovery (direct send on a closed Go channel panics inside reflect.Select)
	rawClosed := make(chan int)
	close(rawClosed)
	_, _, _, recErr := safeReflectSelect([]reflect.SelectCase{{
		Dir:  reflect.SelectSend,
		Chan: reflect.ValueOf(rawClosed),
		Send: reflect.ValueOf(1),
	}})
	if !errors.Is(recErr, runtime.ErrChanClosed) {
		t.Errorf("expected recovered ErrChanClosed from safeReflectSelect, got %v", recErr)
	}
}

// TestWP14_AsyncEdgeAndErrorPaths exercises Async error propagation, cancellation,
// panic recovery, Async.Sleep (nil/cancelled/bad arg), Async.Start, and builder errors.
func TestWP14_AsyncEdgeAndErrorPaths(t *testing.T) {
	t.Parallel()

	vm := wp14NewVM()
	asyncBind := wp14GetMember(t, vm, "async", "Bind")
	asyncReturnFrom := wp14GetMember(t, vm, "async", "ReturnFrom")
	asyncZero := wp14GetMember(t, vm, "async", "Zero")
	asyncDelay := wp14GetMember(t, vm, "async", "Delay")
	asyncRunSync := wp14GetMember(t, vm, "Async", "RunSynchronously")
	asyncParallel := wp14GetMember(t, vm, "Async", "Parallel")
	asyncSleep := wp14GetMember(t, vm, "Async", "Sleep")
	asyncStart := wp14GetMember(t, vm, "Async", "Start")
	asyncReturn := wp14GetMember(t, vm, "Async", "Return")

	boomTask := wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
		return nil, errors.New("boom")
	})
	panicTask := wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
		panic("kaboom")
	})
	failFn := &runtime.BuiltinVal{
		Name:  "failFn",
		Arity: 1,
		Fn:    func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) { return nil, errors.New("cont-err") },
	}
	okVal, _ := wp14Call(vm, asyncReturn, runtime.IntVal{V: 7})

	// async.Bind error in first task and in continuation
	b1, _ := wp14Call(vm, asyncBind, boomTask, failFn)
	if _, err := wp14Call(vm, asyncRunSync, b1); err == nil || !strings.Contains(err.Error(), "boom") {
		t.Errorf("expected boom from async.Bind, got %v", err)
	}
	b2, _ := wp14Call(vm, asyncBind, okVal, failFn)
	if _, err := wp14Call(vm, asyncRunSync, b2); err == nil || !strings.Contains(err.Error(), "cont-err") {
		t.Errorf("expected cont-err from async.Bind, got %v", err)
	}

	// async.ReturnFrom, async.Zero, async.Delay error
	rf, _ := wp14Call(vm, asyncReturnFrom, okVal)
	if v, err := wp14Call(vm, asyncRunSync, rf); err != nil || v.(runtime.IntVal).V != 7 {
		t.Errorf("ReturnFrom = (%v, %v)", v, err)
	}
	z, _ := wp14Call(vm, asyncZero, runtime.Unit)
	if v, err := wp14Call(vm, asyncRunSync, z); err != nil || v != runtime.Unit {
		t.Errorf("Zero = (%v, %v)", v, err)
	}
	dl, _ := wp14Call(vm, asyncDelay, failFn)
	if _, err := wp14Call(vm, asyncRunSync, dl); err == nil {
		t.Errorf("expected error from async.Delay")
	}

	// Async.Sleep: non-int error, ms <= 0, nil ctx short sleep, cancelled ctx
	if _, err := wp14Call(vm, asyncSleep, runtime.StringVal{V: "bad"}); err == nil {
		t.Errorf("expected error for Async.Sleep non-int")
	}
	sl0, _ := wp14Call(vm, asyncSleep, runtime.IntVal{V: 0})
	if _, err := wp14Call(vm, asyncRunSync, sl0); err != nil {
		t.Errorf("Async.Sleep 0 failed: %v", err)
	}
	vm.Ctx = nil
	sl1, _ := wp14Call(vm, asyncSleep, runtime.IntVal{V: 1})
	if _, err := wp14Call(vm, asyncRunSync, sl1); err != nil {
		t.Errorf("Async.Sleep 1 (nil ctx) failed: %v", err)
	}
	cancelCtx, cancel := context.WithCancel(context.Background())
	cancel()
	vm.Ctx = cancelCtx
	slLong, _ := wp14Call(vm, asyncSleep, runtime.IntVal{V: 5000})
	if _, err := wp14Call(vm, asyncRunSync, slLong); !errors.Is(err, runtime.ErrExecutionCancelled) {
		t.Errorf("expected ErrExecutionCancelled for cancelled Async.Sleep, got %v", err)
	}
	vm.Ctx = nil

	// Async.Parallel: non-list error, error cancels sibling sleep, panic recovery
	if _, err := wp14Call(vm, asyncParallel, runtime.IntVal{V: 1}); err == nil {
		t.Errorf("expected error for Async.Parallel non-list")
	}
	parErr, _ := wp14Call(vm, asyncParallel, runtime.SliceToList([]runtime.Value{boomTask, slLong}))
	if _, err := wp14Call(vm, asyncRunSync, parErr); err == nil || !strings.Contains(err.Error(), "boom") {
		t.Errorf("expected boom from Async.Parallel, got %v", err)
	}
	parPanic, _ := wp14Call(vm, asyncParallel, runtime.SliceToList([]runtime.Value{panicTask}))
	if _, err := wp14Call(vm, asyncRunSync, parPanic); err == nil || !strings.Contains(err.Error(), "kaboom") {
		t.Errorf("expected recovered panic from Async.Parallel, got %v", err)
	}

	// Async.Start with error and panic (synchronized with done channels)
	done1 := make(chan struct{})
	done2 := make(chan struct{})
	bgErrTask := wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
		defer close(done1)
		return nil, errors.New("bg-err")
	})
	bgPanicTask := wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
		defer close(done2)
		panic("bg-panic")
	})
	if _, err := wp14Call(vm, asyncStart, bgErrTask); err != nil {
		t.Fatalf("Async.Start errTask: %v", err)
	}
	if _, err := wp14Call(vm, asyncStart, bgPanicTask); err != nil {
		t.Fatalf("Async.Start panicTask: %v", err)
	}
	<-done1
	<-done2
}

// TestWP14_DictAndStringBuilderErrors covers capacity constructors, non-string appends,
// and bad-receiver errors on every Dict and StringBuilder method.
func TestWP14_DictAndStringBuilderErrors(t *testing.T) {
	t.Parallel()

	vm := wp14NewVM()

	// Dict
	dCreate := wp14GetMember(t, vm, "Dict", "create")
	dAdd := wp14GetMember(t, vm, "Dict", "add")
	dSet := wp14GetMember(t, vm, "Dict", "set")
	dTryFind := wp14GetMember(t, vm, "Dict", "tryFind")
	dGet := wp14GetMember(t, vm, "Dict", "get")
	dRemove := wp14GetMember(t, vm, "Dict", "remove")
	dContains := wp14GetMember(t, vm, "Dict", "containsKey")
	dCount := wp14GetMember(t, vm, "Dict", "count")
	dClear := wp14GetMember(t, vm, "Dict", "clear")
	dKeys := wp14GetMember(t, vm, "Dict", "keys")
	dValues := wp14GetMember(t, vm, "Dict", "values")
	dToList := wp14GetMember(t, vm, "Dict", "toList")
	dOfList := wp14GetMember(t, vm, "Dict", "ofList")
	dToMap := wp14GetMember(t, vm, "Dict", "toMap")

	dCap, err := wp14Call(vm, dCreate, runtime.IntVal{V: 16})
	if err != nil {
		t.Fatalf("Dict.create 16: %v", err)
	}
	dUnit, err := wp14Call(vm, dCreate, runtime.Unit)
	if err != nil {
		t.Fatalf("Dict.create (): %v", err)
	}
	if _, err := wp14Call(vm, dCreate, runtime.StringVal{V: "bad"}); err == nil {
		t.Errorf("expected error for Dict.create \"bad\"")
	}
	if _, err := wp14Call(vm, dAdd, dCap, runtime.StringVal{V: "a"}, runtime.IntVal{V: 1}); err != nil {
		t.Fatalf("Dict.add: %v", err)
	}
	if _, err := wp14Call(vm, dSet, dUnit, runtime.StringVal{V: "b"}, runtime.IntVal{V: 2}); err != nil {
		t.Fatalf("Dict.set: %v", err)
	}
	if _, err := wp14Call(vm, dGet, dCap, runtime.StringVal{V: "missing"}); err == nil {
		t.Errorf("expected error for missing Dict.get")
	}
	if _, err := wp14Call(vm, dOfList, runtime.IntVal{V: 1}); err == nil {
		t.Errorf("expected error for Dict.ofList non-list")
	}
	if _, err := wp14Call(vm, dOfList, runtime.SliceToList([]runtime.Value{runtime.IntVal{V: 1}})); err == nil {
		t.Errorf("expected error for Dict.ofList non-tuple element")
	}

	bad := runtime.IntVal{V: 99}
	for name, fn := range map[string]runtime.Value{
		"count":  dCount,
		"clear":  dClear,
		"keys":   dKeys,
		"values": dValues,
		"toList": dToList,
		"toMap":  dToMap,
	} {
		if _, err := wp14Call(vm, fn, bad); err == nil {
			t.Errorf("expected error for Dict.%s bad receiver", name)
		}
	}
	for name, fn := range map[string]runtime.Value{
		"tryFind":     dTryFind,
		"get":         dGet,
		"remove":      dRemove,
		"containsKey": dContains,
	} {
		if _, err := wp14Call(vm, fn, bad, runtime.StringVal{V: "k"}); err == nil {
			t.Errorf("expected error for Dict.%s bad receiver", name)
		}
	}
	for name, fn := range map[string]runtime.Value{
		"add": dAdd,
		"set": dSet,
	} {
		if _, err := wp14Call(vm, fn, bad, runtime.StringVal{V: "k"}, runtime.IntVal{V: 1}); err == nil {
			t.Errorf("expected error for Dict.%s bad receiver", name)
		}
	}

	// StringBuilder
	sbCreate := wp14GetMember(t, vm, "StringBuilder", "create")
	sbAppend := wp14GetMember(t, vm, "StringBuilder", "append")
	sbAppendLine := wp14GetMember(t, vm, "StringBuilder", "appendLine")
	sbClear := wp14GetMember(t, vm, "StringBuilder", "clear")
	sbLength := wp14GetMember(t, vm, "StringBuilder", "length")
	sbToString := wp14GetMember(t, vm, "StringBuilder", "toString")

	sb1, err := wp14Call(vm, sbCreate, runtime.IntVal{V: 32})
	if err != nil {
		t.Fatalf("StringBuilder.create 32: %v", err)
	}
	if _, err := wp14Call(vm, sbCreate, runtime.Unit); err != nil {
		t.Fatalf("StringBuilder.create (): %v", err)
	}
	if _, err := wp14Call(vm, sbCreate, runtime.StringVal{V: "bad"}); err == nil {
		t.Errorf("expected error for StringBuilder.create \"bad\"")
	}
	// Append non-string values as well as strings
	_, _ = wp14Call(vm, sbAppend, sb1, runtime.StringVal{V: "n="})
	_, _ = wp14Call(vm, sbAppend, sb1, runtime.IntVal{V: 42})
	_, _ = wp14Call(vm, sbAppendLine, sb1, runtime.BoolVal{V: true})
	_, _ = wp14Call(vm, sbAppendLine, sb1, runtime.StringVal{V: "end"})
	strOut, err := wp14Call(vm, sbToString, sb1)
	if err != nil || strOut.(runtime.StringVal).V != "n=42true\nend\n" {
		t.Errorf("StringBuilder.toString = (%v, %v)", strOut, err)
	}
	if l, err := wp14Call(vm, sbLength, sb1); err != nil || l.(runtime.IntVal).V != 13 {
		t.Errorf("StringBuilder.length = (%v, %v)", l, err)
	}
	_, _ = wp14Call(vm, sbClear, sb1)

	for name, fn := range map[string]runtime.Value{
		"clear":    sbClear,
		"length":   sbLength,
		"toString": sbToString,
	} {
		if _, err := wp14Call(vm, fn, bad); err == nil {
			t.Errorf("expected error for StringBuilder.%s bad receiver", name)
		}
	}
	for name, fn := range map[string]runtime.Value{
		"append":     sbAppend,
		"appendLine": sbAppendLine,
	} {
		if _, err := wp14Call(vm, fn, bad, runtime.StringVal{V: "x"}); err == nil {
			t.Errorf("expected error for StringBuilder.%s bad receiver", name)
		}
	}
}

// TestWP14_HashingTestModuleFormatAndCollections covers hashRuntimeVal/hashRuntimeValInto,
// lookupOrInsert, Test module, Math/asFloat, Format.Doc edge cases, and AVL unwrap errors.
func TestWP14_HashingTestModuleFormatAndCollections(t *testing.T) {
	t.Parallel()

	// 1. valueKeyIndex + hashRuntimeVal across all runtime.Value variants and deep nesting
	idx := newValueKeyIndex(16)
	deep := runtime.Value(runtime.IntVal{V: 1})
	for i := 0; i < 20; i++ {
		deep = runtime.TupleVal{Elems: []runtime.Value{deep}}
	}
	samples := []runtime.Value{
		runtime.IntVal{V: 1},
		runtime.IntVal{V: 1},
		runtime.StringVal{V: "hi"},
		runtime.StringVal{V: "hi"},
		runtime.BoolVal{V: true},
		runtime.BoolVal{V: true},
		runtime.BoolVal{V: false},
		runtime.BoolVal{V: false},
		runtime.Unit,
		runtime.Unit,
		runtime.FloatVal{V: 0.0},
		runtime.FloatVal{V: -0.0},
		runtime.FloatVal{V: 3.14},
		runtime.TupleVal{Elems: []runtime.Value{runtime.IntVal{V: 1}, runtime.StringVal{V: "a"}, runtime.BoolVal{V: true}, runtime.BoolVal{V: false}, runtime.FloatVal{V: 0.0}, runtime.Unit}},
		runtime.TupleVal{Elems: []runtime.Value{runtime.IntVal{V: 1}, runtime.StringVal{V: "a"}, runtime.BoolVal{V: true}, runtime.BoolVal{V: false}, runtime.FloatVal{V: 0.0}, runtime.Unit}},
		runtime.SliceToList([]runtime.Value{runtime.IntVal{V: 10}, runtime.IntVal{V: 20}}),
		runtime.ADTVal{TagName: "Some", Payload: runtime.IntVal{V: 5}},
		runtime.ADTVal{TagName: "None"},
		&runtime.RecordVal{Fields: []runtime.RecordField{{Name: "x", Val: runtime.IntVal{V: 3}}}},
		deep,
	}
	for _, s := range samples {
		_, _ = idx.lookupOrInsert(s)
	}
	if len(idx.keys) != 13 {
		t.Errorf("expected 13 unique keys in valueKeyIndex, got %d", len(idx.keys))
	}

	// 2. Test module: assert, assertEq, forall (pass & fail paths)
	vm := wp14NewVM()
	tAssert := wp14GetMember(t, vm, "Test", "assert")
	tAssertEq := wp14GetMember(t, vm, "Test", "assertEq")
	tForall := wp14GetMember(t, vm, "Test", "forall")

	if _, err := wp14Call(vm, tAssert, runtime.StringVal{V: "ok"}, runtime.BoolVal{V: true}); err != nil {
		t.Errorf("Test.assert true failed: %v", err)
	}
	if _, err := wp14Call(vm, tAssert, runtime.StringVal{V: "fail"}, runtime.BoolVal{V: false}); err == nil {
		t.Errorf("expected failure for Test.assert false")
	}
	if _, err := wp14Call(vm, tAssertEq, runtime.StringVal{V: "eq"}, runtime.IntVal{V: 5}, runtime.IntVal{V: 5}); err != nil {
		t.Errorf("Test.assertEq equal failed: %v", err)
	}
	if _, err := wp14Call(vm, tAssertEq, runtime.StringVal{V: "neq"}, runtime.IntVal{V: 5}, runtime.IntVal{V: 6}); err == nil {
		t.Errorf("expected failure for Test.assertEq unequal")
	}
	posPred := &runtime.BuiltinVal{
		Name:  "pos",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.BoolVal{V: args[0].(runtime.IntVal).V > 0}, nil
		},
	}
	errPred := &runtime.BuiltinVal{
		Name:  "errPred",
		Arity: 1,
		Fn:    func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) { return nil, errors.New("pred-err") },
	}
	if _, err := wp14Call(vm, tForall, runtime.StringVal{V: "pos"}, runtime.SliceToList([]runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: 2}}), posPred); err != nil {
		t.Errorf("Test.forall pass failed: %v", err)
	}
	if _, err := wp14Call(vm, tForall, runtime.StringVal{V: "pos"}, runtime.SliceToList([]runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: -1}}), posPred); err == nil {
		t.Errorf("expected falsification in Test.forall")
	}
	if _, err := wp14Call(vm, tForall, runtime.StringVal{V: "badlist"}, runtime.IntVal{V: 1}, posPred); err == nil {
		t.Errorf("expected error for non-list in Test.forall")
	}
	if _, err := wp14Call(vm, tForall, runtime.StringVal{V: "err"}, runtime.SliceToList([]runtime.Value{runtime.IntVal{V: 1}}), errPred); err == nil {
		t.Errorf("expected predicate error in Test.forall")
	}

	// 3. asFloat
	if f := asFloat(runtime.IntVal{V: 3}); f != 3.0 {
		t.Errorf("asFloat(3) = %v", f)
	}
	if f := asFloat(runtime.FloatVal{V: 2.5}); f != 2.5 {
		t.Errorf("asFloat(2.5) = %v", f)
	}
	if f := asFloat(runtime.StringVal{V: "nan"}); f != 0 {
		t.Errorf("asFloat(\"nan\") = %v, want 0", f)
	}

	// 4. Format.Doc Pretty/fits/unwrapDoc edge cases
	doc := &Doc{
		Kind: DocGroup,
		Left: &Doc{
			Kind: DocCat,
			Left: &Doc{Kind: DocNil},
			Right: &Doc{
				Kind:   DocNest,
				Indent: 2,
				Left: &Doc{
					Kind: DocCat,
					Left: &Doc{Kind: DocGroup, Left: &Doc{Kind: DocText, Text: "a"}},
					Right: &Doc{
						Kind:  DocCat,
						Left:  &Doc{Kind: DocHardLine},
						Right: &Doc{Kind: DocText, Text: "b"},
					},
				},
			},
		},
	}
	if got := Pretty(80, doc); got != "a\n  b" {
		t.Errorf("Pretty(hardline in group) = %q, want %q", got, "a\n  b")
	}
	if got := Pretty(80, nil); got != "" {
		t.Errorf("Pretty(nil) = %q", got)
	}
	// fits hitting non-flat DocLine and non-flat DocHardLine in tail
	tailDoc := &Doc{Kind: DocCat, Left: &Doc{Kind: DocGroup, Left: &Doc{Kind: DocText, Text: "x"}}, Right: &Doc{Kind: DocLine}}
	if got := Pretty(80, tailDoc); got != "x\n" {
		t.Errorf("Pretty(tailDoc) = %q", got)
	}
	tailHard := &Doc{Kind: DocCat, Left: &Doc{Kind: DocGroup, Left: &Doc{Kind: DocText, Text: "x"}}, Right: &Doc{Kind: DocHardLine}}
	if got := Pretty(80, tailHard); got != "x\n" {
		t.Errorf("Pretty(tailHard) = %q", got)
	}
	if d, err := unwrapDoc("test", &runtime.NativeVal{Kind: "Format.Doc", Payload: nil}); err != nil || d.Kind != DocNil {
		t.Errorf("unwrapDoc(nil payload) = (%+v, %v)", d, err)
	}
	if _, err := unwrapDoc("test", &runtime.NativeVal{Kind: "Format.Doc", Payload: "wrong"}); err == nil {
		t.Errorf("expected error for invalid Format.Doc payload")
	}
	if _, err := unwrapDoc("test", runtime.IntVal{V: 1}); err == nil {
		t.Errorf("expected error for non-Doc value")
	}

	// 5. unwrapAVLKind errors
	if _, err := unwrapAVLKind("Map", "Map.count", runtime.IntVal{V: 1}); err == nil {
		t.Errorf("expected error for non-Map value")
	}
	if _, err := unwrapAVLKind("Map", "Map.count", &runtime.NativeVal{Kind: "Map", Payload: "wrong"}); err == nil {
		t.Errorf("expected error for invalid Map payload")
	}
}
