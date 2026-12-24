package stdlib

import (
	"context"
	"errors"
	"fmt"
	"math"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/token"
	"fml/internal/types"
)

func newWP10VM() *runtime.VM {
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	return vm
}

func callWP10Builtin(vm *runtime.VM, name string, args ...runtime.Value) (runtime.Value, error) {
	fn, ok := vm.Globals[vm.Prog.Strings.InternString(name)]
	if !ok {
		return nil, fmt.Errorf("missing builtin %q", name)
	}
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

func runWP10FML(t *testing.T, src string, timeout time.Duration) (runtime.Value, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		return nil, fmt.Errorf("parse: %w", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		return nil, fmt.Errorf("type: %w", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	if timeout > 0 {
		cancel := vm.SetTimeout(timeout)
		defer cancel()
	}
	return vm.Run()
}

// ST-07: Int64 overflow slice panics and OOM allocation caps.
func TestWP10_ST07_OverflowAndAllocationCaps(t *testing.T) {
	t.Parallel()
	vm := newWP10VM()

	// String.substring(start=1, length=MaxInt64, "abc") must not panic
	got, err := callWP10Builtin(vm, "String.substring",
		runtime.IntVal{V: 1}, runtime.IntVal{V: math.MaxInt64}, runtime.StringVal{V: "abc"})
	if err != nil {
		t.Fatalf("String.substring overflow returned unexpected error: %v", err)
	}
	if sv, ok := got.(runtime.StringVal); !ok || sv.V != "bc" {
		t.Fatalf("String.substring(1, MaxInt64, \"abc\") = %v, want \"bc\"", got)
	}

	// Array.sub(arr, start=1, count=MaxInt64) must return clean error, not panic
	arr := &runtime.ArrayVal{Elems: []runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: 2}, runtime.IntVal{V: 3}}}
	if _, err := callWP10Builtin(vm, "Array.sub", arr, runtime.IntVal{V: 1}, runtime.IntVal{V: math.MaxInt64}); err == nil {
		t.Fatalf("Array.sub with count=MaxInt64 expected error, got nil")
	}

	// String.repeat with huge count must return clean error, not OOM/panic
	if _, err := callWP10Builtin(vm, "String.repeat", runtime.IntVal{V: 1 << 30}, runtime.StringVal{V: "abcd"}); err == nil {
		t.Fatalf("String.repeat huge count expected error, got nil")
	}
	// String.padLeft / padRight with huge width must return clean error
	if _, err := callWP10Builtin(vm, "String.padLeft", runtime.IntVal{V: 1 << 30}, runtime.StringVal{V: "a"}, runtime.StringVal{V: "x"}); err == nil {
		t.Fatalf("String.padLeft huge width expected error, got nil")
	}
	if _, err := callWP10Builtin(vm, "String.padRight", runtime.IntVal{V: 1 << 30}, runtime.StringVal{V: "a"}, runtime.StringVal{V: "x"}); err == nil {
		t.Fatalf("String.padRight huge width expected error, got nil")
	}

	// Crypto.randomBytesHex with huge size must return clean error, not OOM/panic
	if _, err := callWP10Builtin(vm, "Crypto.randomBytesHex", runtime.IntVal{V: 1 << 30}); err == nil {
		t.Fatalf("Crypto.randomBytesHex huge size expected error, got nil")
	}
}

// ST-08: Seq.forTo step==0 & MaxInt64 overflow, Seq.delay retry panic, vm.Ctx cancellation.
func TestWP10_ST08_SeqSafetyAndCancellation(t *testing.T) {
	t.Parallel()
	vm := newWP10VM()
	idFn := vm.Globals[vm.Prog.Strings.InternString("id")]
	singletonFn := vm.Globals[vm.Prog.Strings.InternString("Seq.singleton")]

	// 1. Seq.forTo with step == 0 must return error
	if _, err := callWP10Builtin(vm, "Seq.forTo",
		runtime.IntVal{V: 1}, runtime.IntVal{V: 5}, runtime.IntVal{V: 0}, singletonFn); err == nil {
		t.Fatalf("Seq.forTo with step=0 expected error, got nil")
	}

	// 2. Seq.forTo near MaxInt64 / MinInt64 must not wrap around into infinite loop
	sMax, err := callWP10Builtin(vm, "Seq.forTo",
		runtime.IntVal{V: math.MaxInt64 - 1}, runtime.IntVal{V: math.MaxInt64}, runtime.IntVal{V: 2}, singletonFn)
	if err != nil {
		t.Fatalf("Seq.forTo MaxInt64 create failed: %v", err)
	}
	listMax, err := callWP10Builtin(vm, "Seq.toList", sMax)
	if err != nil {
		t.Fatalf("Seq.toList(MaxInt64) failed: %v", err)
	}
	if elems := runtime.ListToSlice(listMax); len(elems) != 1 || !runtime.ValuesEqual(elems[0], runtime.IntVal{V: math.MaxInt64 - 1}) {
		t.Fatalf("unexpected MaxInt64 forTo result: %v", elems)
	}

	sMin, err := callWP10Builtin(vm, "Seq.forTo",
		runtime.IntVal{V: math.MinInt64}, runtime.IntVal{V: math.MinInt64}, runtime.IntVal{V: -1}, singletonFn)
	if err != nil {
		t.Fatalf("Seq.forTo MinInt64 create failed: %v", err)
	}
	listMin, err := callWP10Builtin(vm, "Seq.toList", sMin)
	if err != nil {
		t.Fatalf("Seq.toList(MinInt64) failed: %v", err)
	}
	if elems := runtime.ListToSlice(listMin); len(elems) != 1 || !runtime.ValuesEqual(elems[0], runtime.IntVal{V: math.MinInt64}) {
		t.Fatalf("unexpected MinInt64 forTo result: %v", elems)
	}

	// 3. Seq.delay retry after thunk error must NOT panic with nil innerNext
	attempts := 0
	flakyThunk := &runtime.BuiltinVal{
		Name:  "flakyThunk",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			attempts++
			if attempts == 1 {
				return nil, fmt.Errorf("transient error")
			}
			return runtime.SliceToList([]runtime.Value{runtime.IntVal{V: 77}}), nil
		},
	}
	delayed, err := callWP10Builtin(vm, "Seq.delay", flakyThunk)
	if err != nil {
		t.Fatalf("Seq.delay failed: %v", err)
	}
	iter, err := unwrapSeq(delayed)
	if err != nil {
		t.Fatalf("unwrapSeq failed: %v", err)
	}
	step := iter(vm)
	if _, _, err := step(vm); err == nil {
		t.Fatalf("expected first Seq.delay step to return transient error")
	}
	val, ok, err := step(vm)
	if err != nil || !ok || !runtime.ValuesEqual(val, runtime.IntVal{V: 77}) {
		t.Fatalf("Seq.delay retry failed: val=%v ok=%v err=%v", val, ok, err)
	}

	// 4. Seq.toList / Seq.fold / Seq.sum on infinite seq must obey vm.Ctx cancellation
	for _, consumer := range []string{"toList", "sum", "fold"} {
		t.Run("cancel_"+consumer, func(t *testing.T) {
			cvm := newWP10VM()
			cancel := cvm.SetTimeout(40 * time.Millisecond)
			defer cancel()
			infSeq, err := callWP10Builtin(cvm, "Seq.initInfinite", idFn)
			if err != nil {
				t.Fatalf("Seq.initInfinite failed: %v", err)
			}
			start := time.Now()
			switch consumer {
			case "toList":
				_, err = callWP10Builtin(cvm, "Seq.toList", infSeq)
			case "sum":
				_, err = callWP10Builtin(cvm, "Seq.sum", infSeq)
			case "fold":
				addFn := &runtime.BuiltinVal{
					Name:  "add",
					Arity: 2,
					Fn: func(_ *runtime.VM, a []runtime.Value) (runtime.Value, error) {
						return runtime.IntVal{V: a[0].(runtime.IntVal).V + a[1].(runtime.IntVal).V}, nil
					},
				}
				_, err = callWP10Builtin(cvm, "Seq.fold", addFn, runtime.IntVal{V: 0}, infSeq)
			}
			if !errors.Is(err, runtime.ErrExecutionCancelled) {
				t.Fatalf("Seq.%s expected ErrExecutionCancelled, got %v", consumer, err)
			}
			if time.Since(start) > 2*time.Second {
				t.Fatalf("Seq.%s took too long to cancel: %v", consumer, time.Since(start))
			}
		})
	}
}

// ST-09: Http.serve status code validation, r.Context() propagation, serveOnce atomic gating & cleanup.
func TestWP10_ST09_HttpServeHardening(t *testing.T) {
	t.Parallel()

	t.Run("invalid_status_code_no_panic", func(t *testing.T) {
		t.Parallel()
		for _, badStatus := range []int64{0, 99, 1000, -5, math.MaxInt64} {
			src := fmt.Sprintf(`
let use srv = Http.serve "127.0.0.1:0" (fn _ -> { Status = %d; Body = "bad" })
let res = Http.getResult srv.url
Result.isError res
`, badStatus)
			got, err := runWP10FML(t, src, 5*time.Second)
			if err != nil {
				t.Fatalf("status=%d runtime error: %v", badStatus, err)
			}
			if bv, ok := got.(runtime.BoolVal); !ok || !bv.V {
				t.Fatalf("status=%d expected HTTP 500 Error Result, got %v", badStatus, got)
			}
		}
	})

	t.Run("request_context_propagates_to_handler", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		cancelledCh := make(chan bool, 1)
		handler := &runtime.BuiltinVal{
			Name:  "slowHandler",
			Arity: 1,
			Fn: func(wvm *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
				if wvm.Ctx == nil {
					cancelledCh <- false
					return runtime.StringVal{V: "no-ctx"}, nil
				}
				select {
				case <-wvm.Ctx.Done():
					cancelledCh <- true
					return nil, runtime.ErrExecutionCancelled
				case <-time.After(3 * time.Second):
					cancelledCh <- false
					return runtime.StringVal{V: "timed-out"}, nil
				}
			},
		}
		srvVal, err := callWP10Builtin(vm, "Http.serve", runtime.StringVal{V: "127.0.0.1:0"}, handler)
		if err != nil {
			t.Fatalf("Http.serve failed: %v", err)
		}
		dv := srvVal.(*runtime.DisposableVal)
		defer dv.Dispose()
		urlVal, _ := dv.Inner.(*runtime.RecordVal).GetField(token.NoString, "url")
		srvURL := urlVal.(runtime.StringVal).V

		reqCtx, cancel := context.WithTimeout(context.Background(), 50*time.Millisecond)
		defer cancel()
		req, _ := http.NewRequestWithContext(reqCtx, http.MethodGet, srvURL+"/slow", nil)
		_, _ = http.DefaultClient.Do(req)

		select {
		case gotCancelled := <-cancelledCh:
			if !gotCancelled {
				t.Fatalf("expected handler workerVM.Ctx to be cancelled when HTTP client disconnected")
			}
		case <-time.After(2 * time.Second):
			t.Fatalf("handler did not finish after client disconnect")
		}
	})

	t.Run("serveOnce_atomic_single_execution_and_disposable", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		var execCount atomic.Int32
		handler := &runtime.BuiltinVal{
			Name:  "onceHandler",
			Arity: 1,
			Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
				execCount.Add(1)
				time.Sleep(25 * time.Millisecond)
				return runtime.StringVal{V: "handled"}, nil
			},
		}
		val, err := callWP10Builtin(vm, "Http.serveOnce", runtime.StringVal{V: "127.0.0.1:0"}, handler)
		if err != nil {
			t.Fatalf("Http.serveOnce failed: %v", err)
		}
		srvURL := runtime.Deref(val).(runtime.StringVal).V

		const N = 8
		var wg sync.WaitGroup
		wg.Add(N)
		client := &http.Client{Timeout: 2 * time.Second}
		for i := 0; i < N; i++ {
			go func() {
				defer wg.Done()
				resp, rerr := client.Get(srvURL)
				if rerr == nil {
					_ = resp.Body.Close()
				}
			}()
		}
		wg.Wait()
		if got := execCount.Load(); got != 1 {
			t.Fatalf("Http.serveOnce executed handler %d times concurrently, want exactly 1", got)
		}

		// Also verify an unused serveOnce handle is disposable and closes the socket cleanly.
		val2, err := callWP10Builtin(vm, "Http.serveOnce", runtime.StringVal{V: "127.0.0.1:0"}, handler)
		if err != nil {
			t.Fatalf("second Http.serveOnce failed: %v", err)
		}
		dv2, ok := val2.(*runtime.DisposableVal)
		if !ok {
			t.Fatalf("expected Http.serveOnce to return stoppable *DisposableVal, got %T", val2)
		}
		url2 := dv2.Inner.(runtime.StringVal).V
		dv2.Dispose()
		resp, rerr := client.Get(url2)
		if rerr == nil {
			_ = resp.Body.Close()
			t.Fatalf("expected closed socket after disposing unused Http.serveOnce")
		}
	})
}

// ST-10: Quote.eval sandboxing, depth/ctx limits, div-by-zero msg, extended AST forms.
func TestWP10_ST10_QuoteEvalSandboxAndGuards(t *testing.T) {
	t.Parallel()
	vm := newWP10VM()
	tmpDir := t.TempDir()
	victim := filepath.Join(tmpDir, "victim.txt")
	if err := os.WriteFile(victim, []byte("keep"), 0o600); err != nil {
		t.Fatal(err)
	}

	// 1. Privileged File.delete via QApp(QVar "File.delete", QString victim) MUST be blocked!
	delExpr := makeQADT("QApp", runtime.TupleVal{Elems: []runtime.Value{
		makeQADT("QVar", runtime.StringVal{V: "File.delete"}),
		makeQADT("QString", runtime.StringVal{V: victim}),
	}})
	if _, err := callWP10Builtin(vm, "Quote.eval", delExpr); err == nil {
		t.Fatalf("Quote.eval allowed File.delete execution!")
	}
	if _, statErr := os.Stat(victim); statErr != nil {
		t.Fatalf("victim file was deleted by Quote.eval!")
	}

	// 2. Privileged modules and aliased builtins must be blocked
	for _, priv := range []string{"File", "File.readText", "Http", "Http.get", "Sys", "Sys.getenv", "Env", "Env.decode", "Async.Start", "Chan.create"} {
		if _, err := callWP10Builtin(vm, "Quote.eval", makeQADT("QVar", runtime.StringVal{V: priv})); err == nil {
			t.Fatalf("Quote.eval allowed access to privileged global %q", priv)
		}
	}
	// Aliased File.delete bound into user global
	vm.DefineGlobal("sneakyDel", vm.Globals[vm.Prog.Strings.InternString("File.delete")])
	aliasExpr := makeQADT("QApp", runtime.TupleVal{Elems: []runtime.Value{
		makeQADT("QVar", runtime.StringVal{V: "sneakyDel"}),
		makeQADT("QString", runtime.StringVal{V: victim}),
	}})
	if _, err := callWP10Builtin(vm, "Quote.eval", aliasExpr); err == nil {
		t.Fatalf("Quote.eval allowed aliased privileged builtin execution!")
	}

	// 3. Recursion depth limit on deeply nested AST and self-recursive lambda
	deep := makeQADT("QInt", runtime.IntVal{V: 1})
	for i := 0; i < 400; i++ {
		deep = makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: "+"},
			makeQADT("QInt", runtime.IntVal{V: 1}),
			deep,
		}})
	}
	if _, err := callWP10Builtin(vm, "Quote.eval", deep); err == nil || !strings.Contains(err.Error(), "depth") {
		t.Fatalf("expected recursion depth error on deep quote AST, got %v", err)
	}

	// Self-recursive lambda: (fn f -> f f) (fn f -> f f)
	omega := makeQADT("QLambda", runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "f"},
		makeQADT("QApp", runtime.TupleVal{Elems: []runtime.Value{
			makeQADT("QVar", runtime.StringVal{V: "f"}),
			makeQADT("QVar", runtime.StringVal{V: "f"}),
		}}),
	}})
	loopExpr := makeQADT("QApp", runtime.TupleVal{Elems: []runtime.Value{omega, omega}})
	if _, err := callWP10Builtin(vm, "Quote.eval", loopExpr); err == nil || !strings.Contains(err.Error(), "depth") {
		t.Fatalf("expected recursion depth error on omega combinator, got %v", err)
	}

	// 4. Context cancellation respected in Quote.eval
	cvm := newWP10VM()
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	cvm.SetContext(ctx)
	if _, err := callWP10Builtin(cvm, "Quote.eval", makeQADT("QInt", runtime.IntVal{V: 1})); !errors.Is(err, runtime.ErrExecutionCancelled) {
		t.Fatalf("expected ErrExecutionCancelled for cancelled Quote.eval, got %v", err)
	}

	// 5. Division by zero returns proper error message (not "unsupported operator")
	divZero := makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "/"},
		makeQADT("QInt", runtime.IntVal{V: 10}),
		makeQADT("QInt", runtime.IntVal{V: 0}),
	}})
	if _, err := callWP10Builtin(vm, "Quote.eval", divZero); err == nil || !strings.Contains(strings.ToLower(err.Error()), "division by zero") {
		t.Fatalf("expected division by zero message, got %v", err)
	}

	// 6. QIf, !=, &&, || short-circuit, QUnary
	ifExpr := makeQADT("QIf", runtime.TupleVal{Elems: []runtime.Value{
		makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: "!="},
			makeQADT("QInt", runtime.IntVal{V: 1}),
			makeQADT("QInt", runtime.IntVal{V: 2}),
		}}),
		makeQADT("QInt", runtime.IntVal{V: 42}),
		divZero, // must not be evaluated!
	}})
	res, err := callWP10Builtin(vm, "Quote.eval", ifExpr)
	if err != nil || !runtime.ValuesEqual(res, runtime.IntVal{V: 42}) {
		t.Fatalf("QIf evaluation failed: res=%v err=%v", res, err)
	}
	scAnd := makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "&&"},
		makeQADT("QBool", runtime.BoolVal{V: false}),
		divZero, // short-circuit must prevent evaluation
	}})
	res, err = callWP10Builtin(vm, "Quote.eval", scAnd)
	if err != nil || !runtime.ValuesEqual(res, runtime.BoolVal{V: false}) {
		t.Fatalf("short-circuit && failed: res=%v err=%v", res, err)
	}
}

// ST-11: Json.encode cycle detection & unsupported types; Json.decode trailing garbage.
func TestWP10_ST11_JsonSafetyAndStrictDecode(t *testing.T) {
	t.Parallel()
	vm := newWP10VM()

	// 1. Cyclic Dict must error, not stack-overflow
	d := runtime.NewDictVal(2)
	d.Set(runtime.StringVal{V: "self"}, d)
	if _, err := callWP10Builtin(vm, "Json.encode", d); err == nil || !strings.Contains(strings.ToLower(err.Error()), "cycl") {
		t.Fatalf("Json.encode on cyclic Dict expected cycle error, got %v", err)
	}

	// 2. Cyclic Array must error, not stack-overflow
	arr := &runtime.ArrayVal{Elems: []runtime.Value{runtime.Unit}}
	arr.Elems[0] = arr
	if _, err := callWP10Builtin(vm, "Json.encode", arr); err == nil || !strings.Contains(strings.ToLower(err.Error()), "cycl") {
		t.Fatalf("Json.encode on cyclic Array expected cycle error, got %v", err)
	}

	// 3. Shared non-cyclic DAG must still encode cleanly
	shared := &runtime.ArrayVal{Elems: []runtime.Value{runtime.IntVal{V: 1}}}
	dag := &runtime.ArrayVal{Elems: []runtime.Value{shared, shared}}
	if out, err := callWP10Builtin(vm, "Json.encode", dag); err != nil || out.String() != "[[1],[1]]" {
		t.Fatalf("Json.encode on shared DAG failed: out=%v err=%v", out, err)
	}

	// 4. Unsupported types (ADT, Map, Set, Function) must return explicit errors
	unsupported := []struct {
		name string
		val  runtime.Value
	}{
		{"ADT", runtime.ADTVal{TagName: "Some", Payload: runtime.IntVal{V: 1}}},
		{"Map", wrapMap(nil)},
		{"Set", wrapSet(nil)},
		{"Fn", vm.Globals[vm.Prog.Strings.InternString("id")]},
	}
	for _, tc := range unsupported {
		if _, err := callWP10Builtin(vm, "Json.encode", tc.val); err == nil {
			t.Fatalf("Json.encode(%s) expected error, got nil", tc.name)
		}
	}

	// 5. Json.decode / Json.tryDecode reject trailing garbage and extra tokens
	for _, bad := range []string{"123 garbage", "123 456", `{"a":1} []`, "true false"} {
		if _, err := callWP10Builtin(vm, "Json.decode", runtime.StringVal{V: bad}); err == nil {
			t.Fatalf("Json.decode(%q) expected trailing token error, got nil", bad)
		}
		v, err := callWP10Builtin(vm, "Json.tryDecode", runtime.StringVal{V: bad})
		if err != nil {
			t.Fatalf("Json.tryDecode(%q) unexpected runtime error: %v", bad, err)
		}
		if adt, ok := v.(runtime.ADTVal); !ok || adt.TagName != "Error" {
			t.Fatalf("Json.tryDecode(%q) expected Error ADT, got %v", bad, v)
		}
	}
}

// ST-15: Async.Parallel sibling cancellation & panic recovery; Async.Start panic recovery.
func TestWP10_ST15_AsyncCancellationAndPanicRecovery(t *testing.T) {
	t.Parallel()

	t.Run("parallel_cancels_siblings_on_error", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		slowCancelled := make(chan bool, 1)
		slowTask := wrapAsync(func(wvm *runtime.VM) (runtime.Value, error) {
			select {
			case <-wvm.Ctx.Done():
				slowCancelled <- true
				return nil, runtime.ErrExecutionCancelled
			case <-time.After(5 * time.Second):
				slowCancelled <- false
				return runtime.Unit, nil
			}
		})
		failTask := wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
			time.Sleep(15 * time.Millisecond)
			return nil, fmt.Errorf("branch boom")
		})
		par, err := callWP10Builtin(vm, "Async.Parallel", runtime.SliceToList([]runtime.Value{slowTask, failTask}))
		if err != nil {
			t.Fatalf("Async.Parallel creation failed: %v", err)
		}
		start := time.Now()
		_, err = callWP10Builtin(vm, "Async.RunSynchronously", par)
		elapsed := time.Since(start)
		if err == nil || !strings.Contains(err.Error(), "branch boom") {
			t.Fatalf("expected 'branch boom' error, got %v", err)
		}
		if elapsed > 2*time.Second {
			t.Fatalf("Async.Parallel did not cancel slow sibling promptly (took %v)", elapsed)
		}
		if !<-slowCancelled {
			t.Fatalf("expected slow sibling context to be cancelled")
		}
	})

	t.Run("parallel_recovers_panic", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		panicTask := wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
			panic("boom-panic")
		})
		slowTask := wrapAsync(func(wvm *runtime.VM) (runtime.Value, error) {
			<-wvm.Ctx.Done()
			return nil, runtime.ErrExecutionCancelled
		})
		par, err := callWP10Builtin(vm, "Async.Parallel", runtime.SliceToList([]runtime.Value{slowTask, panicTask}))
		if err != nil {
			t.Fatalf("Async.Parallel creation failed: %v", err)
		}
		_, err = callWP10Builtin(vm, "Async.RunSynchronously", par)
		if err == nil || !strings.Contains(err.Error(), "boom-panic") {
			t.Fatalf("expected recovered panic error containing 'boom-panic', got %v", err)
		}
	})

	t.Run("start_recovers_panic", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		done := make(chan struct{})
		panicTask := wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
			defer close(done)
			panic("bg-panic")
		})
		if _, err := callWP10Builtin(vm, "Async.Start", panicTask); err != nil {
			t.Fatalf("Async.Start returned unexpected error: %v", err)
		}
		select {
		case <-done:
		case <-time.After(2 * time.Second):
			t.Fatalf("background task did not run")
		}
	})
}

// ST-16: Strict runtime kind validation for Map, Set, and Format.Doc.
func TestWP10_ST16_StrictNativeKindValidation(t *testing.T) {
	t.Parallel()
	vm := newWP10VM()
	emptyMap := wrapMap(nil)
	emptySet := wrapSet(nil)
	intVal := runtime.IntVal{V: 42}

	badCalls := []struct {
		fn   string
		args []runtime.Value
	}{
		{"Map.add", []runtime.Value{runtime.StringVal{V: "k"}, intVal, emptySet}},
		{"Map.count", []runtime.Value{emptySet}},
		{"Map.count", []runtime.Value{intVal}},
		{"Map.isEmpty", []runtime.Value{emptySet}},
		{"Map.find", []runtime.Value{runtime.StringVal{V: "k"}, emptySet}},
		{"Set.add", []runtime.Value{intVal, emptyMap}},
		{"Set.count", []runtime.Value{emptyMap}},
		{"Set.count", []runtime.Value{intVal}},
		{"Set.isEmpty", []runtime.Value{emptyMap}},
		{"Set.union", []runtime.Value{emptyMap, emptySet}},
		{"Set.union", []runtime.Value{emptySet, emptyMap}},
		{"Format.cat", []runtime.Value{intVal, wrapDoc(&Doc{Kind: DocNil})}},
		{"Format.cat", []runtime.Value{wrapDoc(&Doc{Kind: DocNil}), emptyMap}},
		{"Format.group", []runtime.Value{intVal}},
		{"Format.nest", []runtime.Value{runtime.IntVal{V: 2}, emptyMap}},
		{"Format.pretty", []runtime.Value{runtime.IntVal{V: 80}, emptySet}},
	}
	for _, tc := range badCalls {
		if _, err := callWP10Builtin(vm, tc.fn, tc.args...); err == nil {
			t.Fatalf("%s(%v): expected kind mismatch error, got nil", tc.fn, tc.args)
		}
	}
}

// ST-17: Bounded regexCache, Time.sleepMs ctx & overflow, Chan.select eager IsClosed & Send/Close race.
func TestWP10_ST17_RegexCacheSleepMsAndChanRace(t *testing.T) {
	t.Parallel()

	t.Run("regex_cache_bounded", func(t *testing.T) {
		for i := 0; i < 1500; i++ {
			pat := fmt.Sprintf("^wp10_unique_%d$", i)
			re, err := compileCachedRegex(pat)
			if err != nil || !re.MatchString(fmt.Sprintf("wp10_unique_%d", i)) {
				t.Fatalf("compileCachedRegex(%q) failed: %v", pat, err)
			}
		}
		if n := regexCacheLen(); n > maxRegexCacheEntries {
			t.Fatalf("regexCache grew to %d entries (max %d)", n, maxRegexCacheEntries)
		}
	})

	t.Run("time_sleepMs_ctx_and_overflow", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		cancel := vm.SetTimeout(40 * time.Millisecond)
		defer cancel()

		start := time.Now()
		_, err := callWP10Builtin(vm, "Time.sleepMs", runtime.IntVal{V: math.MaxInt64})
		elapsed := time.Since(start)
		if !errors.Is(err, runtime.ErrExecutionCancelled) {
			t.Fatalf("Time.sleepMs(MaxInt64) expected ErrExecutionCancelled, got %v", err)
		}
		if elapsed < 20*time.Millisecond || elapsed > 2*time.Second {
			t.Fatalf("Time.sleepMs(MaxInt64) unexpected duration %v (overflowed or ignored ctx)", elapsed)
		}
	})

	t.Run("chan_select_closed_send_not_eager_with_other_ready_case", func(t *testing.T) {
		t.Parallel()
		src := `
let closedCh = Chan.create 1
Chan.close closedCh
let r1 = Chan.select [
    Chan.onSend closedCh 1 (fn () -> "sent");
    Chan.onDefault (fn () -> "default")
]
let readyCh = Chan.create 1
Chan.send readyCh "from-recv"
let r2 = Chan.select [
    Chan.onSend closedCh 1 (fn () -> "sent");
    Chan.onReceive readyCh (fn v -> v)
]
let onlyClosedErr =
    try
        Chan.select [Chan.onSend closedCh 1 (fn () -> "sent")]
    with
    | Failure _ -> "caught"
$"{r1}|{r2}|{onlyClosedErr}"
`
		res, err := runWP10FML(t, src, 5*time.Second)
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		if sv, ok := res.(runtime.StringVal); !ok || sv.V != "default|from-recv|caught" {
			t.Fatalf("got %v, want \"default|from-recv|caught\"", res)
		}
	})

	t.Run("chan_concurrent_send_and_close_no_race_or_panic", func(t *testing.T) {
		t.Parallel()
		for iter := 0; iter < 50; iter++ {
			ch := runtime.NewChanVal(0)
			var wg sync.WaitGroup
			for g := 0; g < 4; g++ {
				wg.Add(1)
				go func(id int) {
					defer wg.Done()
					_ = ch.Send(context.Background(), runtime.IntVal{V: int64(id)})
				}(g)
			}
			// Concurrent TrySend + Close
			wg.Add(2)
			go func() {
				defer wg.Done()
				_ = ch.TrySend(runtime.IntVal{V: 99})
			}()
			go func() {
				defer wg.Done()
				ch.Close()
			}()
			wg.Wait()
		}
	})

	t.Run("chan_select_onSend_concurrent_close_no_race", func(t *testing.T) {
		t.Parallel()
		for iter := 0; iter < 20; iter++ {
			vm := newWP10VM()
			ch := runtime.NewChanVal(0)
			sendCase, err := callWP10Builtin(vm, "Chan.onSend", ch, runtime.IntVal{V: 1},
				&runtime.BuiltinVal{Name: "h1", Arity: 1, Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
					return runtime.StringVal{V: "sent"}, nil
				}})
			if err != nil {
				t.Fatal(err)
			}
			timeoutCase, err := callWP10Builtin(vm, "Chan.onTimeout", runtime.IntVal{V: 20},
				&runtime.BuiltinVal{Name: "h2", Arity: 1, Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
					return runtime.StringVal{V: "timeout"}, nil
				}})
			if err != nil {
				t.Fatal(err)
			}
			done := make(chan struct{})
			go func() {
				defer close(done)
				ch.Close()
			}()
			_, _ = callWP10Builtin(vm, "Chan.select", runtime.SliceToList([]runtime.Value{sendCase, timeoutCase}))
			<-done
		}
	})
}

// ST-18: HTTP >64MiB body error, Csv.decode leading-zero & scientific floats, Env \r\n & export.
func TestWP10_ST18_HttpBodyLimitCsvAndEnv(t *testing.T) {
	t.Parallel()

	t.Run("http_body_limit_error_on_overflow", func(t *testing.T) {
		t.Parallel()
		if _, err := readLimitedHTTPBody(strings.NewReader("12345"), 4); err == nil {
			t.Fatalf("readLimitedHTTPBody expected error when body > limit")
		}
		if b, err := readLimitedHTTPBody(strings.NewReader("1234"), 4); err != nil || string(b) != "1234" {
			t.Fatalf("readLimitedHTTPBody exact limit failed: %q err=%v", string(b), err)
		}

		// End-to-end Http.get and Http.post exceeding 64 MiB return explicit errors
		chunk := make([]byte, 1<<20) // 1 MiB
		srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			for i := 0; i < 65; i++ {
				if _, err := w.Write(chunk); err != nil {
					return
				}
			}
		}))
		defer srv.Close()

		vm := newWP10VM()
		if _, err := callWP10Builtin(vm, "Http.get", runtime.StringVal{V: srv.URL}); err == nil {
			t.Fatalf("Http.get expected error on >64MiB body, got nil")
		}
		if _, err := callWP10Builtin(vm, "Http.post", runtime.StringVal{V: srv.URL}, runtime.StringVal{V: "text/plain"}, runtime.StringVal{V: "hi"}); err == nil {
			t.Fatalf("Http.post expected error on >64MiB body, got nil")
		}
	})

	t.Run("csv_leading_zeros_and_scientific_floats", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		csvText := "zip,negzip,zero,sci1,sci2,negsci\n00123,-007,0,1e5,1E-3,-2.5e+4\n"
		res, err := callWP10Builtin(vm, "Csv.decode", runtime.StringVal{V: csvText})
		if err != nil {
			t.Fatalf("Csv.decode failed: %v", err)
		}
		rows := runtime.ListToSlice(res)
		if len(rows) != 1 {
			t.Fatalf("expected 1 row, got %d", len(rows))
		}
		rec := rows[0].(*runtime.RecordVal)
		checkField := func(name string, want runtime.Value) {
			got, ok := rec.GetField(token.NoString, name)
			if !ok {
				t.Fatalf("missing field %q", name)
			}
			if !runtime.ValuesEqual(got, want) {
				t.Fatalf("field %q = %#v, want %#v", name, got, want)
			}
		}
		checkField("zip", runtime.StringVal{V: "00123"})
		checkField("negzip", runtime.StringVal{V: "-007"})
		checkField("zero", runtime.IntVal{V: 0})
		checkField("sci1", runtime.FloatVal{V: 1e5})
		checkField("sci2", runtime.FloatVal{V: 1e-3})
		checkField("negsci", runtime.FloatVal{V: -2.5e4})
	})

	t.Run("env_crlf_and_export", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		envText := "export APP_HOST=localhost\r\nexport\tAPP_PORT=8080\r\nZIP=00123\r\nQUOTED=\"hello\"\r\n"
		res, err := callWP10Builtin(vm, "Env.decode", runtime.StringVal{V: envText})
		if err != nil {
			t.Fatalf("Env.decode failed: %v", err)
		}
		rec := res.(*runtime.RecordVal)
		checkField := func(name string, want runtime.Value) {
			got, ok := rec.GetField(token.NoString, name)
			if !ok {
				t.Fatalf("missing env field %q", name)
			}
			if !runtime.ValuesEqual(got, want) {
				t.Fatalf("env field %q = %#v, want %#v", name, got, want)
			}
		}
		checkField("APP_HOST", runtime.StringVal{V: "localhost"})
		checkField("APP_PORT", runtime.IntVal{V: 8080})
		checkField("ZIP", runtime.StringVal{V: "00123"})
		checkField("QUOTED", runtime.StringVal{V: "hello"})
	})
}

// ST-22: Linear Format.pretty, hash-indexed List.distinct/distinctBy/groupBy, Math.abs MinInt64 overflow.
func TestWP10_ST22_PerfAndMathAbsMinInt64(t *testing.T) {
	t.Parallel()

	t.Run("math_abs_minInt64_overflow", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		if v, err := callWP10Builtin(vm, "Math.abs", runtime.IntVal{V: math.MinInt64}); err == nil {
			t.Fatalf("Math.abs(MinInt64) expected overflow error, got %v", v)
		}
	})

	t.Run("format_pretty_linear_on_many_groups", func(t *testing.T) {
		t.Parallel()
		// Build a right-nested chain of 5000 DocGroups separated by lines.
		var doc *Doc = &Doc{Kind: DocNil}
		for i := 0; i < 5000; i++ {
			item := &Doc{
				Kind: DocGroup,
				Left: &Doc{
					Kind:  DocCat,
					Left:  &Doc{Kind: DocText, Text: "item"},
					Right: &Doc{Kind: DocLine},
				},
			}
			doc = &Doc{Kind: DocCat, Left: item, Right: doc}
		}
		start := time.Now()
		out := Pretty(40, doc)
		elapsed := time.Since(start)
		if !strings.Contains(out, "item") {
			t.Fatalf("unexpected Format.pretty output")
		}
		if elapsed > 2*time.Second {
			t.Fatalf("Format.pretty took too long (%v), still quadratic?", elapsed)
		}
	})

	t.Run("list_distinct_and_groupBy_linear_and_order_preserving", func(t *testing.T) {
		t.Parallel()
		vm := newWP10VM()
		const N = 10000
		elems := make([]runtime.Value, N)
		for i := 0; i < N; i++ {
			elems[i] = runtime.IntVal{V: int64(i % 5000)}
		}
		lst := runtime.SliceToList(elems)

		start := time.Now()
		distVal, err := callWP10Builtin(vm, "List.distinct", lst)
		if err != nil {
			t.Fatalf("List.distinct failed: %v", err)
		}
		if got := runtime.ListToSlice(distVal); len(got) != 5000 || !runtime.ValuesEqual(got[0], runtime.IntVal{V: 0}) || !runtime.ValuesEqual(got[4999], runtime.IntVal{V: 4999}) {
			t.Fatalf("List.distinct unexpected result len=%d", len(got))
		}

		modFn := &runtime.BuiltinVal{
			Name:  "mod100",
			Arity: 1,
			Fn: func(_ *runtime.VM, a []runtime.Value) (runtime.Value, error) {
				return runtime.IntVal{V: a[0].(runtime.IntVal).V % 100}, nil
			},
		}
		grpVal, err := callWP10Builtin(vm, "List.groupBy", modFn, lst)
		if err != nil {
			t.Fatalf("List.groupBy failed: %v", err)
		}
		if grps := runtime.ListToSlice(grpVal); len(grps) != 100 {
			t.Fatalf("List.groupBy expected 100 groups, got %d", len(grps))
		}
		if elapsed := time.Since(start); elapsed > 2*time.Second {
			t.Fatalf("List.distinct/groupBy took too long (%v), still O(N^2)?", elapsed)
		}
	})
}
