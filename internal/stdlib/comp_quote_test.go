package stdlib

import (
	"fmt"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/token"
	"fml/internal/types"
)

func newMinimalStdlibVM() *runtime.VM {
	prog := &ir.Program{
		Strings: token.NewStringTable(32, 32),
	}
	vm := runtime.NewVM(prog)
	RegisterCompAndQuotes(vm)
	return vm
}

func makeQADT(tag string, payload runtime.Value) runtime.ADTVal {
	return runtime.ADTVal{TagName: tag, Payload: payload}
}

func TestCompExpressionsOptionAndResult(t *testing.T) {
	t.Parallel()
	t.Run("option_builder_end_to_end", func(t *testing.T) {
		src := `
let someVal = option {
    let! x = Some 10
    let! y = Some 32
    return x + y
}
let noneShortCircuit = option {
    let! x = Some 10
    let! y = None
    return x + y
}
let retFrom = option {
    return! Some 7
}
let zeroOpt = option.Zero ()
let a = Option.defaultValue 0 someVal
let b = Option.defaultValue 100 noneShortCircuit
let c = Option.defaultValue 0 retFrom
let d = Option.defaultValue 5 zeroOpt
a + b + c + d
`
		res := runWithAllStdlib(t, src)
		if iv, ok := res.(runtime.IntVal); !ok || iv.V != 154 {
			t.Fatalf("expected 154, got %v", res)
		}
	})

	t.Run("result_builder_end_to_end", func(t *testing.T) {
		src := `
let okVal = result {
    let! x = Ok 20
    let! y = Ok 22
    return x + y
}
let errShortCircuit = result {
    let! x = Ok 20
    let! y = Error "fail"
    return x + y
}
let retFrom = result {
    return! Ok 8
}
let zeroRes = result.Zero ()
let a = Result.defaultValue 0 okVal
let b = Result.defaultValue 100 errShortCircuit
let c = Result.defaultValue 0 retFrom
let d = if Result.isOk zeroRes then 1 else 0
a + b + c + d
`
		res := runWithAllStdlib(t, src)
		if iv, ok := res.(runtime.IntVal); !ok || iv.V != 151 {
			t.Fatalf("expected 151, got %v", res)
		}
	})

	t.Run("bind_non_adt_errors", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		optBind := vm.Globals[vm.Prog.Strings.InternString("option.Bind")].(*runtime.BuiltinVal)
		if _, err := optBind.Fn(vm, []runtime.Value{runtime.IntVal{V: 1}, runtime.Unit}); err == nil {
			t.Fatalf("expected option.Bind error on non-ADT")
		}
		resBind := vm.Globals[vm.Prog.Strings.InternString("result.Bind")].(*runtime.BuiltinVal)
		if _, err := resBind.Fn(vm, []runtime.Value{runtime.IntVal{V: 1}, runtime.Unit}); err == nil {
			t.Fatalf("expected result.Bind error on non-ADT")
		}
	})
}

func TestQuotationFormattingAndEval(t *testing.T) {
	t.Parallel()
	t.Run("formatQuotedExpr_all_forms_and_malformed", func(t *testing.T) {
		cases := []struct {
			name string
			val  runtime.Value
			want string
		}{
			{"non_adt", runtime.IntVal{V: 42}, "42"},
			{"unit", makeQADT("QUnit", runtime.Unit), "()"},
			{"int", makeQADT("QInt", runtime.IntVal{V: 7}), "7"},
			{"float", makeQADT("QFloat", runtime.FloatVal{V: 1.5}), "1.5"},
			{"bool", makeQADT("QBool", runtime.BoolVal{V: true}), "true"},
			{"var", makeQADT("QVar", runtime.StringVal{V: "x"}), "x"},
			{"string", makeQADT("QString", runtime.StringVal{V: "hi"}), `"hi"`},
			{"infix", makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "+"},
				makeQADT("QInt", runtime.IntVal{V: 1}),
				makeQADT("QInt", runtime.IntVal{V: 2}),
			}}), "(1 + 2)"},
			{"infix_malformed", makeQADT("QInfix", runtime.IntVal{V: 0}), "QInfix(0)"},
			{"app", makeQADT("QApp", runtime.TupleVal{Elems: []runtime.Value{
				makeQADT("QVar", runtime.StringVal{V: "f"}),
				makeQADT("QInt", runtime.IntVal{V: 3}),
			}}), "(f 3)"},
			{"app_malformed", makeQADT("QApp", runtime.IntVal{V: 0}), "QApp(0)"},
			{"lambda", makeQADT("QLambda", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "x"},
				makeQADT("QVar", runtime.StringVal{V: "x"}),
			}}), "(fn x -> x)"},
			{"lambda_malformed", makeQADT("QLambda", runtime.IntVal{V: 0}), "QLambda(0)"},
			{"let", makeQADT("QLet", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "x"},
				makeQADT("QInt", runtime.IntVal{V: 5}),
				makeQADT("QVar", runtime.StringVal{V: "x"}),
			}}), "(let x = 5 in x)"},
			{"let_malformed", makeQADT("QLet", runtime.IntVal{V: 0}), "QLet(0)"},
			{"unknown_tag", makeQADT("QCustom", runtime.IntVal{V: 9}), "QCustom(9)"},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				got := formatQuotedExpr(tc.val)
				if got != tc.want {
					t.Fatalf("formatQuotedExpr(%s) = %q, want %q", tc.name, got, tc.want)
				}
			})
		}
	})

	t.Run("evalQuotedExpr_all_forms_and_errors", func(t *testing.T) {
		vm := newMinimalStdlibVM()
		vm.Globals[vm.Prog.Strings.InternString("globalN")] = runtime.IntVal{V: 100}

		// Non-ADT passthrough & default unknown ADT passthrough
		v, err := evalQuotedExpr(vm, runtime.IntVal{V: 9}, map[string]runtime.Value{})
		if err != nil || !runtime.ValuesEqual(v, runtime.IntVal{V: 9}) {
			t.Fatalf("non-ADT eval failed: v=%v err=%v", v, err)
		}
		unknown := makeQADT("QUnknown", runtime.IntVal{V: 1})
		v, err = evalQuotedExpr(vm, unknown, map[string]runtime.Value{})
		if err != nil || !runtime.ValuesEqual(v, unknown) {
			t.Fatalf("default ADT eval failed: v=%v err=%v", v, err)
		}

		// Unit, Int, Float, Bool, String, QVar (env + global)
		if v, err := evalQuotedExpr(vm, makeQADT("QUnit", runtime.Unit), map[string]runtime.Value{}); err != nil || v != runtime.Unit {
			t.Fatalf("QUnit failed: v=%v err=%v", v, err)
		}
		if v, err := evalQuotedExpr(vm, makeQADT("QString", runtime.StringVal{V: "ok"}), map[string]runtime.Value{}); err != nil || v.String() != "ok" {
			t.Fatalf("QString failed: v=%v err=%v", v, err)
		}
		if v, err := evalQuotedExpr(vm, makeQADT("QVar", runtime.StringVal{V: "globalN"}), map[string]runtime.Value{}); err != nil || !runtime.ValuesEqual(v, runtime.IntVal{V: 100}) {
			t.Fatalf("QVar global failed: v=%v err=%v", v, err)
		}
		if _, err := evalQuotedExpr(vm, makeQADT("QVar", runtime.StringVal{V: "missingVar"}), map[string]runtime.Value{}); err == nil {
			t.Fatalf("expected unbound variable error")
		}

		// QLet + QLambda (with closure capture) + QApp
		// let k = 10 in (fn x -> x + k) 32 => 42
		lam := makeQADT("QLambda", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: "x"},
			makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "+"},
				makeQADT("QVar", runtime.StringVal{V: "x"}),
				makeQADT("QVar", runtime.StringVal{V: "k"}),
			}}),
		}})
		app := makeQADT("QApp", runtime.TupleVal{Elems: []runtime.Value{
			lam,
			makeQADT("QInt", runtime.IntVal{V: 32}),
		}})
		letExpr := makeQADT("QLet", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: "k"},
			makeQADT("QInt", runtime.IntVal{V: 10}),
			app,
		}})
		v, err = evalQuotedExpr(vm, letExpr, map[string]runtime.Value{"outer": runtime.IntVal{V: 1}})
		if err != nil || !runtime.ValuesEqual(v, runtime.IntVal{V: 42}) {
			t.Fatalf("QLet/QLambda/QApp failed: v=%v err=%v", v, err)
		}

		// Malformed payloads & propagating sub-expression errors
		badExprs := []runtime.Value{
			makeQADT("QInfix", runtime.IntVal{V: 0}),
			makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "+"},
				makeQADT("QVar", runtime.StringVal{V: "unboundL"}),
				makeQADT("QInt", runtime.IntVal{V: 1}),
			}}),
			makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "+"},
				makeQADT("QInt", runtime.IntVal{V: 1}),
				makeQADT("QVar", runtime.StringVal{V: "unboundR"}),
			}}),
			makeQADT("QLet", runtime.IntVal{V: 0}),
			makeQADT("QLet", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "x"},
				makeQADT("QVar", runtime.StringVal{V: "unboundRHS"}),
				makeQADT("QInt", runtime.IntVal{V: 1}),
			}}),
			makeQADT("QLambda", runtime.IntVal{V: 0}),
			makeQADT("QApp", runtime.IntVal{V: 0}),
			makeQADT("QApp", runtime.TupleVal{Elems: []runtime.Value{
				makeQADT("QVar", runtime.StringVal{V: "unboundFn"}),
				makeQADT("QInt", runtime.IntVal{V: 1}),
			}}),
			makeQADT("QApp", runtime.TupleVal{Elems: []runtime.Value{
				lam,
				makeQADT("QVar", runtime.StringVal{V: "unboundArg"}),
			}}),
		}
		for i, expr := range badExprs {
			if _, err := evalQuotedExpr(vm, expr, map[string]runtime.Value{}); err == nil {
				t.Fatalf("badExprs[%d] expected error, got nil", i)
			}
		}
	})

	t.Run("evalQuotedInfix_all_operators_and_errors", func(t *testing.T) {
		okCases := []struct {
			op   string
			l, r runtime.Value
			want runtime.Value
		}{
			{"+", runtime.IntVal{V: 3}, runtime.IntVal{V: 4}, runtime.IntVal{V: 7}},
			{"+", runtime.FloatVal{V: 1.5}, runtime.FloatVal{V: 2.5}, runtime.FloatVal{V: 4.0}},
			{"+", runtime.StringVal{V: "a"}, runtime.StringVal{V: "b"}, runtime.StringVal{V: "ab"}},
			{"-", runtime.IntVal{V: 10}, runtime.IntVal{V: 3}, runtime.IntVal{V: 7}},
			{"-", runtime.FloatVal{V: 5.5}, runtime.FloatVal{V: 2.0}, runtime.FloatVal{V: 3.5}},
			{"*", runtime.IntVal{V: 6}, runtime.IntVal{V: 7}, runtime.IntVal{V: 42}},
			{"*", runtime.FloatVal{V: 2.5}, runtime.FloatVal{V: 4.0}, runtime.FloatVal{V: 10.0}},
			{"/", runtime.IntVal{V: 20}, runtime.IntVal{V: 4}, runtime.IntVal{V: 5}},
			{"/", runtime.FloatVal{V: 9.0}, runtime.FloatVal{V: 2.0}, runtime.FloatVal{V: 4.5}},
			{"%", runtime.IntVal{V: 17}, runtime.IntVal{V: 5}, runtime.IntVal{V: 2}},
			{"=", runtime.IntVal{V: 3}, runtime.IntVal{V: 3}, runtime.BoolVal{V: true}},
			{"==", runtime.IntVal{V: 3}, runtime.IntVal{V: 4}, runtime.BoolVal{V: false}},
			{"<>", runtime.IntVal{V: 3}, runtime.IntVal{V: 4}, runtime.BoolVal{V: true}},
			{"<", runtime.IntVal{V: 2}, runtime.IntVal{V: 5}, runtime.BoolVal{V: true}},
			{"<=", runtime.IntVal{V: 5}, runtime.IntVal{V: 5}, runtime.BoolVal{V: true}},
			{">", runtime.IntVal{V: 6}, runtime.IntVal{V: 5}, runtime.BoolVal{V: true}},
			{">=", runtime.IntVal{V: 5}, runtime.IntVal{V: 6}, runtime.BoolVal{V: false}},
		}
		for _, tc := range okCases {
			got, err := evalQuotedInfix(tc.op, tc.l, tc.r)
			if err != nil || !runtime.ValuesEqual(got, tc.want) {
				t.Fatalf("evalQuotedInfix(%q, %v, %v) = (%v, %v), want %v", tc.op, tc.l, tc.r, got, err, tc.want)
			}
		}

		errCases := []struct {
			op   string
			l, r runtime.Value
		}{
			{"/", runtime.IntVal{V: 10}, runtime.IntVal{V: 0}},
			{"%", runtime.IntVal{V: 10}, runtime.IntVal{V: 0}},
			{"+", runtime.IntVal{V: 1}, runtime.StringVal{V: "x"}},
			{"^", runtime.IntVal{V: 2}, runtime.IntVal{V: 3}},
		}
		for _, tc := range errCases {
			if _, err := evalQuotedInfix(tc.op, tc.l, tc.r); err == nil {
				t.Fatalf("evalQuotedInfix(%q, %v, %v) expected error", tc.op, tc.l, tc.r)
			}
		}
	})

	t.Run("quote_end_to_end_fml", func(t *testing.T) {
		src := `
let q = <@ let a = 6 in (fn x -> a * x + 2) 5 @>
let s = Quote.toString q
let v = Quote.eval q
$"{s}={v}"
`
		res := runWithAllStdlib(t, src)
		sv, ok := res.(runtime.StringVal)
		if !ok || !strings.HasSuffix(sv.V, "=32") || !strings.Contains(sv.V, "let a = 6") {
			t.Fatalf("unexpected quotation result: %v", res)
		}
	})
}

func runCompWithDisposableBuiltins(t *testing.T, src string, disposed *atomic.Int32) (runtime.Value, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	s := p.Arena.Strings
	arrow := func(a, b types.TypeID) types.TypeID {
		return chk.Types.Add(types.TypeNode{Kind: types.TyArrow, Left: uint32(a), Right: uint32(b)})
	}
	optStr := chk.Types.Add(types.TypeNode{Kind: types.TyOption, Left: uint32(types.TypeString)})
	asyncStart, asyncCount := chk.Types.AddExtra([]types.TypeID{types.TypeString})
	asyncStr := chk.Types.Add(types.TypeNode{Kind: types.TyADT, Name: s.InternString("Async"), Left: asyncStart, Right: asyncCount})
	chk.Scopes[0][s.InternString("makeHandle")] = types.Binding{
		Scheme: types.TypeScheme{Body: arrow(types.TypeUnit, types.TypeString)},
	}
	chk.Scopes[0][s.InternString("openOptHandle")] = types.Binding{
		Scheme: types.TypeScheme{Body: arrow(types.TypeUnit, optStr)},
	}
	chk.Scopes[0][s.InternString("openAsyncHandle")] = types.Binding{
		Scheme: types.TypeScheme{Body: arrow(types.TypeUnit, asyncStr)},
	}
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	someID := prog.Strings.InternString("Some")
	newDisp := func() *runtime.DisposableVal {
		return &runtime.DisposableVal{
			Inner:     runtime.StringVal{V: "res"},
			OnDispose: func() { disposed.Add(1) },
		}
	}
	vm.DefineGlobal("makeHandle", &runtime.BuiltinVal{
		Name:  "makeHandle",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return newDisp(), nil
		},
	})
	vm.DefineGlobal("openOptHandle", &runtime.BuiltinVal{
		Name:  "openOptHandle",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.ADTVal{Tag: someID, TagName: "Some", Payload: newDisp()}, nil
		},
	})
	vm.DefineGlobal("openAsyncHandle", &runtime.BuiltinVal{
		Name:  "openAsyncHandle",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
				return newDisp(), nil
			}), nil
		},
	})
	return vm.Run()
}

func TestUseBangDisposalInComputationExpressions(t *testing.T) {
	t.Parallel()

	t.Run("option_use_bang_normal_exit", func(t *testing.T) {
		var disposed atomic.Int32
		src := `
let res = option {
    use! h = openOptHandle ()
    return h + "-ok"
}
Option.defaultValue "" res
`
		val, err := runCompWithDisposableBuiltins(t, src, &disposed)
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		if sv, ok := val.(runtime.StringVal); !ok || sv.V != "res-ok" {
			t.Fatalf("expected 'res-ok', got %v", val)
		}
		if disposed.Load() != 1 {
			t.Fatalf("expected option use! to dispose once on normal exit, got %d", disposed.Load())
		}
	})

	t.Run("option_use_bang_exception_unwind", func(t *testing.T) {
		var disposed atomic.Int32
		src := `
exception Boom of string
let out =
    try
        let _opt = option {
            use! h = openOptHandle ()
            raise (Boom (h + "-boom"))
            return h
        }
        "unreachable"
    with
    | Boom msg -> msg
out
`
		val, err := runCompWithDisposableBuiltins(t, src, &disposed)
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		if sv, ok := val.(runtime.StringVal); !ok || sv.V != "res-boom" {
			t.Fatalf("expected 'res-boom', got %v", val)
		}
		if disposed.Load() != 1 {
			t.Fatalf("expected option use! to dispose once on exception, got %d", disposed.Load())
		}
	})

	t.Run("async_use_bang_normal_and_exception", func(t *testing.T) {
		var disposedNormal atomic.Int32
		normalSrc := `
let wf = async {
    use! h = openAsyncHandle ()
    return h + "-async"
}
Async.RunSynchronously wf
`
		val, err := runCompWithDisposableBuiltins(t, normalSrc, &disposedNormal)
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		if sv, ok := val.(runtime.StringVal); !ok || sv.V != "res-async" {
			t.Fatalf("expected 'res-async', got %v", val)
		}
		if disposedNormal.Load() != 1 {
			t.Fatalf("expected async use! to dispose once on normal exit, got %d", disposedNormal.Load())
		}

		var disposedExn atomic.Int32
		exnSrc := `
exception AsyncBoom of string
let wf = async {
    use! h = openAsyncHandle ()
    raise (AsyncBoom (h + "-fail"))
    return h
}
try
    Async.RunSynchronously wf
with
| AsyncBoom msg -> msg
`
		val, err = runCompWithDisposableBuiltins(t, exnSrc, &disposedExn)
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		if sv, ok := val.(runtime.StringVal); !ok || sv.V != "res-fail" {
			t.Fatalf("expected 'res-fail', got %v", val)
		}
		if disposedExn.Load() != 1 {
			t.Fatalf("expected async use! to dispose once on exception, got %d", disposedExn.Load())
		}
	})

	t.Run("custom_builder_use_bang_normal_and_exception", func(t *testing.T) {
		var disposedNormal atomic.Int32
		normalSrc := `
let idBuilder = { Bind = fn m f -> f m; Return = fn x -> x; ReturnFrom = fn x -> x; Zero = fn () -> "" }
idBuilder {
    use! h = makeHandle ()
    return h + "-custom"
}
`
		val, err := runCompWithDisposableBuiltins(t, normalSrc, &disposedNormal)
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		if sv, ok := val.(runtime.StringVal); !ok || sv.V != "res-custom" {
			t.Fatalf("expected 'res-custom', got %v", val)
		}
		if disposedNormal.Load() != 1 {
			t.Fatalf("expected custom builder use! to dispose once on normal exit, got %d", disposedNormal.Load())
		}

		var disposedExn atomic.Int32
		exnSrc := `
exception CustomBoom of string
let idBuilder = { Bind = fn m f -> f m; Return = fn x -> x; ReturnFrom = fn x -> x; Zero = fn () -> "" }
try
    idBuilder {
        use! h = makeHandle ()
        raise (CustomBoom (h + "-err"))
        return h
    }
with
| CustomBoom msg -> msg
`
		val, err = runCompWithDisposableBuiltins(t, exnSrc, &disposedExn)
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		if sv, ok := val.(runtime.StringVal); !ok || sv.V != "res-err" {
			t.Fatalf("expected 'res-err', got %v", val)
		}
		if disposedExn.Load() != 1 {
			t.Fatalf("expected custom builder use! to dispose once on exception, got %d", disposedExn.Load())
		}
	})

	t.Run("seq_and_comp_plain_use_disposal", func(t *testing.T) {
		var disposed atomic.Int32
		src := `
let s1 = seq {
    use h1 = makeHandle ()
    yield h1 + "-seq-block"
}
let s2 = seq {
    use h2 = makeHandle () in yield (h2 + "-seq-in")
}
let opt = option {
    use h3 = makeHandle ()
    return h3 + "-opt-use"
}
let xs = Seq.toList s1
let ys = Seq.toList s2
let a = List.head xs
let b = List.head ys
let c = Option.defaultValue "" opt
a + "|" + b + "|" + c
`
		val, err := runCompWithDisposableBuiltins(t, src, &disposed)
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		want := "res-seq-block|res-seq-in|res-opt-use"
		if sv, ok := val.(runtime.StringVal); !ok || sv.V != want {
			t.Fatalf("expected %q, got %v", want, val)
		}
		if disposed.Load() != 3 {
			t.Fatalf("expected all 3 handles disposed, got %d", disposed.Load())
		}
	})
}

func buildNestedQLet(depth int) runtime.Value {
	// let v0 = 1 in let v1 = v0 + 1 in ... in v_{depth-1}
	var body runtime.Value = makeQADT("QVar", runtime.StringVal{V: fmt.Sprintf("v%d", depth-1)})
	for i := depth - 1; i >= 0; i-- {
		var rhs runtime.Value
		if i == 0 {
			rhs = makeQADT("QInt", runtime.IntVal{V: 1})
		} else {
			rhs = makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "+"},
				makeQADT("QVar", runtime.StringVal{V: fmt.Sprintf("v%d", i-1)}),
				makeQADT("QInt", runtime.IntVal{V: 1}),
			}})
		}
		body = makeQADT("QLet", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: fmt.Sprintf("v%d", i)},
			rhs,
			body,
		}})
	}
	return body
}

func TestM5F06QuotePersistentEnvIsolationAndShadowing(t *testing.T) {
	t.Parallel()
	vm := newMinimalStdlibVM()

	// 1. Deep nested QLet chain (depth 80) evaluates accurately with persistent env.
	deep := buildNestedQLet(80)
	got, err := evalQuotedExpr(vm, deep, nil)
	if err != nil {
		t.Fatalf("deep QLet eval failed: %v", err)
	}
	if iv, ok := got.(runtime.IntVal); !ok || iv.V != 80 {
		t.Fatalf("expected 80, got %v", got)
	}

	// 2. Shadowing isolation: (let x = 10 in (let x = 20 in x) + x) == 30
	shadowExpr := makeQADT("QLet", runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "x"},
		makeQADT("QInt", runtime.IntVal{V: 10}),
		makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: "+"},
			makeQADT("QLet", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "x"},
				makeQADT("QInt", runtime.IntVal{V: 20}),
				makeQADT("QVar", runtime.StringVal{V: "x"}),
			}}),
			makeQADT("QVar", runtime.StringVal{V: "x"}),
		}}),
	}})
	got, err = evalQuotedExpr(vm, shadowExpr, nil)
	if err != nil || !runtime.ValuesEqual(got, runtime.IntVal{V: 30}) {
		t.Fatalf("shadowing failed: got (%v, %v), want 30", got, err)
	}

	// 3. Closure capture isolation across sibling lambdas and repeated/concurrent calls.
	// let a = 100 in (fn x -> a + x)
	makeAdder := makeQADT("QLet", runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "a"},
		makeQADT("QInt", runtime.IntVal{V: 100}),
		makeQADT("QLambda", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: "x"},
			makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: "+"},
				makeQADT("QVar", runtime.StringVal{V: "a"}),
				makeQADT("QVar", runtime.StringVal{V: "x"}),
			}}),
		}}),
	}})
	adderVal, err := evalQuotedExpr(vm, makeAdder, nil)
	if err != nil {
		t.Fatalf("closure eval failed: %v", err)
	}
	for i := int64(0); i < 10; i++ {
		res, err := vm.Apply(adderVal, runtime.IntVal{V: i})
		if err != nil || !runtime.ValuesEqual(res, runtime.IntVal{V: 100 + i}) {
			t.Fatalf("closure call %d failed: got (%v, %v), want %d", i, res, err, 100+i)
		}
	}

	// Verify concurrent invocations of distinct closures sharing the same captured env are race-free.
	sharedEnv := &quoteEnv{name: "base", val: runtime.IntVal{V: 50}}
	lamExpr := makeQADT("QLambda", runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "x"},
		makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: "+"},
			makeQADT("QVar", runtime.StringVal{V: "base"}),
			makeQADT("QVar", runtime.StringVal{V: "x"}),
		}}),
	}})
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			wVM := vm.CloneForWorker()
			var st quoteEvalState
			fnVal, err := evalQuotedExprWithState(wVM, lamExpr, sharedEnv, &st)
			if err != nil {
				t.Errorf("goroutine %d closure creation failed: %v", id, err)
				return
			}
			for j := 0; j < 20; j++ {
				res, err := wVM.Apply(fnVal, runtime.IntVal{V: int64(id*100 + j)})
				if err != nil || !runtime.ValuesEqual(res, runtime.IntVal{V: int64(50 + id*100 + j)}) {
					t.Errorf("goroutine %d iter %d failed: got (%v, %v)", id, j, res, err)
					return
				}
			}
		}(g)
	}
	wg.Wait()
}

func BenchmarkM5F06QuoteEvalNestedLet(b *testing.B) {
	vm := newMinimalStdlibVM()
	expr := buildNestedQLet(60)
	quoteEval := vm.Globals[vm.Prog.Strings.InternString("Quote.eval")].(*runtime.BuiltinVal)
	args := []runtime.Value{expr}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := quoteEval.Fn(vm, args); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F06QuoteEvalClosureCalls(b *testing.B) {
	vm := newMinimalStdlibVM()
	// Wrap a lambda inside 30 nested QLet bindings, then invoke it 20 times.
	lam := makeQADT("QLambda", runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "x"},
		makeQADT("QInfix", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: "+"},
			makeQADT("QVar", runtime.StringVal{V: "x"}),
			makeQADT("QVar", runtime.StringVal{V: "v0"}),
		}}),
	}})
	expr := lam
	for i := 29; i >= 0; i-- {
		expr = makeQADT("QLet", runtime.TupleVal{Elems: []runtime.Value{
			runtime.StringVal{V: fmt.Sprintf("v%d", i)},
			makeQADT("QInt", runtime.IntVal{V: int64(i + 1)}),
			expr,
		}})
	}
	quoteEval := vm.Globals[vm.Prog.Strings.InternString("Quote.eval")].(*runtime.BuiltinVal)
	args := []runtime.Value{expr}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		fnVal, err := quoteEval.Fn(vm, args)
		if err != nil {
			b.Fatal(err)
		}
		for j := int64(0); j < 20; j++ {
			if _, err := vm.Apply(fnVal, runtime.IntVal{V: j}); err != nil {
				b.Fatal(err)
			}
		}
	}
}
