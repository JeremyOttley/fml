package stdlib

import (
	"strings"
	"testing"

	"fml/internal/ir"
	"fml/internal/runtime"
	"fml/internal/token"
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
