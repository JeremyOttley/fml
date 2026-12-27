package stdlib

import (
	"fmt"
	"math"
	"strings"

	"fml/internal/runtime"
)

const maxQuoteEvalDepth = 256

type quoteEvalState struct {
	depth int
}

// quoteEnv is an immutable persistent linked lexical environment for Quote.eval.
// Extending a scope (QLet) or capturing/invoking a closure (QLambda) is O(1)
// with zero map copying and full lexical isolation.
type quoteEnv struct {
	name   string
	val    runtime.Value
	parent *quoteEnv
}

func (e *quoteEnv) lookup(name string) (runtime.Value, bool) {
	for curr := e; curr != nil; curr = curr.parent {
		if curr.name == name {
			return curr.val, true
		}
	}
	return nil, false
}

func quoteEnvFromMap(m map[string]runtime.Value) *quoteEnv {
	var env *quoteEnv
	for k, v := range m {
		env = &quoteEnv{name: k, val: v, parent: env}
	}
	return env
}

var quoteBlockedGlobalPrefixes = []string{
	"File",
	"Http",
	"Sys",
	"Env",
	"Net",
	"Process",
	"OS",
	"IO",
	"Async",
	"Chan",
	"Mailbox",
	"ReplyChannel",
}

func isPrivilegedQuoteGlobalName(name string) bool {
	for _, prefix := range quoteBlockedGlobalPrefixes {
		if name == prefix || strings.HasPrefix(name, prefix+".") {
			return true
		}
	}
	switch name {
	case "async", "task", "print", "printfn", "Time.sleepMs":
		return true
	}
	return false
}

func checkQuoteValueAllowed(v runtime.Value) error {
	dv := runtime.Deref(v)
	if bv, ok := dv.(*runtime.BuiltinVal); ok && isPrivilegedQuoteGlobalName(bv.Name) {
		return fmt.Errorf("Quote.eval: execution of privileged builtin %q is denied", bv.Name)
	}
	return nil
}

// RegisterCompAndQuotes registers the built-in `option` and `result` builders
// (`Bind`, `Return`, `ReturnFrom`, `Zero`) and the `Quote` module (`Quote.toString`,
// `Quote.eval`) for AST quotations `<@ ... @>`.
// Each builder is a 4-field record of functions, and quotations use the `Expr`
// algebraic data type so user code can match or fold them directly.
func RegisterCompAndQuotes(vm *runtime.VM) {
	someID := vm.Prog.Strings.InternString("Some")
	noneID := vm.Prog.Strings.InternString("None")
	okID := vm.Prog.Strings.InternString("Ok")
	errID := vm.Prog.Strings.InternString("Error")

	// 1. `option { ... }` computation expression builder
	optBind := &runtime.BuiltinVal{
		Name:  "option.Bind",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			if !ok {
				return nil, fmt.Errorf("option.Bind: expected Option ADT, got %v", args[0])
			}
			if m.Tag == noneID || m.TagName == "None" {
				return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
			}
			return vm.Apply(runtime.Deref(args[1]), m.Payload)
		},
	}
	optReturn := &runtime.BuiltinVal{
		Name:  "option.Return",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.ADTVal{Tag: someID, TagName: "Some", Payload: runtime.DerefCell(args[0])}, nil
		},
	}
	optReturnFrom := &runtime.BuiltinVal{
		Name:  "option.ReturnFrom",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.DerefCell(args[0]), nil
		},
	}
	optZero := &runtime.BuiltinVal{
		Name:  "option.Zero",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
		},
	}
	defineModuleRecord(vm, "option", map[string]runtime.Value{
		"Bind":       optBind,
		"Return":     optReturn,
		"ReturnFrom": optReturnFrom,
		"Zero":       optZero,
	})

	// 2. `result { ... }` computation expression builder
	resBind := &runtime.BuiltinVal{
		Name:  "result.Bind",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			if !ok {
				return nil, fmt.Errorf("result.Bind: expected Result ADT, got %v", args[0])
			}
			if m.Tag == errID || m.TagName == "Error" {
				return m, nil
			}
			return vm.Apply(runtime.Deref(args[1]), m.Payload)
		},
	}
	resReturn := &runtime.BuiltinVal{
		Name:  "result.Return",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.ADTVal{Tag: okID, TagName: "Ok", Payload: runtime.DerefCell(args[0])}, nil
		},
	}
	resReturnFrom := &runtime.BuiltinVal{
		Name:  "result.ReturnFrom",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.DerefCell(args[0]), nil
		},
	}
	resZero := &runtime.BuiltinVal{
		Name:  "result.Zero",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.ADTVal{Tag: okID, TagName: "Ok", Payload: runtime.Unit}, nil
		},
	}
	defineModuleRecord(vm, "result", map[string]runtime.Value{
		"Bind":       resBind,
		"Return":     resReturn,
		"ReturnFrom": resReturnFrom,
		"Zero":       resZero,
	})

	// 3. `Quote` module for first-class AST quotations <@ ... @>
	quoteToString := &runtime.BuiltinVal{
		Name:  "Quote.toString",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.StringVal{V: formatQuotedExpr(runtime.Deref(args[0]))}, nil
		},
	}
	quoteEval := &runtime.BuiltinVal{
		Name:  "Quote.eval",
		Arity: 1,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			var state quoteEvalState
			return evalQuotedExprWithState(vm, runtime.Deref(args[0]), nil, &state)
		},
	}
	defineModuleRecord(vm, "Quote", map[string]runtime.Value{
		"toString": quoteToString,
		"eval":     quoteEval,
	})
}

func formatQuotedExpr(v runtime.Value) string {
	adt, ok := runtime.Deref(v).(runtime.ADTVal)
	if !ok {
		return v.String()
	}
	switch adt.TagName {
	case "QUnit":
		return "()"
	case "QInt", "QFloat", "QBool", "QVar":
		return runtime.Deref(adt.Payload).String()
	case "QString":
		return fmt.Sprintf("%q", runtime.Deref(adt.Payload).String())
	case "QInfix":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 3 {
			return adt.String()
		}
		op := runtime.Deref(tup.Elems[0]).String()
		l := formatQuotedExpr(tup.Elems[1])
		r := formatQuotedExpr(tup.Elems[2])
		return fmt.Sprintf("(%s %s %s)", l, op, r)
	case "QApp":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 2 {
			return adt.String()
		}
		fn := formatQuotedExpr(tup.Elems[0])
		arg := formatQuotedExpr(tup.Elems[1])
		return fmt.Sprintf("(%s %s)", fn, arg)
	case "QLambda":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 2 {
			return adt.String()
		}
		param := runtime.Deref(tup.Elems[0]).String()
		body := formatQuotedExpr(tup.Elems[1])
		return fmt.Sprintf("(fn %s -> %s)", param, body)
	case "QLet":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 3 {
			return adt.String()
		}
		name := runtime.Deref(tup.Elems[0]).String()
		rhs := formatQuotedExpr(tup.Elems[1])
		body := formatQuotedExpr(tup.Elems[2])
		return fmt.Sprintf("(let %s = %s in %s)", name, rhs, body)
	case "QIf":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 3 {
			return adt.String()
		}
		c := formatQuotedExpr(tup.Elems[0])
		t := formatQuotedExpr(tup.Elems[1])
		e := formatQuotedExpr(tup.Elems[2])
		return fmt.Sprintf("(if %s then %s else %s)", c, t, e)
	case "QUnary":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 2 {
			return adt.String()
		}
		op := runtime.Deref(tup.Elems[0]).String()
		x := formatQuotedExpr(tup.Elems[1])
		return fmt.Sprintf("(%s %s)", op, x)
	default:
		return adt.String()
	}
}

func evalQuotedExpr(vm *runtime.VM, v runtime.Value, env map[string]runtime.Value) (runtime.Value, error) {
	var state quoteEvalState
	return evalQuotedExprWithState(vm, v, quoteEnvFromMap(env), &state)
}

func evalQuotedExprWithState(vm *runtime.VM, v runtime.Value, env *quoteEnv, state *quoteEvalState) (runtime.Value, error) {
	if vm != nil && vm.Ctx != nil {
		select {
		case <-vm.Ctx.Done():
			return nil, runtime.ErrExecutionCancelled
		default:
		}
	}
	state.depth++
	if state.depth > maxQuoteEvalDepth {
		state.depth--
		return nil, fmt.Errorf("Quote.eval: maximum recursion depth (%d) exceeded", maxQuoteEvalDepth)
	}
	defer func() { state.depth-- }()

	adt, ok := runtime.Deref(v).(runtime.ADTVal)
	if !ok {
		return v, nil
	}
	switch adt.TagName {
	case "QUnit":
		return runtime.Unit, nil
	case "QInt", "QFloat", "QBool", "QString":
		return runtime.Deref(adt.Payload), nil
	case "QVar":
		name := runtime.Deref(adt.Payload).String()
		if val, ok := env.lookup(name); ok {
			if err := checkQuoteValueAllowed(val); err != nil {
				return nil, err
			}
			return val, nil
		}
		if isPrivilegedQuoteGlobalName(name) {
			return nil, fmt.Errorf("Quote.eval: access to privileged global %q is denied", name)
		}
		if id, ok := vm.Prog.Strings.LookupString(name); ok {
			if val, found := vm.Globals[id]; found {
				dv := runtime.Deref(val)
				if err := checkQuoteValueAllowed(dv); err != nil {
					return nil, err
				}
				return dv, nil
			}
		}
		return nil, fmt.Errorf("Quote.eval: unbound variable %q", name)
	case "QUnary":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 2 {
			return nil, fmt.Errorf("Quote.eval: malformed QUnary payload")
		}
		op := runtime.Deref(tup.Elems[0]).String()
		val, err := evalQuotedExprWithState(vm, tup.Elems[1], env, state)
		if err != nil {
			return nil, err
		}
		dv := runtime.Deref(val)
		switch op {
		case "-":
			if iv, ok := dv.(runtime.IntVal); ok {
				if iv.V == math.MinInt64 {
					return nil, fmt.Errorf("Quote.eval: integer overflow in unary negation")
				}
				return runtime.IntVal{V: -iv.V}, nil
			}
			if fv, ok := dv.(runtime.FloatVal); ok {
				return runtime.FloatVal{V: -fv.V}, nil
			}
		case "not", "!":
			if bv, ok := dv.(runtime.BoolVal); ok {
				return runtime.BoolVal{V: !bv.V}, nil
			}
		}
		return nil, fmt.Errorf("Quote.eval: unsupported unary operator %q", op)
	case "QInfix":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 3 {
			return nil, fmt.Errorf("Quote.eval: malformed QInfix payload")
		}
		op := runtime.Deref(tup.Elems[0]).String()
		lv, err := evalQuotedExprWithState(vm, tup.Elems[1], env, state)
		if err != nil {
			return nil, err
		}
		if op == "&&" {
			lb, okB := runtime.Deref(lv).(runtime.BoolVal)
			if !okB {
				return nil, fmt.Errorf("Quote.eval: operator %q expects bool operands", op)
			}
			if !lb.V {
				return runtime.BoolVal{V: false}, nil
			}
			rv, err := evalQuotedExprWithState(vm, tup.Elems[2], env, state)
			if err != nil {
				return nil, err
			}
			rb, okR := runtime.Deref(rv).(runtime.BoolVal)
			if !okR {
				return nil, fmt.Errorf("Quote.eval: operator %q expects bool operands", op)
			}
			return runtime.BoolVal{V: rb.V}, nil
		}
		if op == "||" {
			lb, okB := runtime.Deref(lv).(runtime.BoolVal)
			if !okB {
				return nil, fmt.Errorf("Quote.eval: operator %q expects bool operands", op)
			}
			if lb.V {
				return runtime.BoolVal{V: true}, nil
			}
			rv, err := evalQuotedExprWithState(vm, tup.Elems[2], env, state)
			if err != nil {
				return nil, err
			}
			rb, okR := runtime.Deref(rv).(runtime.BoolVal)
			if !okR {
				return nil, fmt.Errorf("Quote.eval: operator %q expects bool operands", op)
			}
			return runtime.BoolVal{V: rb.V}, nil
		}
		rv, err := evalQuotedExprWithState(vm, tup.Elems[2], env, state)
		if err != nil {
			return nil, err
		}
		return evalQuotedInfix(op, lv, rv)
	case "QIf":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 3 {
			return nil, fmt.Errorf("Quote.eval: malformed QIf payload")
		}
		condVal, err := evalQuotedExprWithState(vm, tup.Elems[0], env, state)
		if err != nil {
			return nil, err
		}
		bv, okB := runtime.Deref(condVal).(runtime.BoolVal)
		if !okB {
			return nil, fmt.Errorf("Quote.eval: QIf condition expected bool, got %v", condVal)
		}
		if bv.V {
			return evalQuotedExprWithState(vm, tup.Elems[1], env, state)
		}
		return evalQuotedExprWithState(vm, tup.Elems[2], env, state)
	case "QLet":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 3 {
			return nil, fmt.Errorf("Quote.eval: malformed QLet payload")
		}
		name := runtime.Deref(tup.Elems[0]).String()
		rhsVal, err := evalQuotedExprWithState(vm, tup.Elems[1], env, state)
		if err != nil {
			return nil, err
		}
		childEnv := &quoteEnv{name: name, val: rhsVal, parent: env}
		return evalQuotedExprWithState(vm, tup.Elems[2], childEnv, state)
	case "QLambda":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 2 {
			return nil, fmt.Errorf("Quote.eval: malformed QLambda payload")
		}
		param := runtime.Deref(tup.Elems[0]).String()
		body := tup.Elems[1]
		captured := env
		return &runtime.BuiltinVal{
			Name:  "quoted_lambda",
			Arity: 1,
			Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
				callEnv := &quoteEnv{name: param, val: runtime.Deref(args[0]), parent: captured}
				return evalQuotedExprWithState(vm, body, callEnv, state)
			},
		}, nil
	case "QApp":
		tup, ok := runtime.Deref(adt.Payload).(runtime.TupleVal)
		if !ok || len(tup.Elems) < 2 {
			return nil, fmt.Errorf("Quote.eval: malformed QApp payload")
		}
		fnVal, err := evalQuotedExprWithState(vm, tup.Elems[0], env, state)
		if err != nil {
			return nil, err
		}
		if err := checkQuoteValueAllowed(fnVal); err != nil {
			return nil, err
		}
		argVal, err := evalQuotedExprWithState(vm, tup.Elems[1], env, state)
		if err != nil {
			return nil, err
		}
		return vm.Apply(fnVal, argVal)
	case "QTuple":
		elems := runtime.ListToSlice(runtime.Deref(adt.Payload))
		out := make([]runtime.Value, len(elems))
		for i, e := range elems {
			ev, err := evalQuotedExprWithState(vm, e, env, state)
			if err != nil {
				return nil, err
			}
			out[i] = ev
		}
		return runtime.TupleVal{Elems: out}, nil
	case "QList":
		elems := runtime.ListToSlice(runtime.Deref(adt.Payload))
		out := make([]runtime.Value, len(elems))
		for i, e := range elems {
			ev, err := evalQuotedExprWithState(vm, e, env, state)
			if err != nil {
				return nil, err
			}
			out[i] = ev
		}
		return runtime.SliceToList(out), nil
	default:
		return adt, nil
	}
}

func evalQuotedInfix(op string, l, r runtime.Value) (runtime.Value, error) {
	l = runtime.Deref(l)
	r = runtime.Deref(r)
	switch op {
	case "+":
		if li, ok := l.(runtime.IntVal); ok {
			if ri, okR := r.(runtime.IntVal); okR {
				return runtime.IntVal{V: li.V + ri.V}, nil
			}
		}
		if lf, ok := l.(runtime.FloatVal); ok {
			if rf, okR := r.(runtime.FloatVal); okR {
				return runtime.FloatVal{V: lf.V + rf.V}, nil
			}
		}
		if ls, ok := l.(runtime.StringVal); ok {
			if rs, okR := r.(runtime.StringVal); okR {
				return runtime.StringVal{V: ls.V + rs.V}, nil
			}
		}
	case "^":
		if ls, ok := l.(runtime.StringVal); ok {
			if rs, okR := r.(runtime.StringVal); okR {
				return runtime.StringVal{V: ls.V + rs.V}, nil
			}
		}
	case "-":
		if li, ok := l.(runtime.IntVal); ok {
			if ri, okR := r.(runtime.IntVal); okR {
				return runtime.IntVal{V: li.V - ri.V}, nil
			}
		}
		if lf, ok := l.(runtime.FloatVal); ok {
			if rf, okR := r.(runtime.FloatVal); okR {
				return runtime.FloatVal{V: lf.V - rf.V}, nil
			}
		}
	case "*":
		if li, ok := l.(runtime.IntVal); ok {
			if ri, okR := r.(runtime.IntVal); okR {
				return runtime.IntVal{V: li.V * ri.V}, nil
			}
		}
		if lf, ok := l.(runtime.FloatVal); ok {
			if rf, okR := r.(runtime.FloatVal); okR {
				return runtime.FloatVal{V: lf.V * rf.V}, nil
			}
		}
	case "/":
		if li, ok := l.(runtime.IntVal); ok {
			if ri, okR := r.(runtime.IntVal); okR {
				if ri.V == 0 {
					return nil, fmt.Errorf("Quote.eval: division by zero")
				}
				if li.V == math.MinInt64 && ri.V == -1 {
					return nil, fmt.Errorf("Quote.eval: integer overflow in division")
				}
				return runtime.IntVal{V: li.V / ri.V}, nil
			}
		}
		if lf, ok := l.(runtime.FloatVal); ok {
			if rf, okR := r.(runtime.FloatVal); okR {
				if rf.V == 0 {
					return nil, fmt.Errorf("Quote.eval: division by zero")
				}
				return runtime.FloatVal{V: lf.V / rf.V}, nil
			}
		}
	case "%":
		if li, ok := l.(runtime.IntVal); ok {
			if ri, okR := r.(runtime.IntVal); okR {
				if ri.V == 0 {
					return nil, fmt.Errorf("Quote.eval: division by zero")
				}
				return runtime.IntVal{V: li.V % ri.V}, nil
			}
		}
	case "&&":
		if lb, ok := l.(runtime.BoolVal); ok {
			if rb, okR := r.(runtime.BoolVal); okR {
				return runtime.BoolVal{V: lb.V && rb.V}, nil
			}
		}
	case "||":
		if lb, ok := l.(runtime.BoolVal); ok {
			if rb, okR := r.(runtime.BoolVal); okR {
				return runtime.BoolVal{V: lb.V || rb.V}, nil
			}
		}
	case "=", "==":
		return runtime.BoolVal{V: runtime.CompareValues(l, r) == 0}, nil
	case "<>", "!=":
		return runtime.BoolVal{V: runtime.CompareValues(l, r) != 0}, nil
	case "<":
		return runtime.BoolVal{V: runtime.CompareValues(l, r) < 0}, nil
	case "<=":
		return runtime.BoolVal{V: runtime.CompareValues(l, r) <= 0}, nil
	case ">":
		return runtime.BoolVal{V: runtime.CompareValues(l, r) > 0}, nil
	case ">=":
		return runtime.BoolVal{V: runtime.CompareValues(l, r) >= 0}, nil
	}
	return nil, fmt.Errorf("Quote.eval: unsupported operator %q", op)
}
