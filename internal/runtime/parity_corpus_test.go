package runtime

import (
	"bytes"
	"context"
	"errors"
	"math"
	"strings"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func evalTreeAndBytecodeParity(t *testing.T, src string, opt bool, skipTypecheck bool, setup func(*VM)) (Value, Value, string, string, error, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v\nsrc:\n%s", err, src)
	}
	var ta *types.TypeArena
	if !skipTypecheck {
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("typecheck failed: %v\nsrc:\n%s", err, src)
		}
		ta = chk.Types
	}
	prog := ir.Lower(p.Arena, ta, root)
	if opt {
		ir.Optimize(prog)
	}

	var outTW, outBC bytes.Buffer
	vmTW := NewVM(prog)
	vmTW.Stdout = &outTW
	if setup != nil {
		setup(vmTW)
	}
	vTW, errTW := vmTW.RunTreeWalk()

	vmBC := NewVM(prog)
	vmBC.Stdout = &outBC
	if setup != nil {
		setup(vmBC)
	}
	vBC, errBC := vmBC.Run()
	return vTW, vBC, outTW.String(), outBC.String(), errTW, errBC
}

func TestRuntimeParityCorpus(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name          string
		src           string
		wantVal       string
		wantOut       string
		skipTypecheck bool
		setup         func(*VM)
	}{
		{
			name: "short_circuit_and_or_with_side_effects",
			src: `
let mutable c = 0
let bump b =
    c <- c + 1
    b
let a = false && (bump true)
let b = true || (bump false)
let d = true && (bump false)
let e = false || (bump true)
(a, b, d, e, c)
`,
			wantVal: "(false, true, false, true, 2)",
		},
		{
			name: "try_finally_overrides_body_and_normal",
			src: `
let r1 =
    try
        try
            raise "body"
        finally
            raise "fin"
    with
    | Failure m -> m
let r2 =
    try
        try
            "ok"
        finally
            raise "fin2"
    with
    | Failure m -> m
(r1, r2)
`,
			wantVal: "(fin, fin2)",
		},
		{
			name: "64bit_switch_tags_no_truncation",
			src: `
let f n =
    match n with
    | 0 -> "z"
    | 1 -> "o"
    | 4294967296 -> "2p32"
    | -1 -> "neg1"
    | _ -> "other"
(f 0, f 1, f 4294967296, f 8589934592, f (-1))
`,
			wantVal: "(z, o, 2p32, other, neg1)",
		},
		{
			name: "three_way_mutual_rec_closures",
			src: `
let run () =
    let rec f n = if n <= 0 then 1 else g (n - 1)
    and g n = if n <= 0 then 2 else h (n - 1)
    and h n = if n <= 0 then 3 else f (n - 1)
    (f 6, g 6, h 6, f 7)
run ()
`,
			wantVal: "(1, 2, 3, 2)",
		},
		{
			name: "qualified_stdlib_lookup_and_local_shadowing",
			src: `
let a = M.add 10 20
let b =
    let M = { add = 99 }
    M.add
let c = M.add 1 2
(a, b, c)
`,
			wantVal:       "(30, 99, 3)",
			skipTypecheck: true,
			setup: func(vm *VM) {
				vm.DefineBuiltin("M.add", 2, func(_ *VM, args []Value) (Value, error) {
					return IntVal{V: Deref(args[0]).(IntVal).V + Deref(args[1]).(IntVal).V}, nil
				})
			},
		},
		{
			name: "qualified_lookup_global_shadowing",
			src: `
let r = M.val1
r
`,
			wantVal:       "77",
			skipTypecheck: true,
			setup: func(vm *VM) {
				rec := NewRecordVal(1, true)
				rec.PutFieldInit(vm.Prog.Strings.InternString("val1"), "val1", IntVal{V: 77})
				vm.DefineGlobal("M", rec)
				vm.DefineGlobal("M.val1", IntVal{V: 999})
			},
		},
		{
			name: "multi_arg_builtin_and_curried_tail_calls",
			src: `
let mkAdder a = fn b -> fn c -> a + b + c
let rec loop n acc =
    if n <= 0 then acc
    else (mkAdder n) acc 0 |> (fn next -> loop (n - 1) next)
let bSum = add3 10 20 30
let dSum = (getFn 5) 6 7
let tRes =
    let f = mkAdder 1
    f 2 3
(bSum, dSum, tRes, loop 20 0)
`,
			wantVal:       "(60, 18, 6, 210)",
			skipTypecheck: true,
			setup: func(vm *VM) {
				vm.DefineBuiltin("add3", 3, func(_ *VM, args []Value) (Value, error) {
					return IntVal{V: Deref(args[0]).(IntVal).V + Deref(args[1]).(IntVal).V + Deref(args[2]).(IntVal).V}, nil
				})
				vm.DefineBuiltin("getFn", 1, func(_ *VM, args []Value) (Value, error) {
					a := Deref(args[0]).(IntVal).V
					return &BuiltinVal{
						Name:  "inner2",
						Arity: 2,
						Fn: func(_ *VM, a2 []Value) (Value, error) {
							return IntVal{V: a + Deref(a2[0]).(IntVal).V + Deref(a2[1]).(IntVal).V}, nil
						},
					}, nil
				})
			},
		},
		{
			name: "core_builtins_id_fst_snd_print_printfn_not",
			src: `
let a = id 42
let b = fst (10, 20)
let c = snd (10, 20)
let d = not true
let e = not false
print "hi:"
printfn "%d" a
printfn "%s" "ok"
printfn "%v" b
printfn c
(a, b, c, d, e)
`,
			wantVal:       "(42, 10, 20, false, true)",
			wantOut:       "hi:42\nok\n10\n20\n",
			skipTypecheck: true,
		},
		{
			name: "mutable_global_local_and_captured_stores",
			src: `
let mutable g = 1
g <- g + 9
let make () =
    let mutable loc = 5
    loc <- loc + 1
    let inc d =
        loc <- loc + d
        g <- g + d
        loc
    inc
let f = make ()
let x = f 4
(g, x)
`,
			wantVal: "(14, 10)",
		},
		{
			name: "structural_array_and_nan_comparisons",
			src: `
let nan = 0.0 / 0.0
let a = [|1; 2|] = [|1; 2|]
let b = [|1; 2|] < [|1; 3|]
let c = [|1; 2; 0|] > [|1; 2|]
let d = nan = nan
let e = nan != nan
let f = nan < 1.0
let g = nan <= 1.0
let h = nan > 1.0
let i = nan >= 1.0
let j = (nan, 1) < (2.0, 1)
let k = [|nan|] = [|nan|]
(a, b, c, d, e, f, g, h, i, j, k)
`,
			wantVal: "(true, true, true, false, true, false, false, false, false, false, false)",
		},
		{
			name: "use_in_expr_named_and_wildcard_and_captured",
			src: `
let r1 =
    use x = mkRes "named_in" in
    x + "!"
let r2 =
    use _ = mkRes "wild_in" in
    "wild_ok"
let r3 =
    let f () =
        use cap = mkRes "cap_use"
        let g () = cap
        g ()
    f ()
(r1, r2, r3)
`,
			wantVal:       "(named_in!, wild_ok, cap_use)",
			skipTypecheck: true,
			setup: func(vm *VM) {
				vm.DefineBuiltin("mkRes", 1, func(_ *VM, args []Value) (Value, error) {
					name := Deref(args[0]).String()
					return &DisposableVal{Inner: StringVal{V: name}, OnDispose: func() {}}, nil
				})
			},
		},
		{
			name: "for_in_list_and_array_and_downto",
			src: `
let mutable sum = 0
for i = 5 downto 1 do
    sum <- sum + i
for x in [10; 20; 30] do
    sum <- sum + x
for y in [|100; 200|] do
    sum <- sum + y
sum
`,
			wantVal: "375",
		},
		{
			name: "string_interpolation_formats",
			src: `
let f = 3.14159
let n = 42
let p = 0.25
let s = $"{f:0.00}|{f:F3}|{f:.1f}|{n:0000}|{n:D4}|{n:x}|{n:X}|{p:P1}|{n:%04d}"
s
`,
			wantVal: "3.14|3.142|3.1|0042|0042|2a|2A|25.0%|0042",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			for _, opt := range []bool{false, true} {
				vTW, vBC, outTW, outBC, errTW, errBC := evalTreeAndBytecodeParity(t, tc.src, opt, tc.skipTypecheck, tc.setup)
				if errTW != nil || errBC != nil {
					t.Fatalf("opt=%v: unexpected err TW=%v BC=%v", opt, errTW, errBC)
				}
				if vTW.String() != tc.wantVal || vBC.String() != tc.wantVal {
					t.Fatalf("opt=%v: val mismatch TW=%q BC=%q want=%q", opt, vTW.String(), vBC.String(), tc.wantVal)
				}
				if tc.wantOut != "" && (outTW != tc.wantOut || outBC != tc.wantOut) {
					t.Fatalf("opt=%v: stdout mismatch TW=%q BC=%q want=%q", opt, outTW, outBC, tc.wantOut)
				}
			}
		})
	}
}

func TestRuntimeUseDisposalAndFatalFinallyParity(t *testing.T) {
	t.Parallel()

	// 1. Verify exact disposal order for `use _`, `use x in ...`, destructuring `use (a, b)`, and captured `use`
	src := `
let run () =
    use _ = mkRes "w1"
    use (a, b) = (mkRes "p1", mkRes "p2")
    let inner =
        use c = mkRes "in1" in
        use _ = mkRes "in_w" in
        let keep () = a + ":" + b + ":" + c in
        keep ()
    inner
run ()
`
	for _, opt := range []bool{false, true} {
		var logTW, logBC []string
		mkSetup := func(log *[]string) func(*VM) {
			return func(vm *VM) {
				vm.DefineBuiltin("mkRes", 1, func(_ *VM, args []Value) (Value, error) {
					name := Deref(args[0]).String()
					return &DisposableVal{
						Inner: StringVal{V: name},
						OnDispose: func() {
							*log = append(*log, name)
						},
					}, nil
				})
			}
		}
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		prog := ir.Lower(p.Arena, nil, root)
		if opt {
			ir.Optimize(prog)
		}

		vmTW := NewVM(prog)
		mkSetup(&logTW)(vmTW)
		vTW, errTW := vmTW.RunTreeWalk()
		if errTW != nil || vTW.String() != "p1:p2:in1" {
			t.Fatalf("opt=%v tree: v=%v err=%v", opt, vTW, errTW)
		}

		vmBC := NewVM(prog)
		mkSetup(&logBC)(vmBC)
		vBC, errBC := vmBC.Run()
		if errBC != nil || vBC.String() != "p1:p2:in1" {
			t.Fatalf("opt=%v bc: v=%v err=%v", opt, vBC, errBC)
		}

		wantLog := "in_w,in1,p2,p1,w1"
		if strings.Join(logTW, ",") != wantLog || strings.Join(logBC, ",") != wantLog {
			t.Fatalf("opt=%v disposal order mismatch: TW=%v BC=%v want=%s", opt, logTW, logBC, wantLog)
		}
	}

	// 2. Fatal step limit inside `use` body still disposes resource (including captured `use` resource)
	srcFatalUse := `
let rec spin n = spin (n + 1)
let run () =
    use r = mkRes "fatal_res"
    let get () = r
    let _ = get ()
    spin 0
run ()
`
	for _, opt := range []bool{false, true} {
		disposedTW := false
		disposedBC := false
		p, root, err := parser.ParseSource([]byte(srcFatalUse), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		prog := ir.Lower(p.Arena, nil, root)
		if opt {
			ir.Optimize(prog)
		}

		vmTW := NewVM(prog)
		vmTW.SetStepLimit(300)
		vmTW.DefineBuiltin("mkRes", 1, func(_ *VM, args []Value) (Value, error) {
			return &DisposableVal{Inner: args[0], OnDispose: func() { disposedTW = true }}, nil
		})
		if _, err := vmTW.RunTreeWalk(); !IsFatalRuntimeError(err) {
			t.Fatalf("opt=%v tree: expected fatal error, got %v", opt, err)
		}

		vmBC := NewVM(prog)
		vmBC.SetStepLimit(300)
		vmBC.DefineBuiltin("mkRes", 1, func(_ *VM, args []Value) (Value, error) {
			return &DisposableVal{Inner: args[0], OnDispose: func() { disposedBC = true }}, nil
		})
		if _, err := vmBC.Run(); !IsFatalRuntimeError(err) {
			t.Fatalf("opt=%v bc: expected fatal error, got %v", opt, err)
		}
		if !disposedTW || !disposedBC {
			t.Fatalf("opt=%v: expected resource disposed on fatal error (TW=%v BC=%v)", opt, disposedTW, disposedBC)
		}
	}

	// 3. Call depth limit exceeded via single-arg AND multi-arg non-tail recursion
	srcDepth := `
let rec deep1 n = if n <= 0 then 0 else 1 + deep1 (n - 1)
deep1 50
`
	srcDepthMulti := `
let rec mk a = fn b -> if a <= 0 then b else 1 + ((mk (a - 1)) b)
(mk 50) 0
`
	for _, srcCase := range []string{srcDepth, srcDepthMulti} {
		p, root, err := parser.ParseSource([]byte(srcCase), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		prog := ir.Lower(p.Arena, nil, root)

		vmTW := NewVM(prog)
		vmTW.SetCallDepthLimit(10)
		if _, err := vmTW.RunTreeWalk(); !errors.Is(err, ErrCallDepthExceeded) {
			t.Fatalf("tree: expected ErrCallDepthExceeded, got %v", err)
		}
		vmBC := NewVM(prog)
		vmBC.SetCallDepthLimit(10)
		if _, err := vmBC.Run(); !errors.Is(err, ErrCallDepthExceeded) {
			t.Fatalf("bc: expected ErrCallDepthExceeded, got %v", err)
		}
	}

	// 4. For-loop step limit / error propagation in both Tree VM and Bytecode VM
	srcLoopErr := `
let mutable s = 0
for i = 1 to 10000 do
    s <- s + i
s
`
	srcForInArrErr := `
let mutable s = 0
for x in [|1; 2; 3; 4; 5; 6; 7; 8; 9; 10|] do
    if x == 5 then raise "arr_boom" else s <- s + x
s
`
	srcForInListErr := `
let mutable s = 0
for x in [1; 2; 3; 4; 5; 6] do
    if x == 4 then raise "list_boom" else s <- s + x
s
`
	for _, tc := range []struct {
		src      string
		maxSteps int64
		wantSub  string
	}{
		{srcLoopErr, 150, "step limit exceeded"},
		{srcForInArrErr, 0, "arr_boom"},
		{srcForInListErr, 0, "list_boom"},
	} {
		p, root, err := parser.ParseSource([]byte(tc.src), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		prog := ir.Lower(p.Arena, nil, root)
		vmTW := NewVM(prog)
		if tc.maxSteps > 0 {
			vmTW.SetStepLimit(tc.maxSteps)
		}
		_, errTW := vmTW.RunTreeWalk()
		vmBC := NewVM(prog)
		if tc.maxSteps > 0 {
			vmBC.SetStepLimit(tc.maxSteps)
		}
		_, errBC := vmBC.Run()
		if errTW == nil || errBC == nil || !strings.Contains(errTW.Error(), tc.wantSub) || !strings.Contains(errBC.Error(), tc.wantSub) {
			t.Fatalf("expected error %q in both VMs, got TW=%v BC=%v", tc.wantSub, errTW, errBC)
		}
	}
}

func TestRuntimeExportedHelpersAndEdgeCoverage(t *testing.T) {
	t.Parallel()

	// 1. CheckLimitsBatch: normal, step limit exceeded, cancelled context
	vm := NewVM(&ir.Program{Strings: token.NewStringTable(64, 16)})
	vm.SetCallDepthLimit(-1)
	if got := vm.effectiveMaxCallDepth(); got != 0 {
		t.Fatalf("expected unlimited call depth 0 for negative limit, got %d", got)
	}
	extraField := vm.Prog.Strings.InternString("late_field")
	if fn := vm.fieldName(extraField); fn != "late_field" {
		t.Fatalf("expected fieldName fallback 'late_field', got %q", fn)
	}
	if err := vm.CheckLimitsBatch(5); err != nil {
		t.Fatalf("CheckLimitsBatch unexpected err: %v", err)
	}
	vm.SetStepLimit(10)
	if err := vm.CheckLimitsBatch(6); !errors.Is(err, ErrStepLimitExceeded) {
		t.Fatalf("expected ErrStepLimitExceeded, got %v", err)
	}
	vmCtx := NewVM(nil)
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	vmCtx.SetContext(ctx)
	if err := vmCtx.CheckLimitsBatch(1); !errors.Is(err, ErrExecutionCancelled) {
		t.Fatalf("expected ErrExecutionCancelled, got %v", err)
	}

	// 2. ListToSlice: empty, non-empty, non-list
	if elems := ListToSlice(EmptyList); len(elems) != 0 {
		t.Fatalf("ListToSlice(EmptyList): %v", elems)
	}
	l := SliceToList([]Value{IntVal{V: 1}, IntVal{V: 2}, IntVal{V: 3}})
	if elems := ListToSlice(l); len(elems) != 3 || elems[2].(IntVal).V != 3 {
		t.Fatalf("ListToSlice(l): %v", elems)
	}
	if elems := ListToSlice(IntVal{V: 9}); len(elems) != 0 {
		t.Fatalf("expected ListToSlice(IntVal) empty, got %v", elems)
	}

	// 3. ExtractExceptionValue & ExtractExceptionValueWithTag
	st := token.NewStringTable(256, 32)
	adtEx := ADTVal{Tag: st.InternString("MyEx"), TagName: "MyEx", Payload: IntVal{V: 7}}
	if got := ExtractExceptionValue(st, NewRaisedException(adtEx)); !ValuesEqual(got, adtEx) {
		t.Fatalf("ExtractExceptionValue(ADT): got %v", got)
	}
	if got := ExtractExceptionValue(st, NewRaisedException(StringVal{V: "boom"})); got.(ADTVal).TagName != "Failure" {
		t.Fatalf("ExtractExceptionValue(StringVal): got %v", got)
	}
	if got := ExtractExceptionValue(st, errors.New("io fail")); got.(ADTVal).Payload.(StringVal).V != "io fail" {
		t.Fatalf("ExtractExceptionValue(error): got %v", got)
	}
	if got := ExtractExceptionValue(nil, nil); got.(ADTVal).Payload.(StringVal).V != "" {
		t.Fatalf("ExtractExceptionValue(nil, nil): got %v", got)
	}

	// 4. ExtractSwitchTagChecked
	if tag, ok := ExtractSwitchTagChecked(BoolVal{V: true}, st); !ok || tag != 1 {
		t.Fatalf("ExtractSwitchTagChecked(true): %d, %v", tag, ok)
	}
	if tag, ok := ExtractSwitchTagChecked(BoolVal{V: false}, st); !ok || tag != 0 {
		t.Fatalf("ExtractSwitchTagChecked(false): %d, %v", tag, ok)
	}
	if tag, ok := ExtractSwitchTagChecked(IntVal{V: 42}, st); !ok || tag != 42 {
		t.Fatalf("ExtractSwitchTagChecked(42): %d, %v", tag, ok)
	}
	if _, ok := ExtractSwitchTagChecked(IntVal{V: -1}, st); ok {
		t.Fatalf("expected ok=false for -1")
	}
	if _, ok := ExtractSwitchTagChecked(IntVal{V: int64(math.MaxUint32) + 1}, st); ok {
		t.Fatalf("expected ok=false for > MaxUint32")
	}
	fooID := st.InternString("foo")
	if tag, ok := ExtractSwitchTagChecked(StringVal{V: "foo"}, st); !ok || tag != uint32(fooID) {
		t.Fatalf("ExtractSwitchTagChecked(foo): %d, %v", tag, ok)
	}
	if _, ok := ExtractSwitchTagChecked(StringVal{V: "never_interned"}, st); ok {
		t.Fatalf("expected ok=false for non-interned string")
	}
	if tag, ok := ExtractSwitchTagChecked(FloatVal{V: 1.5}, st); !ok || tag != 0 {
		t.Fatalf("expected (0, true) for FloatVal default switch tag, got (%d, %v)", tag, ok)
	}

	// 5. Apply2 / ApplyN / core builtin error paths
	prog := &ir.Program{Strings: token.NewStringTable(256, 32)}
	vmApp := NewVM(prog)
	sum3 := &BuiltinVal{
		Name:  "sum3",
		Arity: 3,
		Fn: func(_ *VM, args []Value) (Value, error) {
			return IntVal{V: args[0].(IntVal).V + args[1].(IntVal).V + args[2].(IntVal).V}, nil
		},
	}
	part1, err := vmApp.Apply(sum3, IntVal{V: 1})
	if err != nil {
		t.Fatalf("Apply partial failed: %v", err)
	}
	res3, err := vmApp.Apply2(part1, IntVal{V: 2}, IntVal{V: 3})
	if err != nil || res3.(IntVal).V != 6 {
		t.Fatalf("Apply2 completion failed: %v, %v", res3, err)
	}
	part2, err := vmApp.ApplyN(sum3, []Value{IntVal{V: 10}, IntVal{V: 20}})
	if err != nil {
		t.Fatalf("ApplyN partial failed: %v", err)
	}
	resN, err := vmApp.ApplyN(part2, []Value{IntVal{V: 30}})
	if err != nil || resN.(IntVal).V != 60 {
		t.Fatalf("ApplyN complete failed: %v, %v", resN, err)
	}
	if _, err := vmApp.ApplyN(IntVal{V: 1}, []Value{IntVal{V: 2}}); err == nil {
		t.Fatalf("expected ApplyN on non-function to fail")
	}
	// Core builtin error paths: fst/snd/not on wrong types
	for _, bName := range []string{"fst", "snd", "not"} {
		b := vmApp.Globals[prog.Strings.InternString(bName)]
		if _, err := vmApp.Apply(b, IntVal{V: 1}); err == nil {
			t.Fatalf("expected core builtin %s(1) to error", bName)
		}
	}

	// 6. EvalBinaryPrim type error paths + descending PrimRange
	if _, err := EvalBinaryPrim(ir.PrimAdd, 0, FloatVal{V: 1}, IntVal{V: 2}); err == nil {
		t.Fatalf("expected float + int error")
	}
	if _, err := EvalBinaryPrim(ir.PrimAdd, 0, StringVal{V: "a"}, IntVal{V: 2}); err == nil {
		t.Fatalf("expected string + int error")
	}
	if _, err := EvalBinaryPrim(ir.PrimAdd, 0, BoolVal{V: true}, BoolVal{V: false}); err == nil {
		t.Fatalf("expected bool + bool error")
	}
	if _, err := EvalBinaryPrim(ir.PrimSub, 0, FloatVal{V: 1}, IntVal{V: 2}); err == nil {
		t.Fatalf("expected float - int error")
	}
	if _, err := EvalBinaryPrim(ir.PrimMul, 0, FloatVal{V: 1}, IntVal{V: 2}); err == nil {
		t.Fatalf("expected float * int error")
	}
	if _, err := EvalBinaryPrim(ir.PrimDiv, 0, IntVal{V: 1}, FloatVal{V: 2}); err == nil {
		t.Fatalf("expected int / float error")
	}
	if _, err := EvalBinaryPrim(ir.PrimDiv, 0, FloatVal{V: 1}, IntVal{V: 2}); err == nil {
		t.Fatalf("expected float / int error")
	}
	if rng, err := EvalBinaryPrim(ir.PrimRange, 1, IntVal{V: 3}, IntVal{V: 1}); err != nil || rng.String() != "[3; 2; 1]" {
		t.Fatalf("expected descending PrimRange [3; 2; 1], got %v, %v", rng, err)
	}
	if rngEmpty, err := EvalBinaryPrim(ir.PrimRange, 1, IntVal{V: 1}, IntVal{V: 3}); err != nil || rngEmpty.String() != "[]" {
		t.Fatalf("expected empty descending PrimRange [], got %v, %v", rngEmpty, err)
	}
	if u, err := EvalBinaryPrim(255, 0, IntVal{V: 1}, IntVal{V: 2}); err != nil || u != Unit {
		t.Fatalf("expected unknown binary prim to return Unit, got %v, %v", u, err)
	}

	// 7. RecordVal > 4 fields, CopyFieldsFrom, SetField, Env.Clone/SnapshotAll with Extra > 4, ClosureVal.BindCapture
	rec := NewRecordVal(6, false)
	for i := 0; i < 6; i++ {
		name := string(rune('a' + i))
		fid := prog.Strings.InternString(name)
		rec.PutFieldInit(fid, name, IntVal{V: int64(i)})
	}
	// Duplicate field update in PutFieldInit & SetField
	fid0 := prog.Strings.InternString("a")
	rec.PutFieldInit(fid0, "a", IntVal{V: 100})
	if !rec.SetField(fid0, "a", IntVal{V: 101}) {
		t.Fatalf("SetField existing field failed")
	}
	if rec.SetField(token.NoString, "nonexistent", IntVal{V: 1}) {
		t.Fatalf("SetField missing field should return false")
	}
	if v, ok := rec.GetFieldByID(fid0); !ok || v.(IntVal).V != 101 {
		t.Fatalf("GetFieldByID(a): %v, %v", v, ok)
	}
	recCopy := NewRecordVal(6, true)
	recCopy.CopyFieldsFrom(rec)
	if snap := recCopy.SnapshotByName(); len(snap) != 6 || snap["a"].(IntVal).V != 101 {
		t.Fatalf("SnapshotByName mismatch: %v", snap)
	}
	// RefCell field in RecordVal
	recMut := NewRecordVal(1, false)
	recMut.PutFieldInit(fid0, "a", &RefCell{Val: IntVal{V: 5}})
	recMut.SetField(fid0, "a", IntVal{V: 9})
	recMutCopy := NewRecordVal(1, false)
	if recMutCopy.CopyFieldsFrom(recMut) {
		t.Fatalf("expected CopyFieldsFrom with RefCell to report mutable (false)")
	}

	env := &Env{}
	for i := 0; i < 6; i++ {
		env.Bind(prog.Strings.InternString(string(rune('k'+i))), IntVal{V: int64(i)})
	}
	// Shadow an existing key so SnapshotAll deduplicates
	env.Bind(prog.Strings.InternString("k"), IntVal{V: 99})
	cloned := env.Clone()
	if snap := cloned.SnapshotAll(); len(snap) != 6 {
		t.Fatalf("expected 6 unique bindings in SnapshotAll, got %d", len(snap))
	}
	clos := &ClosureVal{}
	sX := prog.Strings.InternString("x")
	clos.BindCapture(sX, IntVal{V: 1})
	clos.BindCapture(sX, IntVal{V: 2})
	if len(clos.Captures) != 1 || clos.Captures[0].Val.(IntVal).V != 2 {
		t.Fatalf("BindCapture update failed: %+v", clos.Captures)
	}

	// 8. DictVal compound key equality/removal & ChanVal unbuffered/closed behavior
	d := NewDictVal(4)
	arrKey1 := &ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}}}
	arrKey2 := &ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}}}
	arrKeyDiff := &ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 3}}}
	d.Set(arrKey1, StringVal{V: "arr"})
	if v, ok := d.Get(arrKey2); !ok || v.(StringVal).V != "arr" {
		t.Fatalf("Dict.Get(array key): %v, %v", v, ok)
	}
	if _, ok := d.Get(arrKeyDiff); ok {
		t.Fatalf("Dict.Get(diff array key) should miss")
	}
	d.Set(rec, StringVal{V: "rec"})
	if v, ok := d.Get(recCopy); !ok || v.(StringVal).V != "rec" {
		t.Fatalf("Dict.Get(record copy): %v, %v", v, ok)
	}
	d.Set(FloatVal{V: math.NaN()}, IntVal{V: 1})
	d.Set(FloatVal{V: math.NaN()}, IntVal{V: 2})
	if v, ok := d.Get(FloatVal{V: math.NaN()}); !ok || v.(IntVal).V != 2 {
		t.Fatalf("Dict.Get(NaN): %v, %v", v, ok)
	}
	if !d.Remove(arrKey2) || d.Remove(arrKeyDiff) {
		t.Fatalf("Dict.Remove array key unexpected result")
	}

	ch := NewChanVal(-1) // negative cap clamps to unbuffered
	doneSend := make(chan error, 1)
	go func() {
		doneSend <- ch.Send(context.Background(), IntVal{V: 55})
	}()
	if v, ok, err := ch.Receive(context.Background()); err != nil || !ok || v.(IntVal).V != 55 {
		t.Fatalf("unbuffered Chan Receive: %v, %v, %v", v, ok, err)
	}
	if err := <-doneSend; err != nil {
		t.Fatalf("unbuffered Chan Send: %v", err)
	}
	ch.Close()
	if err := ch.Send(context.Background(), IntVal{V: 1}); !errors.Is(err, ErrChanClosed) {
		t.Fatalf("expected ErrChanClosed on Send to closed chan, got %v", err)
	}
	ctxCancel, cancel2 := context.WithCancel(context.Background())
	cancel2()
	chBlock := NewChanVal(0)
	if err := chBlock.Send(ctxCancel, IntVal{V: 1}); err == nil {
		t.Fatalf("expected cancelled Send error")
	}
	if _, _, err := chBlock.Receive(ctxCancel); err == nil {
		t.Fatalf("expected cancelled Receive error")
	}

	// 9. compareValuesImpl across diverse Value types (Array, Record, Tuple, List, ADT, Bool, String, NaN, cross-type)
	if c, ok := CompareValuesOrdered(
		&ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}}},
		&ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}, IntVal{V: 3}}},
	); !ok || c >= 0 {
		t.Fatalf("ArrayVal prefix ordering failed: c=%d ok=%v", c, ok)
	}
	if _, ok := CompareValuesOrdered(
		&ArrayVal{Elems: []Value{FloatVal{V: math.NaN()}}},
		&ArrayVal{Elems: []Value{FloatVal{V: 1.0}}},
	); ok {
		t.Fatalf("ArrayVal with NaN should be unordered")
	}
	if c := CompareValues(BoolVal{V: false}, BoolVal{V: true}); c >= 0 {
		t.Fatalf("BoolVal compare failed: %d", c)
	}
	if c := CompareValues(StringVal{V: "a"}, StringVal{V: "b"}); c >= 0 {
		t.Fatalf("StringVal compare failed: %d", c)
	}
	if c := CompareValues(Unit, IntVal{V: 1}); c == 0 {
		t.Fatalf("cross-type CompareValues should be non-zero")
	}
	if got := FormatInterpolatedValue(FloatVal{V: 1.2}, "0.00#"); got != "1.200" {
		t.Fatalf("FormatInterpolatedValue(1.2, 0.00#): got %q", got)
	}
	if got := FormatInterpolatedValue(IntVal{V: 5}, "0.00"); got != "5.00" {
		t.Fatalf("FormatInterpolatedValue(5, 0.00): got %q", got)
	}

	// 10. Bytecode internal helpers & cache invalidation + DisassembleBytecode
	if bv := bcFromValue(nil); bv.kind != bcNil {
		t.Fatalf("bcFromValue(nil) expected bcNil, got %v", bv.kind)
	}
	if v := bcToValue(bcVal{kind: bcNil}); v != nil {
		t.Fatalf("bcToValue(bcNil) expected nil, got %v", v)
	}
	if v := bcDerefValue(bcVal{kind: bcNil}); v != Unit {
		t.Fatalf("bcDerefValue(bcNil) expected Unit, got %v", v)
	}
	cell := &RefCell{Val: IntVal{V: 7}}
	if bv := bcDerefCell(bcVal{kind: bcBoxed, obj: cell}); bv.kind != bcInt || bv.bits != 7 {
		t.Fatalf("bcDerefCell(RefCell): got %+v", bv)
	}
	// Cache invalidation when Prog changes on same VM
	p1, r1, _ := parser.ParseSource([]byte("1 + 2"), nil)
	prog1 := ir.Lower(p1.Arena, nil, r1)
	vmCache := NewVM(prog1)
	if v, err := vmCache.Run(); err != nil || v.(IntVal).V != 3 {
		t.Fatalf("first Run failed: %v, %v", v, err)
	}
	if dis := DisassembleBytecode(vmCache.Bytecode()); !strings.Contains(dis, "OP_") && len(dis) == 0 {
		t.Fatalf("expected non-empty DisassembleBytecode")
	}
	// Mutate program root to force bytecode recompile path in runBytecode
	newConst := prog1.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 99})
	prog1.Root = newConst
	if v, err := vmCache.Run(); err != nil || v.(IntVal).V != 99 {
		t.Fatalf("recompiled Run failed: %v, %v", v, err)
	}

	// Verify bytecode timeout cancellation path
	pSpin, rSpin, _ := parser.ParseSource([]byte("let rec spin n = spin (n + 1)\nspin 0"), nil)
	progSpin := ir.Lower(pSpin.Arena, nil, rSpin)
	vmTo := NewVM(progSpin)
	cancelTo := vmTo.SetTimeout(30 * time.Millisecond)
	defer cancelTo()
	if _, err := vmTo.Run(); !errors.Is(err, ErrExecutionCancelled) {
		t.Fatalf("expected ErrExecutionCancelled in bytecode VM, got %v", err)
	}
}

func TestRuntimeSyntheticIRAndBytecodeEdgeCoverage(t *testing.T) {
	t.Parallel()

	// 1. Bool equality/inequality, anonymous fn params (fn _ _ -> ...), and top-level multi-arg tail call
	src1 := `
let b1 = (true == true)
let b2 = (true == false)
let b3 = (false != true)
let b4 = (false != false)
let ignore2 _ _ = 77
let mkCurried a =
    let k = a + 1
    fn b -> fn c -> k + b + c
let topCall () = (mkCurried 10) 20 30
let r = topCall ()
(b1, b2, b3, b4, ignore2 1 2, r)
`
	for _, opt := range []bool{false, true} {
		vTW, vBC, _, _, errTW, errBC := evalTreeAndBytecodeParity(t, src1, opt, false, nil)
		if errTW != nil || errBC != nil {
			t.Fatalf("src1 opt=%v err TW=%v BC=%v", opt, errTW, errBC)
		}
		if want := "(true, false, true, false, 77, 61)"; vTW.String() != want || vBC.String() != want {
			t.Fatalf("src1 opt=%v mismatch TW=%q BC=%q want=%q", opt, vTW.String(), vBC.String(), want)
		}
	}

	// 2. Top-level multi-arg tail call directly at program root (triggers CommitToGlobals in multi-arg TCO)
	srcRootTail := `
let base = 5
let mk a = fn b -> a + b + base
(mk 10) 20
`
	for _, opt := range []bool{false, true} {
		vTW, vBC, _, _, errTW, errBC := evalTreeAndBytecodeParity(t, srcRootTail, opt, false, nil)
		if errTW != nil || errBC != nil || vTW.String() != "35" || vBC.String() != "35" {
			t.Fatalf("srcRootTail opt=%v TW=(%v,%v) BC=(%v,%v)", opt, vTW, errTW, vBC, errBC)
		}
	}

	// 3. Uncaught exception inside finally (unwinds pending finallies stack in bytecode.go)
	srcUncaughtFin := `
try
    raise "outer_err"
finally
    raise "inner_fin_err"
`
	{
		p, r, err := parser.ParseSource([]byte(srcUncaughtFin), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		prog := ir.Lower(p.Arena, nil, r)
		vmTW := NewVM(prog)
		_, errTW := vmTW.RunTreeWalk()
		vmBC := NewVM(prog)
		_, errBC := vmBC.Run()
		if errTW == nil || errBC == nil || !strings.Contains(errTW.Error(), "inner_fin_err") || !strings.Contains(errBC.Error(), "inner_fin_err") {
			t.Fatalf("uncaught finally error mismatch: TW=%v BC=%v", errTW, errBC)
		}
	}

	// 4. Global RefCell mutation via StoreGlobalVar inside a function (both Tree VM and Bytecode VM)
	{
		prog := &ir.Program{Strings: token.NewStringTable(256, 32)}
		gSym := prog.Strings.InternString("gvar")
		c1 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 123})
		st1 := prog.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreVar, Arg1: uint32(c1), Data: uint64(gSym)})
		c2 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 456})
		st2 := prog.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreVar, Arg1: uint32(c2), Data: uint64(gSym)})
		rd := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(gSym)})
		start, cnt := prog.AddExtra([]ir.InstrID{st1, st2, rd})
		prog.Root = prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqBlock, Arg0: start, Arg1: cnt})

		vmTW := NewVM(prog)
		vTW, errTW := vmTW.RunTreeWalk()
		vmBC := NewVM(prog)
		vBC, errBC := vmBC.Run()
		if errTW != nil || errBC != nil || vTW.(IntVal).V != 456 || vBC.(IntVal).V != 456 {
			t.Fatalf("global RefCell store mismatch: TW=(%v,%v) BC=(%v,%v)", vTW, errTW, vBC, errBC)
		}
	}

	// 5. Synthetic IR covering: anonymous IRLet (with & without IRFlagDispose), empty PrimSeqBlock,
	// PrimSeqGen, PrimForTo over ListVal & ArrayVal, LoadADTPayload optional branch, captured PrimTryFinally(IRFlagDispose),
	// unknown SubOp/Kind fallbacks, and nil/invalid InstrID compilation.
	{
		prog := &ir.Program{Strings: token.NewStringTable(256, 32)}
		c1 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
		c2 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 2})
		cTrue := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 1})
		cFalse := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 0})
		_ = cTrue
		_ = cFalse

		// Empty PrimSeqBlock
		emptySeq := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqBlock, Arg0: 0, Arg1: 0})

		// Anonymous IRLet with body (no dispose)
		anonLet := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Arg0: uint32(c1), Arg1: uint32(c2), Data: uint64(token.NoString)})

		// Anonymous IRLet with IRFlagDispose & body (uses builtin mkDisp)
		mkSym := prog.Strings.InternString("mkDisp")
		mkVar := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(mkSym)})
		mkCall := prog.Emit(ir.IRInstr{Kind: ir.IRApp, Arg0: uint32(mkVar), Arg1: uint32(c1)})
		anonDisp := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Flags: ir.IRFlagDispose, Arg0: uint32(mkCall), Arg1: uint32(c2), Data: uint64(token.NoString)})

		// PrimSeqGen wrapping a constant
		seqGen := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqGen, Arg0: uint32(c2)})

		// PrimForTo over ListVal and ArrayVal (hits vm.go L860-886!)
		sStart, sCnt := prog.AddExtra([]ir.InstrID{c1, c2})
		listExpr := prog.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocList, Arg0: sStart, Arg1: sCnt})
		arrExpr := prog.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocArray, Arg0: sStart, Arg1: sCnt})
		xSym := prog.Strings.InternString("loopX")
		forList := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimForTo, Arg0: uint32(listExpr), Arg1: uint32(c1), Data: uint64(xSym)})
		forArr := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimForTo, Arg0: uint32(arrExpr), Arg1: uint32(c1), Data: uint64(xSym)})

		// LoadADTPayload with Arg1 fallback on nullary ADT & mismatched ADT
		tagA := prog.Strings.InternString("TagA")
		tagB := prog.Strings.InternString("TagB")
		nullaryA := prog.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocADT, Arg0: uint32(ir.NoInstr), Data: uint64(tagA)})
		loadNullOpt := prog.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadADTPayload, Arg0: uint32(nullaryA), Arg1: uint32(c2), Data: uint64(tagA)})
		loadMismatchRaw := prog.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadADTPayload, Arg0: uint32(nullaryA), Arg1: uint32(c2), Data: uint64(tagB)})
		loadMismatchOpt := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimTryWith, Arg0: uint32(loadMismatchRaw), Arg1: uint32(c1)})
		loadNonADTOpt := prog.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadADTPayload, Arg0: uint32(c1), Arg1: uint32(c2), Data: uint64(tagA)})

		// PrimTryFinally(IRFlagDispose) referencing a captured variable inside a closure
		capSym := prog.Strings.InternString("capRes")
		capVar := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(capSym)})
		capTryFin := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, Flags: ir.IRFlagDispose, SubOp: ir.PrimTryFinally, Arg0: uint32(c2), Arg1: uint32(capVar)})
		capFn := prog.Emit(ir.IRInstr{Kind: ir.IRFn, Arg0: uint32(capTryFin), Data: uint64(prog.Strings.InternString("_p"))})
		capCall := prog.Emit(ir.IRInstr{Kind: ir.IRApp, Arg0: uint32(capFn), Arg1: uint32(c1)})
		capLet := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Arg0: uint32(mkCall), Arg1: uint32(capCall), Data: uint64(capSym)})

		// Unknown Prim / Alloc / Kind default fallbacks
		unkPrim := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: 250, Arg0: uint32(c1), Arg1: uint32(c2)})
		unkAlloc := prog.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: 250})
		unkKindRaw := prog.Emit(ir.IRInstr{Kind: 250})
		unkKind := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimTryWith, Arg0: uint32(unkKindRaw), Arg1: uint32(c1)})
		badID := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqGen, Arg0: uint32(ir.NoInstr)})

		allStart, allCnt := prog.AddExtra([]ir.InstrID{
			emptySeq, anonLet, anonDisp, seqGen, forList, forArr,
			loadNullOpt, loadMismatchOpt, loadNonADTOpt, capLet,
			unkPrim, unkAlloc, unkKind, badID, c2,
		})
		prog.Root = prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqBlock, Arg0: allStart, Arg1: allCnt})

		dispCountTW := 0
		vmTW := NewVM(prog)
		vmTW.DefineBuiltin("mkDisp", 1, func(_ *VM, args []Value) (Value, error) {
			return &DisposableVal{Inner: args[0], OnDispose: func() { dispCountTW++ }}, nil
		})
		vTW, errTW := vmTW.RunTreeWalk()
		if errTW != nil || vTW.(IntVal).V != 2 {
			t.Fatalf("synthetic tree failed: v=%v err=%v", vTW, errTW)
		}

		dispCountBC := 0
		vmBC := NewVM(prog)
		vmBC.DefineBuiltin("mkDisp", 1, func(_ *VM, args []Value) (Value, error) {
			return &DisposableVal{Inner: args[0], OnDispose: func() { dispCountBC++ }}, nil
		})
		vBC, errBC := vmBC.Run()
		if errBC != nil || vBC.(IntVal).V != 2 {
			t.Fatalf("synthetic bc failed: v=%v err=%v", vBC, errBC)
		}
		if dispCountTW < 2 || dispCountBC < 2 {
			t.Fatalf("expected >=2 disposals in both VMs, got TW=%d BC=%d", dispCountTW, dispCountBC)
		}
	}

	// 6. Direct value.go & bytecode_compile.go edge helpers
	if bv := bcFromValue(BoolVal{V: false}); bv.kind != bcBool || bv.bits != 0 {
		t.Fatalf("bcFromValue(false) failed: %+v", bv)
	}
	if s := FormatInterpolatedValue(IntVal{V: 7}, "00x"); s == "" {
		t.Fatalf("FormatInterpolatedValue returned empty")
	}
	// Mutable RecordVal with Fields slice (>4 fields, snapshotFields copy path)
	st := token.NewStringTable(128, 16)
	recBig := NewRecordVal(6, false)
	for i := 0; i < 6; i++ {
		n := string(rune('a' + i))
		recBig.PutFieldInit(st.InternString(n), n, IntVal{V: int64(i)})
	}
	// Compare two mutable big records so snapshotFields takes the slice-copy path
	recBig2 := NewRecordVal(6, false)
	recBig2.CopyFieldsFrom(recBig)
	if !ValuesEqual(recBig, recBig2) {
		t.Fatalf("big mutable records should be equal")
	}
	// Trigger runBytecode nil-program guard
	vmNil := NewVM(nil)
	if v, err := vmNil.Run(); err != nil || v != Unit {
		t.Fatalf("NewVM(nil).Run() expected (Unit, nil), got (%v, %v)", v, err)
	}
}
