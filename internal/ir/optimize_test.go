package ir

import (
	"fmt"
	"strings"
	"testing"

	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func TestPeepholeConstantFoldingAndDeadBranchElimination(t *testing.T) {
	t.Parallel()
	src := []byte(`
if (10 + 32) == 42 && not false then
    (20 * 2) + (10 / 5)
else
    999
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)

	rootInstr := prog.Instrs[prog.Root]
	if rootInstr.Kind != IRConst || rootInstr.SubOp != ConstInt || int64(rootInstr.Data) != 42 {
		t.Fatalf("expected entire conditional & arithmetic tree to constant-fold into IRConst(42), got %+v", rootInstr)
	}
}

func TestCopyPropagationInliningAndDCE(t *testing.T) {
	t.Parallel()
	src := []byte(`
let a = 10
let b = a
let unusedTop = 12345
let double x = x * 2
let res =
    let unusedScoped = 999 in
    double (b + 11)
res
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)

	rootInstr := prog.Instrs[prog.Root]
	if rootInstr.Kind != IRConst || rootInstr.SubOp != ConstInt || int64(rootInstr.Data) != 42 {
		t.Fatalf("expected copy propagation, lambda inlining, and DCE to collapse program into IRConst(42), got %+v", rootInstr)
	}
}

func TestAlgebraicIdentitiesAndCSE(t *testing.T) {
	t.Parallel()
	// Even with unknown function parameters x and y, CSE canonicalizes (x + y) and (y + x)
	// into the same value number, algebraic simplification folds (s1 - s2) -> 0,
	// (x * 0) -> 0, (y * 1 - y) -> 0, and (s1 == s2) -> true, collapsing the function body to 42.
	src := []byte(`
fn (x: int) (y: int) ->
    let s1 = x + y in
    let s2 = y + x in
    let zeroDiff = s1 - s2 in
    let zeroMul = (x * 0) + ((y * 1) - y) in
    if (s1 == s2) && (not (not true)) then
        42 + zeroDiff + zeroMul
    else
        0
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)

	// Root is IRFn(x) -> IRFn(y) -> IRConst(42)
	outerFn := prog.Instrs[prog.Root]
	if outerFn.Kind != IRFn {
		t.Fatalf("expected outer IRFn, got %+v", outerFn)
	}
	innerFn := prog.Instrs[outerFn.Arg0]
	if innerFn.Kind != IRFn {
		t.Fatalf("expected inner IRFn, got %+v", innerFn)
	}
	bodyInstr := prog.Instrs[innerFn.Arg0]
	if bodyInstr.Kind != IRConst || bodyInstr.SubOp != ConstInt || int64(bodyInstr.Data) != 42 {
		t.Fatalf("expected CSE and algebraic identities to collapse function body into IRConst(42), got %+v", bodyInstr)
	}
}

func TestContainerProjectionFoldingAndADTMatchElimination(t *testing.T) {
	t.Parallel()
	src := []byte(`
type Endpoint = { Host: string; Port: int }
let ep = { Host = "127.0.0.1"; Port = 8000 }
let pair = (20, 22)
let wrapped = Some 40

let extracted =
    match wrapped with
    | Some v -> v
    | None -> 0

let tupVal =
    match pair with
    | (a, b) -> a + b

ep.Port + extracted + tupVal + (fst pair) + (snd pair) + (id 16)
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)

	// 8000 + 40 + 42 + 20 + 22 + 16 = 8140
	rootInstr := prog.Instrs[prog.Root]
	if rootInstr.Kind != IRConst || rootInstr.SubOp != ConstInt || int64(rootInstr.Data) != 8140 {
		t.Fatalf("expected record, tuple, fst/snd/id, and ADT match projections to fold into IRConst(8140), got %+v", rootInstr)
	}
}

func TestMultiArgInliningAndPipelineFusion(t *testing.T) {
	t.Parallel()
	src := []byte(`
let add a b = a + b
let mul a b = a * b
let mad a b c = a * b + c
let step = add 5 >> mul 2

let piped = 10 |> add 5 |> mul 2
let composed = 10 |> step
let fused3 = 4 |> mad 2 3

piped + composed + fused3
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)

	// piped = (5 + 10) * 2 = 30
	// composed = (5 + 10) * 2 = 30
	// fused3 = 2 * 3 + 4 = 10
	// total = 70
	rootInstr := prog.Instrs[prog.Root]
	if rootInstr.Kind != IRConst || rootInstr.SubOp != ConstInt || int64(rootInstr.Data) != 70 {
		t.Fatalf("expected multi-arg curried calls, pipelines, and compositions to fold into IRConst(70), got %+v", rootInstr)
	}

	// Verify non-constant pipeline stages inside a lambda fuse into direct IRPrim ops
	srcFn := []byte(`
let add a b = a + b
let mul a b = a * b
fn x -> x |> add 5 |> mul 2
`)
	p2, root2, err := parser.ParseSource(srcFn, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk2 := types.NewChecker(p2.Arena, nil)
	if _, err := chk2.Infer(root2); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog2 := Lower(p2.Arena, chk2.Types, root2)
	Optimize(prog2)

	fnInstr := prog2.Instrs[prog2.Root]
	if fnInstr.Kind != IRFn {
		t.Fatalf("expected root IRFn after DCE of inlined helpers, got %+v", fnInstr)
	}
	bodyInstr := prog2.Instrs[fnInstr.Arg0]
	if bodyInstr.Kind != IRPrim || bodyInstr.SubOp != PrimMul {
		t.Fatalf("expected pipeline body to fuse into IRPrim(PrimMul), got %+v", bodyInstr)
	}
}

func TestDeadBindingEliminationBooleanBranchFoldingAndMatchFusion(t *testing.T) {
	t.Parallel()
	// 1. Verify Option/Result/List combinator fusion, boolean short-circuiting,
	// and dead-binding elimination of complex pure expressions (if/else, match, blocks).
	src := []byte(`
let inc x = x + 1
let wrapDouble x = Some (x * 2)

let deadIf =
    if true then
        let unused = 100 + 200 in
        unused * 3
    else
        0

let deadMatch =
    match Some 999 with
    | Some v -> v + 1
    | None -> 0

let optVal =
    Option.defaultValue 0 (Option.bind wrapDouble (Option.map inc (Some 10)))

let fallbackVal =
    Option.defaultValue 99 (Option.orElse (Some 8) None)

let resVal =
    Result.defaultValue 0 (Result.map inc (Ok 11))

let flagsOk =
    Option.isSome (Some 1) && Option.isNone None &&
    Result.isOk (Ok 1) && Result.isError (Error "bad") &&
    List.isEmpty [] && not (List.isEmpty [1; 2])

let listMetric = (List.length [10; 20; 30]) + (List.head [5; 6; 7])

if flagsOk then
    optVal + fallbackVal + resVal + listMetric
else
    0
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)

	// optVal = (10 + 1) * 2 = 22
	// fallbackVal = 8
	// resVal = 11 + 1 = 12
	// listMetric = 3 + 5 = 8
	// total = 22 + 8 + 12 + 8 = 50
	rootInstr := prog.Instrs[prog.Root]
	if rootInstr.Kind != IRConst || rootInstr.SubOp != ConstInt || int64(rootInstr.Data) != 50 {
		t.Fatalf("expected Option/Result/List fusion and DCE to fold program into IRConst(50), got %+v", rootInstr)
	}

	// 2. Verify immediate match fusion on symbolic expressions (`match Some (x + 5) with ...`),
	// boolean complement/branch identities (`(x == x) || (x != x)`, `if cond then x else x`),
	// and associative constant folding (`(x + 10) - 10 -> x`) inside a lambda.
	srcSymbolic := []byte(`
fn (x: int) ->
    let deadLocal =
        match Ok (x + 99) with
        | Ok k -> k * 2
        | Error _ -> 0
    in
    let matched =
        match Some (x + 5) with
        | Some v -> v - 5
        | None -> 0
    in
    let sameBranch = if x > 0 then matched else matched in
    if (x == x) && ((x > 10) || not (x > 10)) && (not (x != x) == true) then
        let idLet = sameBranch in idLet
    else
        0
`)
	p2, root2, err := parser.ParseSource(srcSymbolic, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk2 := types.NewChecker(p2.Arena, nil)
	if _, err := chk2.Infer(root2); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog2 := Lower(p2.Arena, chk2.Types, root2)
	Optimize(prog2)

	// matched = (x + 5) - 5 -> x
	// sameBranch = if x > 0 then x else x -> x
	// condition = true && true && true -> true
	// body of `fn (x: int) -> ...` collapses to IRVar(x)!
	fnInstr := prog2.Instrs[prog2.Root]
	if fnInstr.Kind != IRFn {
		t.Fatalf("expected IRFn at root, got %+v", fnInstr)
	}
	body := prog2.Instrs[fnInstr.Arg0]
	if body.Kind != IRVar || body.Data != fnInstr.Data {
		t.Fatalf("expected lambda body to fuse and simplify to IRVar(x), got %+v", body)
	}
}

func TestCombinatorChainFusionAndRecordUpdateProjection(t *testing.T) {
	t.Parallel()
	// 1. Verify record copy-and-update (`{ r with ... }`) field projection forwarding
	// (both overridden and inherited fields across chains) and length/isEmpty/rev
	// combinator elimination over immutable List.map and List.rev.
	srcConst := []byte(`
let r0 = { x = 10; y = 20; z = 30 }
let r1 = { r0 with y = 200 }
let r2 = { r1 with z = 300 }
let recSum = r2.x + r2.y + r2.z

let xs = [1; 2; 3; 4]
let mappedList = List.map (fn x -> x + 1) (List.rev xs)
let listLen = List.length mappedList
let listNotEmpty = not (List.isEmpty (List.map (fn x -> x * 2) xs))
let revTwiceHead = List.head (List.rev (List.rev [7; 8; 9]))

if listNotEmpty then
    recSum + listLen + revTwiceHead
else
    0
`)
	p, root, err := parser.ParseSource(srcConst, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)

	// recSum = 10 + 200 + 300 = 510
	// listLen = 4, revTwiceHead = 7
	// total = 510 + 4 + 7 = 521
	rootInstr := prog.Instrs[prog.Root]
	if rootInstr.Kind != IRConst || rootInstr.SubOp != ConstInt || int64(rootInstr.Data) != 521 {
		t.Fatalf("expected record update projection & combinator length/rev folding to produce IRConst(521), got %+v", rootInstr)
	}

	// 2. Verify multi-stage List.map pipeline (`xs |> List.map f |> List.map g |> List.map h`)
	// fuses into a single `List.map` call with a beta-reduced composed callback body.
	srcPipe := []byte(`
fn xs ->
    let step1 = xs |> List.map (fn x -> x + 1) in
    let step2 = step1 |> List.map (fn y -> y * 2) in
    step2 |> List.map (fn z -> z - 3)
`)
	p2, root2, err := parser.ParseSource(srcPipe, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk2 := types.NewChecker(p2.Arena, nil)
	if _, err := chk2.Infer(root2); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog2 := Lower(p2.Arena, chk2.Types, root2)
	Optimize(prog2)

	outerFn := prog2.Instrs[prog2.Root]
	if outerFn.Kind != IRFn {
		t.Fatalf("expected outer IRFn at root, got %+v", outerFn)
	}
	qualName, _, revArgs, ok := unwindStdlibApp(prog2, prog2.Instrs[outerFn.Arg0], nil, nil)
	if !ok || qualName != "List.map" || len(revArgs) != 2 {
		t.Fatalf("expected outer body to fuse into a single List.map application, got qual=%q args=%d (%+v)",
			qualName, len(revArgs), prog2.Instrs[outerFn.Arg0])
	}
	// Source operand of the fused List.map must be IRVar(xs) directly.
	srcArg := prog2.Instrs[revArgs[0]]
	if srcArg.Kind != IRVar || srcArg.Data != outerFn.Data {
		t.Fatalf("expected fused List.map source argument to be IRVar(xs), got %+v", srcArg)
	}
	// Fused callback must be an IRFn whose body is a pure IRPrim (`((x + 1) * 2) - 3`), with no inner IRApp!
	cbFn := prog2.Instrs[revArgs[1]]
	if cbFn.Kind != IRFn {
		t.Fatalf("expected fused callback to be IRFn, got %+v", cbFn)
	}
	cbBody := prog2.Instrs[cbFn.Arg0]
	if cbBody.Kind != IRPrim || cbBody.SubOp != PrimSub {
		t.Fatalf("expected fused callback body to beta-reduce to IRPrim(PrimSub), got %+v", cbBody)
	}
}

func TestOptimizeAlgebraicIdentitiesFoldingAndPuritySafety(t *testing.T) {
	t.Parallel()
	optFromSrc := func(t *testing.T, src string) *Program {
		t.Helper()
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer failed: %v", err)
		}
		prog := Lower(p.Arena, chk.Types, root)
		Optimize(prog)
		return prog
	}

	t.Run("algebraic_identities_and_constant_folding", func(t *testing.T) {
		srcAlg := `
let algInt x =
    (x + 0) + (0 + x) + (x - 0) + (x - x) + (x * 1) + (1 * x) + (x * 0) + (0 * x) + (x / 1)
let algBool b =
    (b && true) || (true && b) || (b && false) || (false && b) || (b || false) || (false || b) || (b || true) || (true || b) || (not (not b))
let algEq x = (x = x) && (not (x <> x))
let algFloat f = (f + 0.0) + (0.0 + f) + (f - 0.0) + (f * 1.0) + (1.0 * f) + (f * 0.0) + (f / 1.0)
let algStr s = ("" + s) + (s + "")
(algInt 3, algBool true, algEq 5, algFloat 1.5, algStr "ok")
`
		_ = optFromSrc(t, srcAlg)

		srcFold := `
let cInt = ((10 + 20) * 3 - 6) / 4 % 10 + (-5) in
let cFloat = (1.5 + 2.5) * 2.0 - 1.0 / 2.0 in
let cCmp = (1 < 2) && (2 <= 2) && (3 > 1) && (3 >= 3) && (1.5 < 2.5) && ("a" = "a") && ("a" <> "b") && (not false) in
let cSwInt = match 2 with | 1 -> 10 | 2 -> 20 | _ -> 30 in
let cSwBool = match true with | true -> 1 | false -> 0 in
if cCmp && cFloat > 0.0 then cInt + cSwInt + cSwBool else 0
`
		prog := optFromSrc(t, srcFold)
		// cInt = ((30*3 - 6)/4)%10 + (-5) = (84/4)%10 - 5 = 21%10 - 5 = 1 - 5 = -4
		// cSwInt = 20, cSwBool = 1 => total = 17
		root := prog.Instrs[prog.Root]
		if root.Kind != IRConst || root.SubOp != ConstInt || int64(root.Data) != 17 {
			t.Fatalf("expected folded final expression IRConst(17), got %+v", root)
		}

		// ADT constant switch folding
		progADTSw := optFromSrc(t, `match Some 7 with | Some v -> v | None -> 0`)
		adtRoot := progADTSw.Instrs[progADTSw.Root]
		if adtRoot.Kind != IRConst || adtRoot.SubOp != ConstInt || int64(adtRoot.Data) != 7 {
			t.Fatalf("expected folded ADT switch IRConst(7), got %+v", adtRoot)
		}
	})

	t.Run("div_and_mod_by_zero_not_folded_into_crash", func(t *testing.T) {
		prog := optFromSrc(t, `fn b -> if b then 1 / 0 else 1 % 0`)
		hasDiv, hasMod := false, false
		for _, ins := range prog.Instrs {
			if ins.Kind == IRPrim && ins.SubOp == PrimDiv {
				hasDiv = true
			}
			if ins.Kind == IRPrim && ins.SubOp == PrimMod {
				hasMod = true
			}
		}
		if !hasDiv || !hasMod {
			t.Fatalf("expected div/mod by zero primitives to remain unfolded; hasDiv=%v hasMod=%v", hasDiv, hasMod)
		}
	})

	t.Run("impure_callbacks_and_mutables_not_misoptimized", func(t *testing.T) {
		// 1. Impure List.map callback mutating a RefCell must NOT fuse with a second map or be DCE'd
		srcImpure := `
fn xs ->
    let mutable hits = 0
    let ys = xs |> List.map (fn x ->
        hits <- hits + 1
        x + 1)
    let zs = ys |> List.map (fn y -> y * 2)
    (hits, zs)
`
		prog := optFromSrc(t, srcImpure)
		mapCalls := 0
		for _, ins := range prog.Instrs {
			if ins.Kind == IRApp {
				if q, _, _, ok := unwindStdlibApp(prog, ins, nil, nil); ok && q == "List.map" {
					mapCalls++
				}
			}
		}
		if mapCalls < 2 {
			t.Fatalf("impure List.map pipeline must not be fused; found %d List.map calls", mapCalls)
		}

		// 2. Mutable variable and mutated record field must retain IRStore and not fold to initial constant
		srcMut := `
type Counter = { mutable N: int }
let mutable x = 1
x <- 99
let c = { N = 1 }
c.N <- 55
x + c.N
`
		progMut := optFromSrc(t, srcMut)
		root := progMut.Instrs[progMut.Root]
		if root.Kind == IRConst && int64(root.Data) == 2 {
			t.Fatalf("optimizer wrongly folded mutated variables to initial sum 2")
		}
		hasStore := false
		for _, ins := range progMut.Instrs {
			if ins.Kind == IRStore {
				hasStore = true
				break
			}
		}
		if !hasStore {
			t.Fatalf("expected IRStore to be preserved for mutable bindings/fields")
		}
	})

	t.Run("evalInlineConstExpr_deep_const_fallback", func(t *testing.T) {
		// Depth-4 arithmetic & unary expressions called with constant arguments trigger evalInlineConstExpr.
		srcDeep := `
let deepArith x = ((((x + 1) * 2) - 3) + 4) in
let deepUnary b = not (not (not (not b))) in
if deepUnary true then deepArith 10 else 0
`
		prog := optFromSrc(t, srcDeep)
		// ((((10 + 1) * 2) - 3) + 4) = ((11*2)-3)+4 = 23
		root := prog.Instrs[prog.Root]
		if root.Kind != IRConst || root.SubOp != ConstInt || int64(root.Data) != 23 {
			t.Fatalf("expected deep inline const fold to IRConst(23), got %+v", root)
		}

		// Direct boundary checks: depth > 4, invalid InstrID, non-const arg, PrimSeqBlock bailout
		st := token.NewStringTable(16, 16)
		p := NewProgram(16, st)
		xSym := st.InternString("x")
		varX := p.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
		c1 := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
		seqIns := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock})
		if _, ok := evalInlineConstExpr(p, c1, nil, 5); ok {
			t.Fatalf("expected depth > 4 to bail out")
		}
		if _, ok := evalInlineConstExpr(p, NoInstr, nil, 0); ok {
			t.Fatalf("expected NoInstr to bail out")
		}
		if _, ok := evalInlineConstExpr(p, varX, map[token.StringID]InstrID{xSym: varX}, 0); ok {
			t.Fatalf("expected non-const arg to bail out")
		}
		if _, ok := evalInlineConstExpr(p, seqIns, nil, 0); ok {
			t.Fatalf("expected PrimSeqBlock to bail out")
		}
		// Direct binary + unary const evaluation through evalInlineConstExpr: -(x + 1) with x = 5 => -6
		c5 := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 5})
		addIns := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(varX), Arg1: uint32(c1)})
		negIns := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimNeg, Arg0: uint32(addIns), Arg1: uint32(NoInstr)})
		got, ok := evalInlineConstExpr(p, negIns, map[token.StringID]InstrID{xSym: c5}, 0)
		if !ok || got.Kind != IRConst || got.SubOp != ConstInt || int64(got.Data) != -6 {
			t.Fatalf("expected evalInlineConstExpr(-(5+1)) == -6, got ok=%v ins=%+v", ok, got)
		}
		// Missing rhs / invalid rhs bailouts
		badBin := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(c1), Arg1: uint32(NoInstr)})
		if _, ok := evalInlineConstExpr(p, badBin, nil, 0); ok {
			t.Fatalf("expected missing rhs to bail out")
		}
		badRhs := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(c1), Arg1: uint32(seqIns)})
		if _, ok := evalInlineConstExpr(p, badRhs, nil, 0); ok {
			t.Fatalf("expected non-const rhs to bail out")
		}
		badLhs := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(seqIns), Arg1: uint32(c1)})
		if _, ok := evalInlineConstExpr(p, badLhs, nil, 0); ok {
			t.Fatalf("expected non-const lhs to bail out")
		}
	})
}

func TestIROptimizationsInvariants(t *testing.T) {
	t.Parallel()
	lowerFromSrc := func(t *testing.T, src string) *Program {
		t.Helper()
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer failed: %v", err)
		}
		return Lower(p.Arena, chk.Types, root)
	}
	optFromSrc := func(t *testing.T, src string) *Program {
		t.Helper()
		prog := lowerFromSrc(t, src)
		Optimize(prog)
		return prog
	}

	t.Run("OPT-IR-01_alpha_renaming_unlocks_SROA_and_folding", func(t *testing.T) {
		src := `
type Pt = { X: int; Y: int }
let f (x: int) = x + 1
let g (x: int) = x * 2
let h (x: int) =
    let r = { X = x; Y = 10 }
    r.X + r.Y
let k =
    let r = { X = 3; Y = 4 }
    let r2 = { r with X = 30 }
    r2.X + r2.Y
let res = f 5 + g 6 + h 7 + k
res
`
		prog := optFromSrc(t, src)
		root := prog.Instrs[prog.Root]
		// f 5 = 6, g 6 = 12, h 7 = 17, k = 34 -> 6 + 12 + 17 + 34 = 69
		if root.Kind != IRConst || root.SubOp != ConstInt || int64(root.Data) != 69 {
			t.Fatalf("expected alpha-renamed SROA + folding to produce IRConst(69), got %+v", root)
		}
	})

	t.Run("OPT-IR-01_unknown_base_record_update_forwarding", func(t *testing.T) {
		src := `
type Pt = { X: int; Y: int }
fn (p: Pt) ->
    let q = { p with X = 99 }
    q.Y
`
		prog := optFromSrc(t, src)
		_, live := computeLiveSymbolUsesAndReachable(prog)
		hasLiveUpdate := false
		for i, ins := range prog.Instrs {
			if live[i] && ins.Kind == IRAlloc && ins.SubOp == AllocRecord && ins.Arg1 != uint32(NoInstr) {
				hasLiveUpdate = true
			}
		}
		if hasLiveUpdate {
			t.Fatalf("expected dead record update AllocRecord to be eliminated after forwarding q.Y -> p.Y")
		}
	})

	t.Run("OPT-IR-02_guarded_match_linear_IR_size", func(t *testing.T) {
		src := `
fn (x: int) ->
    match x with
    | n when n == 1 -> 1
    | n when n == 2 -> 2
    | n when n == 3 -> 3
    | n when n == 4 -> 4
    | n when n == 5 -> 5
    | n when n == 6 -> 6
    | n when n == 7 -> 7
    | n when n == 8 -> 8
    | n when n == 9 -> 9
    | n when n == 10 -> 10
    | n when n == 11 -> 11
    | n when n == 12 -> 12
    | n when n == 13 -> 13
    | n when n == 14 -> 14
    | n when n == 15 -> 15
    | n when n == 16 -> 16
    | _ -> 0
`
		prog := lowerFromSrc(t, src)
		if len(prog.Instrs) > 400 {
			t.Fatalf("expected linear IR size for 16 guarded arms, got %d instructions (possible O(2^k) blowup)", len(prog.Instrs))
		}
	})

	t.Run("OPT-IR-03_closure_omits_globals_and_self_rec", func(t *testing.T) {
		src := `
let rec fact (n: int) =
    if n <= 1 then 1 else n * fact (n - 1)
let useOpt (x: int) =
    Option.defaultValue 0 (Some x)
(fact 5, useOpt 7)
`
		prog := lowerFromSrc(t, src)
		for i, ins := range prog.Instrs {
			if ins.Kind != IRFn {
				continue
			}
			if ins.Flags&IRFlagClosed == 0 {
				t.Fatalf("expected IRFn[%d] to have IRFlagClosed set", i)
			}
			if ins.Aux != 0 {
				nCaps := int(prog.Extra[ins.Aux])
				for k := 0; k < nCaps; k++ {
					sym := prog.Strings.String(token.StringID(prog.Extra[ins.Aux+1+uint32(k)]))
					if sym == "Option" || sym == "fact" {
						t.Fatalf("IRFn[%d] unexpectedly captured global/self symbol %q", i, sym)
					}
				}
			}
		}
	})

	t.Run("OPT-IR-04_general_inlining_and_const_fold", func(t *testing.T) {
		src := `
let max2 a b = if a > b then a else b
let inc x = x + 1
let dbl x = x * 2
let composed = inc >> dbl
max2 (composed 5) (composed 3)
`
		prog := optFromSrc(t, src)
		root := prog.Instrs[prog.Root]
		// inc 5 = 6, dbl 6 = 12; inc 3 = 4, dbl 4 = 8; max2 12 8 = 12
		if root.Kind != IRConst || root.SubOp != ConstInt || int64(root.Data) != 12 {
			t.Fatalf("expected general inlining + const folding to yield IRConst(12), got %+v", root)
		}
	})

	t.Run("OPT-IR-05_combinator_fusion_filter_filter_and_fold_map", func(t *testing.T) {
		srcFilter := `
fn (xs: int list) ->
    xs |> List.filter (fn x -> x > 0) |> List.filter (fn x -> (x * 2) < 100)
`
		progF := optFromSrc(t, srcFilter)
		_, liveF := computeLiveSymbolUsesAndReachable(progF)
		filterCalls := 0
		for i, ins := range progF.Instrs {
			if liveF[i] && ins.Kind == IRApp {
				if q, _, revArgs, ok := unwindStdlibApp(progF, ins, nil, nil); ok && q == "List.filter" && len(revArgs) == 2 {
					filterCalls++
				}
			}
		}
		if filterCalls != 1 {
			t.Fatalf("expected filter-filter to fuse into 1 List.filter call, found %d", filterCalls)
		}

		srcFoldMap := `
fn (xs: int list) ->
    xs |> List.map (fn x -> x * 2) |> List.fold (fn acc x -> acc + x) 0
`
		progFM := optFromSrc(t, srcFoldMap)
		_, liveFM := computeLiveSymbolUsesAndReachable(progFM)
		mapCalls := 0
		foldCalls := 0
		for i, ins := range progFM.Instrs {
			if liveFM[i] && ins.Kind == IRApp {
				if q, _, revArgs, ok := unwindStdlibApp(progFM, ins, nil, nil); ok {
					if q == "List.map" && len(revArgs) == 2 {
						mapCalls++
					} else if q == "List.fold" && len(revArgs) == 3 {
						foldCalls++
					}
				}
			}
		}
		if mapCalls != 0 || foldCalls != 1 {
			t.Fatalf("expected fold-map fusion (0 map, 1 fold), got map=%d fold=%d", mapCalls, foldCalls)
		}
	})
}

func TestOptimizeFoldingInliningCloneAndSwitchBranches(t *testing.T) {
	t.Parallel()
	src := `
type Pt = { X: int; Y: int }
type MutPt = { mutable M: int; K: int }
type Box = | Wrap of int | Empty

// Inlined helpers covering IRFn, IRSwitch, PrimSeqBlock, PrimSprintf, AllocRecord (plain + update), AllocADT, AllocTuple, AllocList, IRLoad
let mkAll a b =
    let r = { X = a; Y = b }
    let r2 = { r with X = a + 1 }
    let s = $"v={r2.X}"
    let t = (r2.X, r2.Y)
    let ls = [a; b]
    let bx = Wrap a
    let sw = if a > 0 then bx else Empty
    let fnInner = fn z -> z + a
    (s, t, ls, sw, fnInner 2)

let callInlined p q = mkAll p q

// Constant folding across int, float, bool, string ops, unary neg/not, double negation, and negated equality inversion
let constFolds x y =
    let iOps = (10 / 2) + (10 % 3) + (-(-x))
    let iCmp = (1 == 1) && (1 != 2) && (1 < 2) && (1 <= 1) && (2 > 1) && (2 >= 2)
    let fOps = (-1.5) + (6.0 / 2.0)
    let fCmp = (1.0 == 1.0) && (1.0 != 2.0) && (1.0 < 2.0) && (1.0 <= 1.0) && (2.0 > 1.0) && (2.0 >= 2.0)
    let bCmp = (true == true) && (true != false) && (not false) && (true && true) && (false || true)
    let sCmp = ("a" == "a") && ("a" != "b") && ("a" + "b" == "ab")
    let negEq = (not (x == y)) || (not (x != y))
    let divZeroSafe = if false then 1 / 0 else iOps
    (divZeroSafe, fOps, iCmp && fCmp && bCmp && sCmp && negEq)

// Switch branch simplifications and list cons / list alloc / mutated record field load folding
let switchAndLoadFold (c: bool) (n: int) (xs: int list) =
    let same = if c then n else n
    let idBool = if (n > 0) then true else false
    let invBool = if (n > 0) then false else true
    let notBranch = if not c then 1 else 2
    let consList = 42 :: xs
    let consMatch =
        match consList with
        | [] -> 0
        | h :: t -> h + (match t with | [] -> 0 | _ -> 1)
    let litMatch =
        match [10; 20] with
        | [] -> 0
        | h :: t -> h + (match t with | [] -> 0 | h2 :: _ -> h2)
    let mp = { M = 1; K = 2 }
    mp.M <- 9
    let adtFold = match Wrap 7 with | Wrap v -> v | Empty -> 0
    let adtFallback = match Empty with | Wrap v -> v | _ -> 99
    (same, idBool, invBool, notBranch, consMatch, litMatch, mp.M + mp.K, adtFold + adtFallback)

(callInlined 3 4, constFolds 5 6, switchAndLoadFold true 8 [9])
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)

	uses := computeLiveSymbolUses(prog)
	if len(uses) == 0 {
		t.Fatalf("expected non-empty live symbol uses from computeLiveSymbolUses")
	}

	// Verify 1-element PrimSeqBlock folding and PrimNeg on non-const fails cleanly in tryFoldPrim
	c1 := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 77})
	s, cnt := prog.AddExtra([]InstrID{c1})
	singleSeq := IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s, Arg1: cnt}
	if folded, ok := tryFoldPrim(prog, singleSeq, nil, nil); !ok || folded.Kind != IRConst || folded.Data != 77 {
		t.Fatalf("expected 1-elem PrimSeqBlock to fold to ConstInt(77), got ok=%v %+v", ok, folded)
	}
}

func TestEliminateDeadBindingsLinearAndInvariants(t *testing.T) {
	t.Parallel()

	compileAndOpt := func(t *testing.T, src string) *Program {
		t.Helper()
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer failed: %v", err)
		}
		prog := Lower(p.Arena, chk.Types, root)
		Optimize(prog)
		if err := Verify(prog); err != nil {
			t.Fatalf("IR verify failed: %v", err)
		}
		return prog
	}

	t.Run("chained_scoped_lets_and_unused_intervening_let", func(t *testing.T) {
		t.Parallel()
		// Tests both chained substitution and an unused let sitting directly between
		// a single-use binding and its sole IRVar use (where collapsing the unused let
		// must not leave a stale IRVar copy).
		src := `
fn (x: int) ->
    let a = x + 1 in
    let unused = 999 in
    let b = a * 2 in
    let unused2 = 888 in
    let c = b + 3 in
    c
`
		prog := compileAndOpt(t, src)
		fnIns := prog.Instrs[prog.Root]
		if fnIns.Kind != IRFn {
			t.Fatalf("expected root IRFn, got %+v", fnIns)
		}
		body := prog.Instrs[fnIns.Arg0]
		if body.Kind != IRPrim || body.SubOp != PrimAdd {
			t.Fatalf("expected chained single-use lets to fuse into PrimAdd, got %+v", body)
		}
		// Ensure no IRLet remains reachable inside the function body and no unbound temp IRVars remain.
		uses, live := computeLiveSymbolUsesAndReachable(prog)
		paramSym := token.StringID(fnIns.Data)
		for sym := range uses {
			if sym != paramSym {
				t.Fatalf("unexpected remaining live symbol %q (only param %q expected)", prog.Strings.String(sym), prog.Strings.String(paramSym))
			}
		}
		for i, ins := range prog.Instrs {
			if live[i] && ins.Kind == IRLet {
				t.Fatalf("expected all single-use/unused IRLets eliminated, found live IRLet at %d", i)
			}
		}
	})

	t.Run("wide_seqblock_single_use_fusing", func(t *testing.T) {
		t.Parallel()
		var sb strings.Builder
		sb.WriteString("fn (x: int) ->\n")
		const n = 40
		for i := 0; i < n; i++ {
			fmt.Fprintf(&sb, "    let t%d = x + %d\n", i, i+1)
		}
		sb.WriteString("    t0")
		for i := 1; i < n; i++ {
			fmt.Fprintf(&sb, " + t%d", i)
		}
		sb.WriteByte('\n')

		prog := compileAndOpt(t, sb.String())
		fnIns := prog.Instrs[prog.Root]
		if fnIns.Kind != IRFn {
			t.Fatalf("expected root IRFn, got %+v", fnIns)
		}
		_, live := computeLiveSymbolUsesAndReachable(prog)
		for i, ins := range prog.Instrs {
			if live[i] && ins.Kind == IRLet {
				t.Fatalf("expected all wide single-use PrimSeqBlock lets fused, found live IRLet %q at %d",
					prog.Strings.String(token.StringID(ins.Data)), i)
			}
		}
	})

	t.Run("does_not_inline_across_fn_boundary", func(t *testing.T) {
		t.Parallel()
		src := `
fn (x: int) ->
    let hoisted = x + 1 in
    fn (y: int) -> hoisted + y
`
		prog := compileAndOpt(t, src)
		outerFn := prog.Instrs[prog.Root]
		if outerFn.Kind != IRFn {
			t.Fatalf("expected outer IRFn, got %+v", outerFn)
		}
		// `hoisted` must NOT be inlined into the inner lambda; IRLet must survive.
		body := prog.Instrs[outerFn.Arg0]
		if body.Kind != IRLet {
			t.Fatalf("expected hoisted IRLet to remain outside inner IRFn, got %+v", body)
		}
	})

	t.Run("does_not_inline_across_loop_boundary", func(t *testing.T) {
		t.Parallel()
		src := `
fn (x: int) ->
    let hoisted = x + 1
    let mutable acc = 0
    for i = 1 to 10 do
        acc <- acc + hoisted
    acc
`
		prog := compileAndOpt(t, src)
		_, live := computeLiveSymbolUsesAndReachable(prog)
		hoistedFound := false
		for i, ins := range prog.Instrs {
			if live[i] && ins.Kind == IRLet && strings.HasPrefix(prog.Strings.String(token.StringID(ins.Data)), "hoisted") {
				hoistedFound = true
				break
			}
		}
		if !hoistedFound {
			t.Fatalf("expected hoisted IRLet to stay outside for-loop body")
		}
	})

	t.Run("nested_single_elem_seqblock_with_lower_id", func(t *testing.T) {
		t.Parallel()
		// Hand-craft IR where inner 1-element PrimSeqBlock wrapping IRVar(a) has a
		// lower InstrID than the outer PrimSeqBlock defining IRLet(a, x + 1).
		// Phase 3a must substitute IRVar(a) BEFORE Phase 3b collapses innerBlock.
		st := token.NewStringTable(64, 512)
		symX := st.InternString("x")
		symA := st.InternString("a")
		prog := &Program{Strings: st}

		idVarX := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(symX)})
		idOne := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
		idAdd := prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(idVarX), Arg1: uint32(idOne)})
		idVarA := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(symA)})
		sInner, cInner := prog.AddExtra([]InstrID{idVarA})
		idInnerSeq := prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: sInner, Arg1: cInner})
		idLetA := prog.Emit(IRInstr{Kind: IRLet, Data: uint64(symA), Arg0: uint32(idAdd), Arg1: uint32(NoInstr)})
		sOuter, cOuter := prog.AddExtra([]InstrID{idLetA, idInnerSeq})
		idOuterSeq := prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: sOuter, Arg1: cOuter})
		prog.Root = prog.Emit(IRInstr{Kind: IRFn, Data: uint64(symX), Arg0: uint32(idOuterSeq)})

		mutableSyms, nonFlatSyms := collectSymbolSafety(prog)
		changed := eliminateDeadBindings(prog, map[token.StringID]IRInstr{}, map[token.StringID]bool{symX: true, symA: true}, nonFlatSyms, mutableSyms)
		if !changed {
			t.Fatalf("expected eliminateDeadBindings to fuse let a")
		}
		if err := Verify(prog); err != nil {
			t.Fatalf("IR verify failed: %v", err)
		}
		uses := computeLiveSymbolUses(prog)
		if uses[symA] != 0 {
			t.Fatalf("expected no stale IRVar(a) after collapse, got uses[a]=%d", uses[symA])
		}
		fnBody := prog.Instrs[prog.Instrs[prog.Root].Arg0]
		if fnBody.Kind != IRPrim || fnBody.SubOp != PrimAdd {
			t.Fatalf("expected collapsed body to be PrimAdd(x, 1), got %+v", fnBody)
		}
	})
}

func buildSeqBlockBenchProgram(n int) (*Program, map[token.StringID]IRInstr, map[token.StringID]bool, map[token.StringID]bool, map[token.StringID]bool) {
	st := token.NewStringTable(64, 512)
	symX := st.InternString("x")
	prog := &Program{Strings: st}

	idVarX := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(symX)})
	stmts := make([]InstrID, 0, n+1)
	var sumID InstrID
	for i := 0; i < n; i++ {
		sym := st.InternString(fmt.Sprintf("v%d", i))
		idC := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(i + 1)})
		idAdd := prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(idVarX), Arg1: uint32(idC)})
		idLet := prog.Emit(IRInstr{Kind: IRLet, Data: uint64(sym), Arg0: uint32(idAdd), Arg1: uint32(NoInstr)})
		stmts = append(stmts, idLet)

		idUse := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(sym)})
		if i == 0 {
			sumID = idUse
		} else {
			sumID = prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(sumID), Arg1: uint32(idUse)})
		}
	}
	stmts = append(stmts, sumID)
	s, c := prog.AddExtra(stmts)
	seqID := prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s, Arg1: c})
	prog.Root = prog.Emit(IRInstr{Kind: IRFn, Data: uint64(symX), Arg0: uint32(seqID)})

	mutableSyms, nonFlatSyms := collectSymbolSafety(prog)
	userSyms := map[token.StringID]bool{symX: true}
	return prog, map[token.StringID]IRInstr{}, userSyms, nonFlatSyms, mutableSyms
}

func buildScopedLetChainBenchProgram(n int) (*Program, map[token.StringID]IRInstr, map[token.StringID]bool, map[token.StringID]bool, map[token.StringID]bool) {
	st := token.NewStringTable(64, 512)
	symX := st.InternString("x")
	prog := &Program{Strings: st}

	idVarX := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(symX)})
	syms := make([]token.StringID, n)
	rhsIDs := make([]InstrID, n)
	var sumID InstrID
	for i := 0; i < n; i++ {
		sym := st.InternString(fmt.Sprintf("s%d", i))
		syms[i] = sym
		idC := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(i + 1)})
		rhsIDs[i] = prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(idVarX), Arg1: uint32(idC)})
		idUse := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(sym)})
		if i == 0 {
			sumID = idUse
		} else {
			sumID = prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(sumID), Arg1: uint32(idUse)})
		}
	}
	body := sumID
	for i := n - 1; i >= 0; i-- {
		body = prog.Emit(IRInstr{Kind: IRLet, Data: uint64(syms[i]), Arg0: uint32(rhsIDs[i]), Arg1: uint32(body)})
	}
	prog.Root = prog.Emit(IRInstr{Kind: IRFn, Data: uint64(symX), Arg0: uint32(body)})

	mutableSyms, nonFlatSyms := collectSymbolSafety(prog)
	userSyms := map[token.StringID]bool{symX: true}
	return prog, map[token.StringID]IRInstr{}, userSyms, nonFlatSyms, mutableSyms
}

func BenchmarkEliminateDeadBindingsSeqBlock(b *testing.B) {
	for _, n := range []int{64, 256, 1024} {
		b.Run(fmt.Sprintf("N=%d", n), func(b *testing.B) {
			tmpl, fnEnv, userSyms, nonFlatSyms, mutableSyms := buildSeqBlockBenchProgram(n)
			work := &Program{
				Instrs:  make([]IRInstr, len(tmpl.Instrs)),
				Extra:   make([]uint32, len(tmpl.Extra)),
				Strings: tmpl.Strings,
				Root:    tmpl.Root,
			}
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				work.Instrs = append(work.Instrs[:0], tmpl.Instrs...)
				work.Extra = append(work.Extra[:0], tmpl.Extra...)
				eliminateDeadBindings(work, fnEnv, userSyms, nonFlatSyms, mutableSyms)
			}
		})
	}
}

func BenchmarkEliminateDeadBindingsLetChain(b *testing.B) {
	for _, n := range []int{64, 256, 1024} {
		b.Run(fmt.Sprintf("N=%d", n), func(b *testing.B) {
			tmpl, fnEnv, userSyms, nonFlatSyms, mutableSyms := buildScopedLetChainBenchProgram(n)
			work := &Program{
				Instrs:  make([]IRInstr, len(tmpl.Instrs)),
				Extra:   make([]uint32, len(tmpl.Extra)),
				Strings: tmpl.Strings,
				Root:    tmpl.Root,
			}
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				work.Instrs = append(work.Instrs[:0], tmpl.Instrs...)
				work.Extra = append(work.Extra[:0], tmpl.Extra...)
				eliminateDeadBindings(work, fnEnv, userSyms, nonFlatSyms, mutableSyms)
			}
		})
	}
}

func TestM3F05CompactionAndDeadMutatedFieldRecovery(t *testing.T) {
	t.Parallel()

	t.Run("compacts_dead_instrs_and_extra", func(t *testing.T) {
		t.Parallel()
		src := `
let d1 = (10 + 20) * (30 + 40)
let d2 = if false then d1 + 1 else d1 + 2
let d3 = [1; 2; 3; 4; 5; 6; 7; 8]
let keep = (20 + 22)
keep
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer failed: %v", err)
		}
		prog := Lower(p.Arena, chk.Types, root)
		beforeInstrs := len(prog.Instrs)
		Optimize(prog)
		if err := Verify(prog); err != nil {
			t.Fatalf("IR verify failed after compaction: %v", err)
		}
		if len(prog.Instrs) != 1 || prog.Root != 0 {
			t.Fatalf("expected compacted single-const program (len=1, root=0), got len=%d (before=%d) root=%d",
				len(prog.Instrs), beforeInstrs, prog.Root)
		}
		if prog.Instrs[0].Kind != IRConst || prog.Instrs[0].SubOp != ConstInt || int64(prog.Instrs[0].Data) != 42 {
			t.Fatalf("expected ConstInt(42), got %+v", prog.Instrs[0])
		}
	})

	t.Run("dead_record_store_pruned_restores_load_folding", func(t *testing.T) {
		t.Parallel()
		src := `
type MutRec = { mutable X: int; Y: int }
let r = { X = 10; Y = 32 }
if false then
    r.X <- 999
else
    ()
r.X + r.Y
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer failed: %v", err)
		}
		prog := Lower(p.Arena, chk.Types, root)
		Optimize(prog)
		if err := Verify(prog); err != nil {
			t.Fatalf("IR verify failed: %v", err)
		}
		if mut := prog.ComputeMutatedFields(); len(mut) != 0 {
			t.Fatalf("expected no mutated fields after dead store pruning, got %v", mut)
		}
		rootIns := prog.Instrs[prog.Root]
		if rootIns.Kind != IRConst || rootIns.SubOp != ConstInt || int64(rootIns.Data) != 42 {
			t.Fatalf("expected r.X + r.Y to fold to ConstInt(42) once dead store is pruned, got %+v", rootIns)
		}
	})

	t.Run("load_adt_payload_fallback_never_remaps_to_zero", func(t *testing.T) {
		t.Parallel()
		st := token.NewStringTable(32, 256)
		tagSome := st.InternString("Some")
		symV := st.InternString("v")
		prog := &Program{Strings: st}
		// Dead instructions at indices 0..2
		prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
		prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 2})
		prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 3})
		// Reachable fallback at index 3 (lowest reachable ID!)
		fbID := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 99})
		// Reachable var at index 4
		varID := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(symV)})
		// LoadADTPayload referencing fallback fbID (which is the lowest reachable ID!)
		loadID := prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadADTPayload, Arg0: uint32(varID), Arg1: uint32(fbID), Data: uint64(tagSome)})
		prog.Root = prog.Emit(IRInstr{Kind: IRFn, Data: uint64(symV), Arg0: uint32(loadID)})

		compactReachable(prog)
		if err := Verify(prog); err != nil {
			t.Fatalf("Verify failed: %v", err)
		}
		fnIns := prog.Instrs[prog.Root]
		loadIns := prog.Instrs[fnIns.Arg0]
		if loadIns.Kind != IRLoad || loadIns.SubOp != LoadADTPayload {
			t.Fatalf("expected LoadADTPayload, got %+v", loadIns)
		}
		if loadIns.Arg1 == 0 {
			t.Fatalf("LoadADTPayload fallback Arg1 must never remap to 0 sentinel")
		}
		fbIns := prog.Instrs[loadIns.Arg1]
		if fbIns.Kind != IRConst || fbIns.Data != 99 {
			t.Fatalf("expected fallback ConstInt(99), got %+v", fbIns)
		}
	})
}

func BenchmarkOptimizeM3F05(b *testing.B) {
	src := `
type MutRec = { mutable X: int; Y: int; Z: int }
let helper a b =
    let r = { X = a + 1; Y = b * 2; Z = a - b }
    if false then r.X <- 999 else ()
    r.X + r.Y + r.Z
let dead1 = (1 + 2) * (3 + 4) + (5 * 6)
let dead2 = [1; 2; 3; 4; 5; 6; 7; 8; 9; 10]
let f x =
    let a = helper x 10
    let b = helper a 20
    let c = helper b 30
    a + b + c
f 5
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		b.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		b.Fatalf("infer failed: %v", err)
	}
	tmpl := Lower(p.Arena, chk.Types, root)
	cloneStrings := func(src *token.StringTable) *token.StringTable {
		dst := token.NewStringTable(src.Len()*8+64, src.Len()+64)
		for id := 1; id <= src.Len(); id++ {
			dst.InternString(src.String(token.StringID(id)))
		}
		return dst
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		b.StopTimer()
		work := &Program{
			Instrs:  append([]IRInstr(nil), tmpl.Instrs...),
			Extra:   append([]uint32(nil), tmpl.Extra...),
			Strings: cloneStrings(tmpl.Strings),
			Root:    tmpl.Root,
		}
		b.StartTimer()
		Optimize(work)
	}
}

func TestM3F08InlineUndoTrailAndReachableUsesParity(t *testing.T) {
	t.Parallel()
	src := `
let helper a b =
    let t = a + b
    let res =
        match a with
        | 0 ->
            let t = b * 10
            t + 1
        | _ ->
            let f = fn t -> t + 2
            f t + t
    res
let xs = [1; 2; 3; 4; 5; 6]
let folded =
    xs
    |> List.filter (fn x -> x % 2 == 0)
    |> List.map (fn x -> x * 3)
    |> List.fold (fn acc x -> acc + x) 0
let test_root = helper 0 5 + helper 3 4
test_root + folded
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	Optimize(prog)
	if err := Verify(prog); err != nil {
		t.Fatalf("IR verify failed after M3-F08 Optimize: %v", err)
	}
	// Verify test_root was kept live by computeLiveSymbolUsesAndReachableReuse
	uses, reachable := computeLiveSymbolUsesAndReachable(prog)
	testRootSym := prog.Strings.InternString("test_root")
	if uses[testRootSym] == 0 {
		t.Fatalf("expected test_root symbol to remain counted as live")
	}
	liveCount := 0
	for _, r := range reachable {
		if r {
			liveCount++
		}
	}
	if liveCount == 0 {
		t.Fatalf("expected reachable instructions after Optimize")
	}
}

func BenchmarkM3F08OptimizeInlineAndReachability(b *testing.B) {
	var sb strings.Builder
	sb.WriteString(`
let add3 a b c =
    let s = a + b
    let t = s + c
    t
let classify x =
    match x with
    | 0 -> 10
    | 1 -> 20
    | n ->
        let k = n * 2
        let f = fn y -> y + k
        f n
let xs = [1; 2; 3; 4; 5; 6; 7; 8]
let ys =
    xs
    |> List.filter (fn x -> x % 2 == 0)
    |> List.map (fn x -> x * 3)
    |> List.map (fn x -> x + 1)
`)
	for i := 0; i < 24; i++ {
		fmt.Fprintf(&sb, "let v%d = add3 (classify %d) (List.length ys) %d\n", i, i%4, i)
	}
	sb.WriteString("v0")
	for i := 1; i < 24; i++ {
		fmt.Fprintf(&sb, " + v%d", i)
	}
	sb.WriteString("\n")

	p, root, err := parser.ParseSource([]byte(sb.String()), nil)
	if err != nil {
		b.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		b.Fatalf("infer failed: %v", err)
	}
	tmpl := Lower(p.Arena, chk.Types, root)
	cloneStrings := func(src *token.StringTable) *token.StringTable {
		dst := token.NewStringTable(src.Len()*12+64, src.Len()+64)
		for id := 1; id <= src.Len(); id++ {
			dst.Intern(src.Bytes(token.StringID(id)))
		}
		return dst
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		b.StopTimer()
		work := &Program{
			Instrs:  append([]IRInstr(nil), tmpl.Instrs...),
			Extra:   append([]uint32(nil), tmpl.Extra...),
			Strings: cloneStrings(tmpl.Strings),
			Root:    tmpl.Root,
		}
		b.StartTimer()
		Optimize(work)
	}
}

func TestW3F02FreshOptSymZeroTableGrowthAndNoCollision(t *testing.T) {
	src := []byte(`
let xs = [1; 2; 3; 4; 5; 6; 7; 8]
let total =
    xs
    |> List.filter (fn x -> x % 2 == 0)
    |> List.map (fn x -> x * 3)
    |> List.fold (fn acc x -> acc + x) 0
let rec fib n = if n <= 1 then n else fib (n - 1) + fib (n - 2)
total + fib 10
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatal(err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatal(err)
	}

	// Warm up one pass to populate reused optimizer symbols.
	first := Lower(p.Arena, chk.Types, root)
	Optimize(first)
	lenAfterFirst := p.Arena.Strings.Len()

	// Repeated Lower+Optimize on the shared StringTable must NOT intern new symbols.
	for i := 0; i < 100; i++ {
		prog := Lower(p.Arena, chk.Types, root)
		Optimize(prog)
		if err := Verify(prog); err != nil {
			t.Fatalf("iter %d Verify failed: %v", i, err)
		}
	}
	if got := p.Arena.Strings.Len(); got != lenAfterFirst {
		t.Fatalf("StringTable grew across repeated Optimize runs: %d -> %d", lenAfterFirst, got)
	}

	// Pre-existing symbol collision in prog.Instrs must be avoided cleanly.
	st := token.NewStringTable(256, 32)
	prog := NewProgram(32, st)
	base := st.InternString("v")
	existing1 := st.InternString("v$i1")
	c1 := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
	v1 := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(existing1)})
	prog.Root = prog.Emit(IRInstr{Kind: IRLet, Arg0: uint32(c1), Arg1: uint32(v1), Data: uint64(existing1)})
	var state optInlineState
	s1 := freshOptSym(prog, base, &state)
	s2 := freshOptSym(prog, base, &state)
	if s1 == existing1 || s2 == existing1 || s1 == s2 {
		t.Fatalf("freshOptSym collided: existing=%q s1=%q s2=%q", st.String(existing1), st.String(s1), st.String(s2))
	}

	// Sparse high StringIDs (>4096) in analyzeLiveAndSameScopeUses and ConvertClosures must work cleanly.
	for i := 0; i < 4200; i++ {
		st.InternString(fmt.Sprintf("pad_%d", i))
	}
	highSym := st.InternString("high_sym")
	hc := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 99})
	hv := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(highSym)})
	prog.Root = prog.Emit(IRInstr{Kind: IRLet, Arg0: uint32(hc), Arg1: uint32(hv), Data: uint64(highSym)})
	Optimize(prog)
	if err := Verify(prog); err != nil {
		t.Fatalf("high-ID Verify failed: %v", err)
	}
}
