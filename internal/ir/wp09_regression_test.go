package ir

import (
	"testing"

	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func lowerAndOpt(t *testing.T, src string, opt bool) *Program {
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
	if opt {
		Optimize(prog)
	}
	return prog
}

func TestWP09_BE08_LowerLetFlatteningAndDestructuringFlags(t *testing.T) {
	t.Parallel()

	// Destructuring `use (a, b)` must emit IRFlagDispose disposal instructions.
	srcUse := `
let f (r1: string) (r2: string) =
    use (a, b) = (r1, r2)
    a + b
f "x" "y"
`
	prog := lowerAndOpt(t, srcUse, false)
	disposeTryCount := 0
	for _, ins := range prog.Instrs {
		if ins.Kind == IRPrim && ins.SubOp == PrimTryFinally && ins.Flags&IRFlagDispose != 0 {
			disposeTryCount++
		}
	}
	if disposeTryCount < 2 {
		t.Fatalf("BE-08: expected >= 2 IRFlagDispose PrimTryFinally blocks for `use (a, b)`, got %d", disposeTryCount)
	}

	// Destructuring `let mutable (a, b) = (1, 2)` must propagate IRFlagMutable onto bound IRLets.
	pMut, rootMut, err := parser.ParseSource([]byte("let mutable (a, b) = (1, 2)\na"), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	progMut := Lower(pMut.Arena, nil, rootMut)
	mutCount := 0
	for _, ins := range progMut.Instrs {
		if ins.Kind == IRLet && ins.Flags&IRFlagMutable != 0 {
			name := progMut.Strings.String(token.StringID(ins.Data))
			if name == "a" || name == "b" {
				mutCount++
			}
		}
	}
	if mutCount != 2 {
		t.Fatalf("BE-08: expected IRFlagMutable on both a and b, got %d", mutCount)
	}
}

func TestWP09_BE11_OptimizerShadowedStdlibPurity(t *testing.T) {
	t.Parallel()

	src := `
let mutable hits = 0
let myLen (xs: List<int>) =
    hits <- hits + 1
    42
let List = { length = myLen }
let unused = List.length [1; 2; 3]
hits
`
	prog := lowerAndOpt(t, src, true)
	// `List.length [1; 2; 3]` has a side effect and must NOT be eliminated or folded to 3!
	rootIns := prog.Instrs[prog.Root]
	if rootIns.Kind == IRConst && rootIns.SubOp == ConstInt && int64(rootIns.Data) == 0 {
		t.Fatalf("BE-11: optimizer eliminated side-effecting shadowed List.length call")
	}
	foundCall := false
	for _, ins := range prog.Instrs {
		if ins.Kind == IRApp {
			foundCall = true
			break
		}
	}
	if !foundCall {
		t.Fatalf("BE-11: expected shadowed List.length call to be preserved after Optimize")
	}
}

func TestWP09_BE13_NoArrayRevDoubleFold(t *testing.T) {
	t.Parallel()

	src := `
let a = [|1; 2; 3|]
let b = Array.rev (Array.rev a)
b
`
	prog := lowerAndOpt(t, src, true)
	revCalls := 0
	for _, ins := range prog.Instrs {
		if ins.Kind == IRLoad && ins.SubOp == LoadRecordField && ins.Aux != 0 {
			if prog.Strings.String(token.StringID(ins.Aux)) == "Array.rev" {
				revCalls++
			}
		}
	}
	if revCalls < 2 {
		t.Fatalf("BE-13: Array.rev(Array.rev a) must NOT be folded to a (found %d Array.rev loads)", revCalls)
	}
}

func TestWP09_BE14_AppendProgramRelocatesLoadADTPayloadArg1(t *testing.T) {
	t.Parallel()

	st := token.NewStringTable(64, 16)
	dst := NewProgram(16, st)
	dst.Root = dst.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
	dst.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 2})
	base := uint32(len(dst.Instrs))

	src := NewProgram(16, st)
	scrut := src.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 10})
	apRes := src.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocADT, Arg0: uint32(NoInstr), Data: uint64(st.InternString("Even"))})
	fallback := src.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 99})
	_ = scrut
	load := src.Emit(IRInstr{
		Kind:  IRLoad,
		SubOp: LoadADTPayload,
		Arg0:  uint32(apRes),
		Arg1:  uint32(fallback),
		Data:  uint64(st.InternString("Even")),
	})
	src.Root = load

	relocRoot := AppendProgram(dst, src)
	relocIns := dst.Instrs[relocRoot]
	wantArg1 := uint32(fallback) + base
	if relocIns.Arg1 != wantArg1 {
		t.Fatalf("BE-14: AppendProgram failed to relocate LoadADTPayload.Arg1: got %d, want %d", relocIns.Arg1, wantArg1)
	}
}

func TestWP09_BE15_MatchFallthroughRaisesAndComposeSingleEval(t *testing.T) {
	t.Parallel()

	// Non-exhaustive match must emit PrimRaise with MatchFailureException, not ConstUnit.
	pMatch, rootMatch, err := parser.ParseSource([]byte(`match 3 with | 1 -> 10 | 2 -> 20`), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	prog := Lower(pMatch.Arena, nil, rootMatch)
	foundMatchFailRaise := false
	for _, ins := range prog.Instrs {
		if ins.Kind == IRPrim && ins.SubOp == PrimRaise && int(ins.Arg0) < len(prog.Instrs) {
			arg := prog.Instrs[ins.Arg0]
			if arg.Kind == IRAlloc && arg.SubOp == AllocADT &&
				prog.Strings.String(token.StringID(arg.Data)) == "MatchFailureException" {
				foundMatchFailRaise = true
				break
			}
		}
	}
	if !foundMatchFailRaise {
		t.Fatalf("BE-15: expected non-exhaustive match fallthrough to raise MatchFailureException")
	}

	// Compose `f >> g` must bind f and g outside the returned IRFn (strict CBV).
	progComp := lowerAndOpt(t, `
let mkF () = fn x -> x + 1
let mkG () = fn x -> x * 2
let h = (mkF ()) >> (mkG ())
h 5
`, false)
	// Root is PrimSeqBlock; `let h = ...` RHS should be IRLet wrapping IRFn, not bare IRFn containing mkF/mkG calls.
	hSym := progComp.Strings.InternString("h")
	for _, ins := range progComp.Instrs {
		if ins.Kind == IRLet && token.StringID(ins.Data) == hSym {
			rhs := progComp.Instrs[ins.Arg0]
			if rhs.Kind == IRFn {
				t.Fatalf("BE-15: KindCompose lowered directly to IRFn without binding f/g outside lambda")
			}
		}
	}

	// Caret `^` must lower to PrimAdd without IRFlagIntOp.
	progCaret := lowerAndOpt(t, `"hello " ^ "world"`, false)
	caretRoot := progCaret.Instrs[progCaret.Root]
	if caretRoot.Kind != IRPrim || caretRoot.SubOp != PrimAdd || caretRoot.Flags&IRFlagIntOp != 0 {
		t.Fatalf("BE-15: expected `^` to lower to string PrimAdd without IRFlagIntOp, got %+v", caretRoot)
	}
}

func TestWP09_BE13_CloneAndSubstituteSwitchBranchScope(t *testing.T) {
	t.Parallel()

	st := token.NewStringTable(64, 16)
	xSym := st.InternString("x")
	pSym := st.InternString("p")
	prog := NewProgram(32, st)

	// Outer `x` variable
	cOuter := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 100})
	vXArm2 := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
	// Arm 1: `let x = 1; x` (statement-form IRLet inside PrimSeqBlock)
	c1 := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
	letXArm1 := prog.Emit(IRInstr{Kind: IRLet, Arg0: uint32(c1), Arg1: uint32(NoInstr), Data: uint64(xSym)})
	vXArm1 := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
	s1, cnt1 := prog.AddExtra([]InstrID{letXArm1, vXArm1})
	arm1 := prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s1, Arg1: cnt1})
	// Switch on param `p`: tag 1 -> arm1, default -> vXArm2 (must still refer to outer x, NOT arm1's renamed x!)
	vP := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(pSym)})
	cStart, cCount := prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: arm1}})
	sw := prog.Emit(IRInstr{Kind: IRSwitch, Arg0: uint32(vP), Arg1: cStart, Aux: uint32(vXArm2), Data: uint64(cCount)})

	localRenames := map[token.StringID]token.StringID{}
	paramToArg := map[token.StringID]InstrID{pSym: cOuter}
	clonedSw, ok := cloneAndSubstitute(prog, sw, paramToArg, localRenames, false, make(map[InstrID]InstrID))
	if !ok {
		t.Fatalf("cloneAndSubstitute failed")
	}
	if len(localRenames) != 0 {
		t.Fatalf("BE-13: switch leaked localRenames after cloning: %v", localRenames)
	}
	swIns := prog.Instrs[clonedSw]
	auxVar := prog.Instrs[swIns.Aux]
	if auxVar.Kind != IRVar || token.StringID(auxVar.Data) != xSym {
		t.Fatalf("BE-13: switch default branch was corrupted by sibling arm rename: got %+v, want IRVar(%d)", auxVar, xSym)
	}
}

func TestWP09_BE14_BE18_VisitChildrenVerifyClosureAndAlphaRename(t *testing.T) {
	t.Parallel()

	st := token.NewStringTable(64, 16)
	xSym := st.InternString("x")
	ySym := st.InternString("y")
	tagSym := st.InternString("Even")

	prog := NewProgram(32, st)
	c1 := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
	c2 := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 2})
	// StoreVar with Arg0 = NoInstr must ONLY visit Arg1 (c2), NOT Arg0
	stVar := prog.Emit(IRInstr{Kind: IRStore, SubOp: StoreVar, Arg0: uint32(NoInstr), Arg1: uint32(c2), Data: uint64(xSym)})
	var storeChildren []InstrID
	prog.VisitChildren(stVar, func(cid InstrID) { storeChildren = append(storeChildren, cid) })
	if len(storeChildren) != 1 || storeChildren[0] != c2 {
		t.Fatalf("BE-14: VisitChildren(StoreVar) got %v, want [%d]", storeChildren, c2)
	}

	// LoadADTPayload with Arg1 fallback must visit BOTH Arg0 and Arg1
	adt := prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocADT, Arg0: uint32(NoInstr), Data: uint64(tagSym)})
	vx := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
	load := prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadADTPayload, Arg0: uint32(adt), Arg1: uint32(vx), Data: uint64(tagSym)})
	var loadChildren []InstrID
	prog.VisitChildren(load, func(cid InstrID) { loadChildren = append(loadChildren, cid) })
	if len(loadChildren) != 2 || loadChildren[0] != adt || loadChildren[1] != vx {
		t.Fatalf("BE-14: VisitChildren(LoadADTPayload) got %v, want [%d, %d]", loadChildren, adt, vx)
	}

	// Closure conversion must capture `x` referenced ONLY via LoadADTPayload.Arg1!
	fn := prog.Emit(IRInstr{Kind: IRFn, Arg0: uint32(load), Arg1: uint32(NoInstr), Data: uint64(ySym)})
	letX := prog.Emit(IRInstr{Kind: IRLet, Arg0: uint32(c1), Arg1: uint32(fn), Data: uint64(xSym)})
	prog.Root = letX
	if err := Verify(prog); err != nil {
		t.Fatalf("BE-14: Verify failed on valid program: %v", err)
	}
	ConvertClosures(prog)
	fnIns := prog.Instrs[fn]
	if fnIns.Aux != 1 || token.StringID(prog.Extra[fnIns.Arg1]) != xSym {
		t.Fatalf("BE-14: ConvertClosures missed free var in LoadADTPayload.Arg1: fnIns=%+v", fnIns)
	}

	// Alpha-renamer must rename shadowed `x` inside LoadADTPayload.Arg1!
	prog2 := NewProgram(32, st)
	ca := prog2.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 10})
	cb := prog2.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 20})
	adt2 := prog2.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocADT, Arg0: uint32(NoInstr), Data: uint64(tagSym)})
	vx2 := prog2.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
	load2 := prog2.Emit(IRInstr{Kind: IRLoad, SubOp: LoadADTPayload, Arg0: uint32(adt2), Arg1: uint32(vx2), Data: uint64(tagSym)})
	innerLet := prog2.Emit(IRInstr{Kind: IRLet, Arg0: uint32(cb), Arg1: uint32(load2), Data: uint64(xSym)})
	outerLet := prog2.Emit(IRInstr{Kind: IRLet, Arg0: uint32(ca), Arg1: uint32(innerLet), Data: uint64(xSym)})
	prog2.Root = outerLet
	alphaRenameLocals(prog2)
	innerSym := token.StringID(prog2.Instrs[innerLet].Data)
	if innerSym == xSym {
		t.Fatalf("BE-14: expected alphaRenameLocals to rename inner shadowed x")
	}
	if gotSym := token.StringID(prog2.Instrs[vx2].Data); gotSym != innerSym {
		t.Fatalf("BE-14: alphaRenameLocals missed IRVar inside LoadADTPayload.Arg1: got %d, want %d", gotSym, innerSym)
	}

	// Verify rejects invalid sub-opcodes (BE-18 dead sub-opcodes) and out-of-bounds operands
	badSubOp := NewProgram(8, st)
	badSubOp.Root = badSubOp.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocADT + 1, Arg0: 0})
	if err := Verify(badSubOp); err == nil {
		t.Fatalf("BE-18: expected Verify to reject invalid/removed IRAlloc sub-opcode")
	}
	badChild := NewProgram(8, st)
	badChild.Root = badChild.Emit(IRInstr{Kind: IRLoad, SubOp: LoadADTPayload, Arg0: 0, Arg1: 999})
	if err := Verify(badChild); err == nil {
		t.Fatalf("BE-14: expected Verify to reject out-of-bounds LoadADTPayload.Arg1")
	}
}
