package types

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/token"
)

func wp12Check(t *testing.T, src string) (*Checker, TypeID, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v\nsource:\n%s", err, src)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	return chk, ty, err
}

func wp12ExpectErr(t *testing.T, name, src string) {
	t.Helper()
	_, _, err := wp12Check(t, src)
	if err == nil {
		t.Errorf("%s: expected type error, got nil\nsource:\n%s", name, src)
	}
}

func wp12ExpectOK(t *testing.T, name, src string) *Checker {
	t.Helper()
	chk, _, err := wp12Check(t, src)
	if err != nil {
		t.Errorf("%s: unexpected type error: %v\nsource:\n%s", name, err, src)
	}
	return chk
}

func TestWP12MeasureNormalizationAndUnification(t *testing.T) {
	t.Parallel()

	t.Run("gt16_units_and_normalize", func(t *testing.T) {
		t.Parallel()
		st := token.NewStringTable(1024, 64)
		ta := NewTypeArena(64, st)

		// >16 units triggers slices.SortFunc branch in normalizeMeasureTermsInPlace and heap buf in AddMeasure.
		var terms []MeasureTerm
		for i := 20; i >= 1; i-- {
			u := st.InternString(fmt.Sprintf("u%02d", i))
			terms = append(terms, MeasureTerm{Unit: u, Exp: 1})
		}
		// Duplicate + cancelling term + zero/NoString skipped terms
		u01 := st.InternString("u01")
		u02 := st.InternString("u02")
		terms = append(terms,
			MeasureTerm{Unit: u01, Exp: -1},           // cancels u01 to 0
			MeasureTerm{Unit: u02, Exp: 2},            // merges u02 -> exp 3
			MeasureTerm{Unit: token.NoString, Exp: 1}, // skipped
			MeasureTerm{Unit: u02, Exp: 0},            // skipped
		)
		mID := ta.AddMeasure(terms)
		if mID == 0 {
			t.Fatalf("expected non-zero MeasureID")
		}
		formatted := ta.FormatMeasure(mID)
		if strings.Contains(formatted, "u01") {
			t.Fatalf("expected u01 to cancel out, got %q", formatted)
		}
		if !strings.Contains(formatted, "u02^3") {
			t.Fatalf("expected u02^3 in %q", formatted)
		}
		// Interning identical normalized measure hits hash-consing fast path.
		if mID2 := ta.AddMeasure(terms); mID2 != mID {
			t.Fatalf("expected hash-consed MeasureID %d, got %d", mID, mID2)
		}
		if ta.AddMeasure(nil) != 0 {
			t.Fatalf("expected 0 for empty terms")
		}
		if ta.FormatMeasure(0) != "1" || ta.FormatMeasure(9999) != "1" {
			t.Fatalf("expected \"1\" for dimensionless/oob measure")
		}

		// Overflow in normalizeMeasureTermsInPlace
		if _, err := normalizeMeasureTermsInPlace([]MeasureTerm{
			{Unit: u01, Exp: math.MaxInt16},
			{Unit: u01, Exp: 1},
		}); err == nil {
			t.Fatalf("expected int16 overflow error")
		}
		if res, err := normalizeMeasureTermsInPlace(nil); err != nil || res != nil {
			t.Fatalf("expected nil, nil for empty normalizeMeasureTermsInPlace")
		}

		// normalizeMeasureVarTermsInPlace: unsorted, duplicate merge, cancellation, zero/NoType, overflow
		v1 := ta.FreshMeasureVar()
		v2 := ta.FreshMeasureVar()
		v3 := ta.FreshMeasureVar()
		if res, err := normalizeMeasureVarTermsInPlace(nil); err != nil || res != nil {
			t.Fatalf("expected nil for empty vars")
		}
		normV, err := normalizeMeasureVarTermsInPlace([]MeasureVarTerm{
			{Var: v3, Exp: 1},
			{Var: v1, Exp: 2},
			{Var: v2, Exp: 1},
			{Var: v2, Exp: -1},
			{Var: v1, Exp: 1},
			{Var: NoType, Exp: 1},
			{Var: v3, Exp: 0},
		})
		if err != nil || len(normV) != 2 || normV[0].Var != v1 || normV[0].Exp != 3 {
			t.Fatalf("unexpected normV: %+v err=%v", normV, err)
		}
		if _, err := normalizeMeasureVarTermsInPlace([]MeasureVarTerm{
			{Var: v1, Exp: math.MaxInt16},
			{Var: v1, Exp: 1},
		}); err == nil {
			t.Fatalf("expected int16 overflow in normalizeMeasureVarTermsInPlace")
		}
	})

	t.Run("merge_multiply_unify_and_cycle", func(t *testing.T) {
		t.Parallel()
		st := token.NewStringTable(512, 32)
		ta := NewTypeArena(64, st)
		kg := st.InternString("kg")
		m := st.InternString("m")
		s := st.InternString("s")

		mKG := ta.AddMeasure([]MeasureTerm{{Unit: kg, Exp: 1}})
		mM := ta.AddMeasure([]MeasureTerm{{Unit: m, Exp: 1}})
		mS := ta.AddMeasure([]MeasureTerm{{Unit: s, Exp: 1}})
		mMin := ta.AddMeasure([]MeasureTerm{{Unit: kg, Exp: math.MinInt16}})

		// MultiplyMeasuresChecked fast paths & overflow
		if id, err := ta.MultiplyMeasuresChecked(mKG, 0, false); err != nil || id != mKG {
			t.Fatalf("m * 1 failed: %d %v", id, err)
		}
		if id, err := ta.MultiplyMeasuresChecked(0, mKG, false); err != nil || id != mKG {
			t.Fatalf("1 * m failed: %d %v", id, err)
		}
		if id, err := ta.MultiplyMeasuresChecked(mKG, mKG, true); err != nil || id != 0 {
			t.Fatalf("m / m failed: %d %v", id, err)
		}
		if _, err := ta.MultiplyMeasuresChecked(mM, mMin, true); err == nil {
			t.Fatalf("expected overflow negating MinInt16 in mergeSortedMeasures (u2 < u1)")
		}
		if _, err := ta.MultiplyMeasuresChecked(mMin, mMin, false); err == nil {
			t.Fatalf("expected overflow adding MinInt16+MinInt16")
		}
		if _, err := ta.MultiplyMeasuresChecked(0, mMin, true); err == nil {
			t.Fatalf("expected overflow negating trailing MinInt16")
		}
		if _, err := ta.MultiplyMeasuresChecked(mS, mKG, true); err != nil {
			t.Fatalf("unexpected error: %v", err)
		}

		// Measure variables: mergeSortedMeasureVars, absInt16, unifyMeasures, FormatMeasure
		vA := ta.FreshMeasureVar()
		ta.Nodes[vA].Name = st.InternString("'a")
		vB := ta.FreshMeasureVar()
		vC := ta.FreshMeasureVar()
		ta.Level++
		vHigh := ta.FreshMeasureVar()
		ta.Level--
		vRigid := ta.FreshMeasureVar()
		ta.Nodes[vRigid].Flags |= TypeFlagRigid

		// Multiply with vars (covering a<b, b<a, a==b, trailing, invertRight, overflow)
		mv1 := ta.addMeasureExpr([]MeasureTerm{{Unit: m, Exp: 1}}, []MeasureVarTerm{{Var: vA, Exp: 1}, {Var: vC, Exp: 2}})
		mv2 := ta.addMeasureExpr([]MeasureTerm{{Unit: s, Exp: 1}}, []MeasureVarTerm{{Var: vB, Exp: 1}, {Var: vC, Exp: 2}})
		prod, err := ta.MultiplyMeasuresChecked(mv1, mv2, false)
		if err != nil {
			t.Fatalf("MultiplyMeasuresChecked with vars failed: %v", err)
		}
		if got := ta.FormatMeasure(prod); !strings.Contains(got, "'a") || !strings.Contains(got, "^4") {
			t.Fatalf("unexpected formatted measure with vars: %q", got)
		}
		if _, err := ta.MultiplyMeasuresChecked(mv1, mv2, true); err != nil {
			t.Fatalf("divide with vars failed: %v", err)
		}
		// Overflow in mergeSortedMeasureVars
		if _, err := mergeSortedMeasureVars([]MeasureVarTerm{{Var: vB, Exp: 1}}, []MeasureVarTerm{{Var: vA, Exp: math.MinInt16}}, true, nil); err == nil {
			t.Fatalf("expected overflow in mergeSortedMeasureVars b<a")
		}
		if _, err := mergeSortedMeasureVars([]MeasureVarTerm{{Var: vA, Exp: math.MinInt16}}, []MeasureVarTerm{{Var: vA, Exp: math.MinInt16}}, false, nil); err == nil {
			t.Fatalf("expected overflow in mergeSortedMeasureVars a==b")
		}
		if _, err := mergeSortedMeasureVars(nil, []MeasureVarTerm{{Var: vA, Exp: math.MinInt16}}, true, nil); err == nil {
			t.Fatalf("expected overflow in mergeSortedMeasureVars trailing")
		}

		// absInt16 & unifyMeasures with multiple vars (chooses smallest |exp|, clamps level of ovRoot)
		if absInt16(-5) != 5 || absInt16(5) != 5 {
			t.Fatalf("absInt16 wrong")
		}
		mLHS := ta.addMeasureExpr(nil, []MeasureVarTerm{{Var: vA, Exp: -2}, {Var: vHigh, Exp: 2}})
		mRHS := ta.addMeasureExpr([]MeasureTerm{{Unit: m, Exp: 2}}, nil)
		if err := ta.unifyMeasures(mLHS, mRHS); err != nil {
			t.Fatalf("unifyMeasures failed: %v", err)
		}
		// Verify expanding bound var works and level was clamped
		if ta.Nodes[vHigh].Left > ta.Nodes[vA].Left {
			t.Fatalf("expected vHigh level clamped")
		}
		if _, _, err := ta.resolveMeasure(mLHS); err != nil {
			t.Fatalf("resolveMeasure after bind failed: %v", err)
		}

		// Non-divisible exponent error (vB^2 = m^1) & rigid var error
		mSq := ta.addMeasureExpr(nil, []MeasureVarTerm{{Var: vB, Exp: 2}})
		if err := ta.unifyMeasures(mSq, mM); err == nil {
			t.Fatalf("expected non-divisible measure unification error")
		}
		mRig := ta.addMeasureExpr(nil, []MeasureVarTerm{{Var: vRigid, Exp: 1}})
		if err := ta.unifyMeasures(mRig, mM); err == nil {
			t.Fatalf("expected rigid measure unification error")
		}

		// Cycle detection in expandMeasureInto (depth > 64)
		vLoop := ta.FreshMeasureVar()
		mLoop := ta.addMeasureExpr(nil, []MeasureVarTerm{{Var: vLoop, Exp: 1}})
		loopUnit := ta.Add(TypeNode{Kind: TyMeasureUnit, Right: mLoop})
		ta.Nodes[vLoop].Parent = loopUnit
		if _, _, err := ta.resolveMeasure(mLoop); err == nil || !strings.Contains(err.Error(), "cycle") {
			t.Fatalf("expected cycle error, got %v", err)
		}

		// BuildMeasureFromAST (0% -> 100%) + extractASTMeasureTerms edge cases
		arena := ast.NewArena(32, 32, st)
		if got := ta.BuildMeasureFromAST(arena, ast.NoNode); got != 0 {
			t.Fatalf("expected 0 for NoNode")
		}
		n1 := arena.Add(ast.Node{Kind: ast.KindInt, Data: 1})
		n2 := arena.Add(ast.Node{Kind: ast.KindInt, Data: 2})
		nKG := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Data: uint64(kg)})
		nOne := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Data: uint64(st.InternString("1"))})
		nEmpty := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Data: 0})
		nPow := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Op: uint16(token.TokenCaret), Left: uint32(nKG), Right: uint32(n2)})
		nDiv := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Op: uint16(token.TokenSlash), Left: uint32(nPow), Right: uint32(n1)})
		nMul := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Op: uint16(token.TokenStar), Left: uint32(nDiv), Right: uint32(nOne)})
		if id := ta.BuildMeasureFromAST(arena, nMul); id == 0 {
			t.Fatalf("expected non-zero BuildMeasureFromAST")
		}
		if id := ta.BuildMeasureFromAST(arena, nEmpty); id != 0 {
			t.Fatalf("expected 0 for empty unit")
		}
		// Invalid numeric literal != 1
		if _, err := ta.buildMeasureFromAST(arena, n2, nil, nil); err == nil {
			t.Fatalf("expected error for numeric literal 2 in measure")
		}
		// Undeclared measure error
		if _, err := ta.buildMeasureFromAST(arena, nKG, map[token.StringID]bool{}, nil); err == nil {
			t.Fatalf("expected undeclared measure error")
		}
		// Exponent overflow in caret
		nHuge := arena.Add(ast.Node{Kind: ast.KindInt, Data: 40000})
		nHugePow := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Op: uint16(token.TokenCaret), Left: uint32(nKG), Right: uint32(nHuge)})
		if _, err := ta.buildMeasureFromAST(arena, nHugePow, nil, nil); err == nil {
			t.Fatalf("expected overflow error for caret")
		}
		// Unknown op & non-measure kind fallback
		nBadOp := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Op: uint16(token.TokenPlus), Left: uint32(nKG), Right: uint32(nKG)})
		if _, err := ta.buildMeasureFromAST(arena, nBadOp, nil, nil); err != nil {
			t.Fatalf("unexpected err for default op: %v", err)
		}
		nIdent := arena.Add(ast.Node{Kind: ast.KindIdent})
		if _, err := ta.buildMeasureFromAST(arena, nIdent, nil, nil); err != nil {
			t.Fatalf("unexpected err for non-measure kind: %v", err)
		}
	})
}

func TestWP12UnifyArenaAndDiagnostics(t *testing.T) {
	t.Parallel()

	t.Run("unify_errors_and_format", func(t *testing.T) {
		t.Parallel()
		st := token.NewStringTable(512, 32)
		ta := NewTypeArena(64, st)

		// Arena edge cases: Level==0, SetRowMutable(false), epoch wraparounds, getters on nil
		ta.Level = 0
		fv0 := ta.FreshVar()
		if ta.Nodes[fv0].Left != 1 {
			t.Fatalf("expected level 1 when ta.Level==0")
		}
		ta.SetRowMutable(fv0, st.InternString("x"), false)
		ta.genEpoch = ^uint32(0)
		if ta.nextGenEpoch() != 1 {
			t.Fatalf("expected genEpoch wraparound to 1")
		}
		ta.visitMarks = make([]uint32, len(ta.Nodes)+8)
		ta.visitEpoch = ^uint32(0)
		if ta.nextVisitEpoch() != 1 {
			t.Fatalf("expected visitEpoch wraparound to 1")
		}
		var nilArena *TypeArena
		if _, ok := nilArena.GetTypeTestKind(1); ok {
			t.Fatalf("expected false on nil arena")
		}
		if got := nilArena.GetOptionalCall(1); got != OptCallDirect {
			t.Fatalf("expected OptCallDirect on nil arena")
		}
		if _, ok := nilArena.GetExtMethodCall(1); ok {
			t.Fatalf("expected false on nil arena")
		}
		// Union rank ordering & concrete-concrete
		u1, u2, u3 := ta.FreshVar(), ta.FreshVar(), ta.FreshVar()
		r12 := ta.Union(u1, u2) // rank 0 == 0 -> rank 1
		if ta.Union(u3, r12) != r12 {
			t.Fatalf("expected higher-rank root to win")
		}
		if ta.Union(TypeInt, TypeInt) != TypeInt {
			t.Fatalf("expected Union(Int, Int) == Int")
		}

		// ClampLevel across all type kinds
		ta.Level = 5
		lv1, lv2, lv3, lv4 := ta.FreshVar(), ta.FreshVar(), ta.FreshVar(), ta.FreshVar()
		fX := st.InternString("x")
		fY := st.InternString("y")
		ta.SetRowField(lv1, fX, lv2)
		mVar := ta.FreshMeasureVar()
		mExpr := ta.addMeasureExpr(nil, []MeasureVarTerm{{Var: mVar, Exp: 1}})
		mTy := ta.MakeMeasureType(TypeFloat, mExpr)
		arrTy := ta.Add(TypeNode{Kind: TyArrow, Left: uint32(lv1), Right: uint32(mTy)})
		optTy := ta.Add(TypeNode{Kind: TyOption, Left: uint32(lv3)})
		sT, cT := ta.AddExtra([]TypeID{arrTy, optTy})
		tupTy := ta.Add(TypeNode{Kind: TyTuple, Left: sT, Right: cT})
		recTy := ta.Add(TypeNode{Kind: TyRecord})
		ta.SetRowField(recTy, fY, lv4)
		sR, cR := ta.AddExtra([]TypeID{tupTy, recTy})
		topTup := ta.Add(TypeNode{Kind: TyTuple, Left: sR, Right: cR})
		ta.ClampLevel(topTup, 1)
		for _, v := range []TypeID{lv1, lv2, lv3, lv4, mVar} {
			if ta.Nodes[ta.Find(v)].Left > 1 {
				t.Fatalf("expected var %d clamped to <= 1, got %d", v, ta.Nodes[ta.Find(v)].Left)
			}
		}

		// ConstrainNumeric / ConstrainAddable / ConstrainDimless errors
		if err := ta.ConstrainNumeric(NoType); err == nil {
			t.Fatalf("expected error for ConstrainNumeric(NoType)")
		}
		if err := ta.ConstrainNumeric(TypeString); err == nil {
			t.Fatalf("expected error for ConstrainNumeric(string)")
		}
		rowVar := ta.FreshVar()
		ta.SetRowField(rowVar, fX, TypeInt)
		if err := ta.ConstrainNumeric(rowVar); err == nil {
			t.Fatalf("expected error for ConstrainNumeric(rowVar)")
		}
		if err := ta.ConstrainAddable(NoType); err == nil {
			t.Fatalf("expected error for ConstrainAddable(NoType)")
		}
		if err := ta.ConstrainAddable(rowVar); err == nil {
			t.Fatalf("expected error for ConstrainAddable(rowVar)")
		}
		if err := ta.ConstrainAddable(TypeBool); err == nil {
			t.Fatalf("expected error for ConstrainAddable(bool)")
		}
		if err := ta.ConstrainDimless(NoType); err == nil {
			t.Fatalf("expected error for ConstrainDimless(NoType)")
		}
		if err := ta.ConstrainDimless(rowVar); err == nil {
			t.Fatalf("expected error for ConstrainDimless(rowVar)")
		}
		if err := ta.ConstrainDimless(TypeString); err == nil {
			t.Fatalf("expected error for ConstrainDimless(string)")
		}
		kgID := ta.AddMeasure([]MeasureTerm{{Unit: st.InternString("kg"), Exp: 1}})
		floatKG := ta.MakeMeasureType(TypeFloat, kgID)
		if err := ta.ConstrainDimless(floatKG); err == nil {
			t.Fatalf("expected error for ConstrainDimless(float<kg>)")
		}
		if err := ta.ConstrainNumeric(floatKG); err != nil {
			t.Fatalf("expected ConstrainNumeric(float<kg>) ok, got %v", err)
		}
		if err := ta.ConstrainAddable(floatKG); err != nil {
			t.Fatalf("expected ConstrainAddable(float<kg>) ok, got %v", err)
		}

		// Unify errors: TyVar+TyVar numeric+row conflict, occurs check both directions, row merging
		numVar := ta.FreshVar()
		_ = ta.ConstrainNumeric(numVar)
		if err := ta.Unify(numVar, rowVar); err == nil {
			t.Fatalf("expected numeric vs row var conflict")
		}
		rvA, rvB := ta.FreshVar(), ta.FreshVar()
		ta.SetRowField(rvA, fX, TypeInt)
		ta.SetRowMutable(rvA, fX, true)
		ta.SetRowField(rvB, fX, TypeInt)
		ta.SetRowField(rvB, fY, TypeString)
		ta.SetRowMutable(rvB, fY, true)
		if err := ta.Unify(rvA, rvB); err != nil {
			t.Fatalf("expected row var merge ok, got %v", err)
		}
		// Occurs check both sides (var vs arrow containing var)
		ov := ta.FreshVar()
		ovArr := ta.Add(TypeNode{Kind: TyArrow, Left: uint32(ov), Right: uint32(TypeInt)})
		if err := ta.Unify(ov, ovArr); err == nil {
			t.Fatalf("expected occurs check (L)")
		}
		if err := ta.Unify(ovArr, ov); err == nil {
			t.Fatalf("expected occurs check (R)")
		}
		// Concrete vs TyVar flag/row errors
		if err := ta.Unify(TypeString, numVar); err == nil {
			t.Fatalf("expected concrete vs numVar error")
		}
		if err := ta.Unify(rowVar, TypeInt); err == nil {
			t.Fatalf("expected rowVar vs int error")
		}
		if err := ta.Unify(TypeInt, rowVar); err == nil {
			t.Fatalf("expected int vs rowVar error")
		}
		// Missing field & immutable field on rowVar vs TyRecord
		recImm := ta.Add(TypeNode{Kind: TyRecord})
		ta.SetRowField(recImm, fX, TypeInt)
		rvMut := ta.FreshVar()
		ta.SetRowMutable(rvMut, fX, true)
		if err := ta.Unify(rvMut, recImm); err == nil {
			t.Fatalf("expected immutable field mutation error")
		}
		rvMiss := ta.FreshVar()
		ta.SetRowMutable(rvMiss, fY, true)
		if err := ta.Unify(rvMiss, recImm); err == nil {
			t.Fatalf("expected missing mutable field error")
		}
		// Structural record mismatch (missing & unexpected field)
		recOther := ta.Add(TypeNode{Kind: TyRecord})
		ta.SetRowField(recOther, fX, TypeInt)
		ta.SetRowField(recOther, fY, TypeBool)
		if err := ta.Unify(recImm, recOther); err == nil {
			t.Fatalf("expected unexpected field error")
		}
		if err := ta.Unify(recOther, recImm); err == nil {
			t.Fatalf("expected missing field error")
		}
		// Nominal record & ADT & Tuple arity & Measure vs Float & TyMeasureUnit & unsupported kind
		nRec1 := ta.Add(TypeNode{Kind: TyRecord, Name: st.InternString("R1")})
		nRec2 := ta.Add(TypeNode{Kind: TyRecord, Name: st.InternString("R2")})
		if err := ta.Unify(nRec1, nRec2); err == nil {
			t.Fatalf("expected nominal record mismatch")
		}
		adt1 := ta.Add(TypeNode{Kind: TyADT, Name: st.InternString("A1")})
		adt2 := ta.Add(TypeNode{Kind: TyADT, Name: st.InternString("A2")})
		if err := ta.Unify(adt1, adt2); err == nil {
			t.Fatalf("expected nominal ADT mismatch")
		}
		s2, c2 := ta.AddExtra([]TypeID{TypeInt, TypeInt})
		s3, c3 := ta.AddExtra([]TypeID{TypeInt, TypeInt, TypeInt})
		t2 := ta.Add(TypeNode{Kind: TyTuple, Left: s2, Right: c2})
		t3 := ta.Add(TypeNode{Kind: TyTuple, Left: s3, Right: c3})
		if err := ta.Unify(t2, t3); err == nil {
			t.Fatalf("expected tuple arity mismatch")
		}
		if err := ta.Unify(floatKG, TypeFloat); err == nil {
			t.Fatalf("expected float<kg> vs float mismatch")
		}
		if err := ta.Unify(TypeFloat, floatKG); err == nil {
			t.Fatalf("expected float vs float<kg> mismatch")
		}
		mUnit1 := ta.Add(TypeNode{Kind: TyMeasureUnit, Right: kgID})
		mUnit2 := ta.Add(TypeNode{Kind: TyMeasureUnit, Right: 0})
		if err := ta.Unify(mUnit1, mUnit2); err == nil {
			t.Fatalf("expected TyMeasureUnit mismatch")
		}
		badKind1 := ta.Add(TypeNode{Kind: TypeKind(250)})
		badKind2 := ta.Add(TypeNode{Kind: TypeKind(250)})
		if err := ta.Unify(badKind1, badKind2); err == nil {
			t.Fatalf("expected unsupported kind error")
		}

		// Format coverage across all kinds
		sG, cG := ta.AddExtra([]TypeID{TypeInt, TypeString})
		genRec := ta.Add(TypeNode{Kind: TyRecord, Name: st.InternString("GR"), Left: sG, Right: cG})
		genADT := ta.Add(TypeNode{Kind: TyADT, Name: st.InternString("GA"), Left: sG, Right: cG})
		resTy := ta.Add(TypeNode{Kind: TyResult, Left: uint32(TypeInt), Right: uint32(TypeString)})
		seqTy := ta.Add(TypeNode{Kind: TySeq, Left: uint32(TypeInt)})
		arrTy2 := ta.Add(TypeNode{Kind: TyArray, Left: uint32(TypeBool)})
		dimlessM := ta.Add(TypeNode{Kind: TyMeasure, Left: uint32(TypeFloat), Right: 0})
		for _, id := range []TypeID{NoType, TypeExn, resTy, seqTy, arrTy2, genRec, recImm, genADT, adt1, floatKG, dimlessM, badKind1} {
			if ta.Format(id) == "" {
				t.Fatalf("empty Format for %d", id)
			}
		}
	})

	t.Run("diagnostic_findNodeToken_and_format", func(t *testing.T) {
		t.Parallel()
		st := token.NewStringTable(256, 32)
		arena := ast.NewArena(64, 64, st)
		src := []byte("let x = 1\n")
		toks := []token.Token{
			{Kind: token.TokenLet, Line: 1, Col: 1, Start: 0, End: 3},
			{Kind: token.TokenIdent, Line: 1, Col: 5, Start: 4, End: 5},
		}
		arena.AddSource("test.fml", src, toks)
		chk := NewChecker(arena, nil)
		chk.AttachSource(src, toks)

		if chk.FormatDiagnostic(ast.NoNode, nil) != nil {
			t.Fatalf("expected nil for nil err")
		}
		already := errors.New("boom\n  --> line 1, col 1")
		if chk.FormatDiagnostic(ast.NoNode, already) != already {
			t.Fatalf("expected already-formatted error untouched")
		}

		validLeaf := arena.Add(ast.Node{Kind: ast.KindIdent, TokenIdx: 1})
		noTokLeaf := arena.Add(ast.Node{Kind: ast.KindIdent, TokenIdx: ast.NoToken})
		// Exercise every switch branch in findNodeTokenDepth
		recLit := arena.Add(ast.Node{Kind: ast.KindRecordLit, Data: uint64(validLeaf), TokenIdx: ast.NoToken})
		s3 := arena.AddExtra3(noTokLeaf, validLeaf, ast.NoNode)
		patLet := arena.Add(ast.Node{Kind: ast.KindLet, Op: 1, Left: s3, TokenIdx: ast.NoToken})
		regLet := arena.Add(ast.Node{Kind: ast.KindLet, Op: 0, Left: uint32(noTokLeaf), Right: uint32(validLeaf), TokenIdx: ast.NoToken})
		muLeaf := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Op: 0, TokenIdx: ast.NoToken})
		muOp := arena.Add(ast.Node{Kind: ast.KindMeasureUnit, Op: uint16(token.TokenStar), Left: uint32(noTokLeaf), Right: uint32(validLeaf), TokenIdx: ast.NoToken})
		prefix := arena.Add(ast.Node{Kind: ast.KindPrefix, Left: uint32(validLeaf), TokenIdx: ast.NoToken})
		infix := arena.Add(ast.Node{Kind: ast.KindInfix, Left: uint32(noTokLeaf), Right: uint32(validLeaf), TokenIdx: ast.NoToken})
		ifNode := arena.Add(ast.Node{Kind: ast.KindIf, Left: uint32(noTokLeaf), Right: uint32(noTokLeaf), Data: uint64(validLeaf), TokenIdx: ast.NoToken})
		ifMiss := arena.Add(ast.Node{Kind: ast.KindIf, Left: uint32(noTokLeaf), Right: uint32(noTokLeaf), TokenIdx: ast.NoToken})
		unknownKind := arena.Add(ast.Node{Kind: ast.NodeKind(250), TokenIdx: ast.NoToken})

		for _, nid := range []ast.NodeID{recLit, patLet, regLet, muOp, prefix, infix, ifNode} {
			err := chk.FormatDiagnostic(nid, errors.New("test err"))
			if !strings.Contains(err.Error(), "test.fml: line 1, col 5") {
				t.Fatalf("expected formatted diagnostic for node %d, got: %v", nid, err)
			}
		}
		for _, nid := range []ast.NodeID{noTokLeaf, muLeaf, ifMiss, unknownKind} {
			if _, _, ok := chk.findNodeToken(nid); ok {
				t.Fatalf("expected no token for node %d", nid)
			}
		}
		// Out-of-bounds line number in FormatDiagnostic
		tokOOB := []token.Token{{Kind: token.TokenIdent, Line: 99, Col: 0, Start: 0, End: 0}}
		arena2 := ast.NewArena(8, 8, st)
		nOOB := arena2.Add(ast.Node{Kind: ast.KindIdent, TokenIdx: 0})
		chk2 := NewChecker(arena2, nil)
		chk2.AttachSource(src, tokOOB)
		errOOB := chk2.FormatDiagnostic(nOOB, errors.New("oob"))
		if !strings.Contains(errOOB.Error(), "line 99, col 1") {
			t.Fatalf("expected line 99 fallback, got %v", errOOB)
		}
	})
}

func TestWP12DelNamedTypeAndDelTypeAliasRollback(t *testing.T) {
	t.Parallel()

	st := token.NewStringTable(256, 32)
	arena := ast.NewArena(16, 16, st)
	chk := NewChecker(arena, nil)

	kNamed := st.InternString("MyNamed")
	kAlias := st.InternString("MyAlias")
	kMissing := st.InternString("DoesNotExist")

	// Deleting non-existent entries is a safe no-op.
	chk.delNamedType(kMissing)
	chk.delTypeAlias(kMissing)

	// Without undo logging: delete removes permanently.
	chk.setNamedType(kNamed, TypeInt)
	chk.delNamedType(kNamed)
	if _, ok := chk.NamedTypes[kNamed]; ok {
		t.Fatalf("expected MyNamed deleted")
	}

	aliasInfo := TypeAliasInfo{Name: kAlias}
	chk.setTypeAlias(kAlias, aliasInfo)
	chk.delTypeAlias(kAlias)
	if _, ok := chk.TypeAliases[kAlias]; ok {
		t.Fatalf("expected MyAlias deleted")
	}

	// With undo logging active: delete is recorded and restored by restoreTypeEnv!
	chk.setNamedType(kNamed, TypeFloat)
	chk.setTypeAlias(kAlias, aliasInfo)
	snap := chk.snapshotTypeEnv()
	chk.delNamedType(kNamed)
	chk.delTypeAlias(kAlias)
	if _, ok := chk.NamedTypes[kNamed]; ok {
		t.Fatalf("expected MyNamed deleted inside snapshot")
	}
	if _, ok := chk.TypeAliases[kAlias]; ok {
		t.Fatalf("expected MyAlias deleted inside snapshot")
	}
	chk.restoreTypeEnv(snap)
	if ty, ok := chk.NamedTypes[kNamed]; !ok || ty != TypeFloat {
		t.Fatalf("expected MyNamed restored to TypeFloat, got (%v, %v)", ty, ok)
	}
	if _, ok := chk.TypeAliases[kAlias]; !ok {
		t.Fatalf("expected MyAlias restored")
	}

	// Also exercise restoreTypeEnv restoring overwritten entries across all env maps
	kRec := st.InternString("OuterRec")
	kField := st.InternString("of")
	kCtor := st.InternString("OuterCtor")
	kExt := st.InternString("OuterExt")
	kMeas := st.InternString("om")
	chk.setRecord(kRec, RecordInfo{RecordType: TypeInt})
	chk.setFieldToRec(kField, kRec)
	chk.setConstructor(kCtor, ConstructorInfo{ADTType: TypeInt})
	chk.setExtensionMethod(kRec, kExt, ExtMethodInfo{FnSym: kExt})
	chk.setMeasure(kMeas)

	snap2 := chk.snapshotTypeEnv()
	chk.setNamedType(kNamed, TypeBool)
	chk.setTypeAlias(kAlias, TypeAliasInfo{Name: kNamed})
	chk.setRecord(kRec, RecordInfo{RecordType: TypeString})
	chk.setFieldToRec(kField, kNamed)
	chk.setConstructor(kCtor, ConstructorInfo{ADTType: TypeBool})
	chk.setExtensionMethod(kRec, kExt, ExtMethodInfo{FnSym: kNamed})
	chk.setExtensionMethod(kRec, kMissing, ExtMethodInfo{FnSym: kMissing})
	chk.setMeasure(kMeas)
	chk.setMeasure(kMissing)
	chk.restoreTypeEnv(snap2)
	if chk.NamedTypes[kNamed] != TypeFloat || chk.Records[kRec].RecordType != TypeInt {
		t.Fatalf("expected restoreTypeEnv to restore overwritten entries")
	}
	if chk.Measures[kMissing] {
		t.Fatalf("expected newly added measure rolled back")
	}
}

func TestWP12ModuleSealingAndFunctorRollback(t *testing.T) {
	t.Parallel()

	// Valid rich module sealing: generic abstract type, generic transparent alias,
	// generic transparent record, generic transparent DU, module alias (sealed & unsealed),
	// mutable val, measure type var in signature, functor with transparent sigs.
	wp12ExpectOK(t, "rich_module_sealing_and_functors", `
[<Measure>] type m

module type RICH = sig
    type box<'a>
    type alias<'a> = 'a list
    type recT<'a> = { val1: 'a; mutable cnt: int }
    type duT<'a> = | Empty | One of 'a
    val makeBox : 'a -> box<'a>
    val unbox : box<'a> -> 'a
    val mutable counter : int
    val scale : float<'u> -> float<'u * 'u>
end

module Impl : RICH = struct
    type box<'a> = { inner: 'a }
    type alias<'a> = 'a list
    type recT<'a> = { val1: 'a; mutable cnt: int }
    type duT<'a> = | Empty | One of 'a
    let makeBox x = { inner = x }
    let unbox b = b.inner
    let mutable counter = 0
    let scale (x: float<'u>) : float<'u * 'u> = x * x
end

module UnsealedSrc = struct
    type t = int
    type r = { a: int; mutable b: string }
    type d = | D0 | D1 of int
    let mutable v = 1
    let id x = x
end

module CopyUnsealed = UnsealedSrc

module type SMALL = sig
    type t = int
    val id : 'a -> 'a
end
module SealedAlias : SMALL = UnsealedSrc

module type ARG_SIG = sig
    type pair<'a> = 'a * 'a
    type wrap<'a> = { item: 'a; mutable flag: bool }
    type choice<'a> = | Left of 'a | Right
    val mk : 'a -> wrap<'a>
end

module ArgImpl = struct
    type pair<'a> = 'a * 'a
    type wrap<'a> = { item: 'a; mutable flag: bool }
    type choice<'a> = | Left of 'a | Right
    let mk x = { item = x; flag = false }
end

module MakeUse = functor (A : ARG_SIG) -> struct
    type t = int
    let mutable n = 0
    let run x = A.mk x
end

module Used = MakeUse(ArgImpl)
(Impl.unbox (Impl.makeBox 1), CopyUnsealed.id 2, SealedAlias.id 3, Used.run 4)
`)

	// Sealing & validation error cases
	errCases := []struct {
		name string
		src  string
	}{
		{"unknown_sig", `module M : NO_SUCH_SIG = struct let x = 1 end`},
		{"unknown_functor_param_sig", `module F = functor (X : NO_SIG) -> struct let x = 1 end`},
		{"unknown_module_alias", `module A = NoSuchMod`},
		{"unknown_functor", `module A = struct let x = 1 end
module B = NoSuchFunc(A)`},
		{"unknown_arg_module", `module type S = sig val x : int end
module F = functor (X : S) -> struct let y = X.x end
module B = F(NoSuchArg)`},
		{"missing_type", `module type S = sig type t end
module M : S = struct let x = 1 end`},
		{"alias_arity_mismatch", `module type S = sig type t<'a> = 'a list end
module M : S = struct type t = int list end`},
		{"alias_type_mismatch", `module type S = sig type t = int end
module M : S = struct type t = string end`},
		{"record_expected", `module type S = sig type r = { x: int } end
module M : S = struct type r = int end`},
		{"record_arity_mismatch", `module type S = sig type r<'a> = { x: 'a } end
module M : S = struct type r = { x: int } end`},
		{"record_field_count_mismatch", `module type S = sig type r = { x: int; y: int } end
module M : S = struct type r = { x: int } end`},
		{"record_missing_field", `module type S = sig type r = { x: int } end
module M : S = struct type r = { y: int } end`},
		{"record_mutability_mismatch", `module type S = sig type r = { mutable x: int } end
module M : S = struct type r = { x: int } end`},
		{"record_field_type_mismatch", `module type S = sig type r = { x: int } end
module M : S = struct type r = { x: string } end`},
		{"du_expected", `module type S = sig type d = | A | B of int end
module M : S = struct type d = int end`},
		{"du_arity_mismatch", `module type S = sig type d<'a> = | A of 'a end
module M : S = struct type d = | A of int end`},
		{"du_ctor_count_mismatch", `module type S = sig type d = | A | B end
module M : S = struct type d = | A end`},
		{"du_missing_ctor", `module type S = sig type d = | A | B end
module M : S = struct type d = | A | C end`},
		{"du_expected_payload", `module type S = sig type d = | A of int end
module M : S = struct type d = | A end`},
		{"du_expected_nullary", `module type S = sig type d = | A end
module M : S = struct type d = | A of int end`},
		{"du_payload_mismatch", `module type S = sig type d = | A of int end
module M : S = struct type d = | A of string end`},
		{"val_missing", `module type S = sig val x : int end
module M : S = struct let y = 1 end`},
		{"val_mutable_mismatch", `module type S = sig val mutable x : int end
module M : S = struct let x = 1 end`},
		{"val_type_mismatch", `module type S = sig val x : int end
module M : S = struct let x = "no" end`},
		{"module_body_err_with_sig", `module type S = sig val x : int end
module M : S = struct let x = 1 + "bad" end`},
		{"sealed_alias_mismatch", `module Src = struct let x = "hi" end
module type S = sig val x : int end
module Bad : S = Src`},
		// verifyArgModuleSignature errors
		{"arg_missing_type", `module type S = sig type t end
module F = functor (X : S) -> struct let k = 1 end
module A = struct let y = 1 end
module R = F(A)`},
		{"arg_alias_arity", `module type S = sig type t<'a> = 'a list end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type t = int list end
module R = F(A)`},
		{"arg_alias_mismatch", `module type S = sig type t = int end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type t = string end
module R = F(A)`},
		{"arg_rec_expected", `module type S = sig type r = { x: int } end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type r = int end
module R = F(A)`},
		{"arg_rec_arity", `module type S = sig type r<'a> = { x: 'a } end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type r = { x: int } end
module R = F(A)`},
		{"arg_rec_field_count", `module type S = sig type r = { x: int; y: int } end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type r = { x: int } end
module R = F(A)`},
		{"arg_rec_missing_field", `module type S = sig type r = { x: int } end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type r = { z: int } end
module R = F(A)`},
		{"arg_rec_mut_mismatch", `module type S = sig type r = { mutable x: int } end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type r = { x: int } end
module R = F(A)`},
		{"arg_rec_field_type", `module type S = sig type r = { x: int } end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type r = { x: string } end
module R = F(A)`},
		{"arg_du_expected", `module type S = sig type d = | A end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type d = int end
module R = F(A)`},
		{"arg_du_arity", `module type S = sig type d<'a> = | A of 'a end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type d = | A of int end
module R = F(A)`},
		{"arg_du_ctor_count", `module type S = sig type d = | A | B end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type d = | A end
module R = F(A)`},
		{"arg_du_missing_ctor", `module type S = sig type d = | A | B end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type d = | A | C end
module R = F(A)`},
		{"arg_du_expected_payload", `module type S = sig type d = | A of int end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type d = | A end
module R = F(A)`},
		{"arg_du_expected_nullary", `module type S = sig type d = | A end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type d = | A of int end
module R = F(A)`},
		{"arg_du_payload_mismatch", `module type S = sig type d = | A of int end
module F = functor (X : S) -> struct let k = 1 end
module A = struct type d = | A of string end
module R = F(A)`},
		// Functor body error rollback with & without output signature
		{"functor_body_err_no_sig", `module type S = sig type t val x : t end
module A = struct type t = int let x = 1 end
module F = functor (X : S) -> struct let bad = X.x + "no" end
module R = F(A)`},
		{"functor_body_err_with_sig", `module type S = sig type t val x : t end
module type OUT = sig val y : int end
module A = struct type t = int let x = 1 end
module F = functor (X : S) -> struct let y = 1 + "no" end
module R : OUT = F(A)`},
	}

	for _, tc := range errCases {
		wp12ExpectErr(t, tc.name, tc.src)
	}

	// Test legacy sig.Values path in validateAndSealModule
	t.Run("legacy_sig_Values", func(t *testing.T) {
		t.Parallel()
		p, root, err := parser.ParseSource([]byte(`module M : LEG = struct let mutable v = 1 end`), nil)
		if err != nil {
			t.Fatalf("parse: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		chk.Functors.RegisterSignature(ModuleSig{
			Name:   p.Arena.Strings.InternString("LEG"),
			Values: map[token.StringID]TypeID{p.Arena.Strings.InternString("v"): TypeInt},
		})
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("expected legacy sig.Values pass, got %v", err)
		}

		// Legacy sig.Values missing & type mismatch
		p2, root2, _ := parser.ParseSource([]byte(`module M : LEG = struct let other = 1 end`), nil)
		chk2 := NewChecker(p2.Arena, nil)
		chk2.Functors.RegisterSignature(ModuleSig{
			Name:   p2.Arena.Strings.InternString("LEG"),
			Values: map[token.StringID]TypeID{p2.Arena.Strings.InternString("v"): TypeInt},
		})
		if _, err := chk2.Infer(root2); err == nil {
			t.Fatalf("expected missing member error")
		}

		p3, root3, _ := parser.ParseSource([]byte(`module M : LEG = struct let v = "bad" end`), nil)
		chk3 := NewChecker(p3.Arena, nil)
		chk3.Functors.RegisterSignature(ModuleSig{
			Name:   p3.Arena.Strings.InternString("LEG"),
			Values: map[token.StringID]TypeID{p3.Arena.Strings.InternString("v"): TypeInt},
		})
		if _, err := chk3.Infer(root3); err == nil {
			t.Fatalf("expected type mismatch error")
		}
	})
}

func TestWP12MutualTypesOOPProvidersCEAndLetErrors(t *testing.T) {
	t.Parallel()

	// Mutual types (valid generic inside module + error branches)
	wp12ExpectOK(t, "mutual_types_generic_in_module", `
module M = struct
    type tree<'a> = | Leaf of 'a | Node of forest<'a>
    and forest<'a> = { mutable items: tree<'a> list }
    and aliasTree<'a> = tree<'a>
    let mk x = Node { items = [Leaf x] }
end
M.mk 1
`)
	wp12ExpectErr(t, "mutual_record_unknown_field_type", `
type a = { x: NoSuchType }
and b = | B of a
`)
	wp12ExpectErr(t, "mutual_du_unknown_payload_type", `
type a = { x: int }
and b = | B of NoSuchType
`)
	wp12ExpectErr(t, "mutual_alias_error", `
type a = { x: int }
and b = b
`)

	// inferLet errors: mutual rec error, mutual rec non-value rhs, pattern let errors, single rec unify error
	wp12ExpectOK(t, "mutual_let_rec_with_in", `
let rec f x = if x <= 0 then 0 else g (x - 1)
and g x = if x <= 0 then 1 else f (x - 1) in
f 3
`)
	wp12ExpectErr(t, "mutual_let_rec_rhs_err", `
let rec f x = 1 + "bad"
and g x = f x
`)
	wp12ExpectErr(t, "mutual_let_rec_unify_err", `
let rec f x = (g x) + 1
and g x = "bad"
`)
	wp12ExpectErr(t, "mutual_let_rec_in_err", `
let rec f x = g x
and g x = f x in
1 + "bad"
`)
	wp12ExpectErr(t, "pattern_let_rhs_err", `let (a, b) = 1 + "bad"`)
	wp12ExpectErr(t, "pattern_let_bind_err", `let (a, b) = 42`)
	wp12ExpectErr(t, "pattern_let_in_err", `let (a, b) = (1, 2) in a + "bad"`)
	wp12ExpectErr(t, "single_let_rec_occurs_err", `let rec f = fn x -> f`)

	// OOP: interface, class, objExpr, typeExt errors + valid branches
	wp12ExpectOK(t, "oop_and_ext_valid", `
module OopMod = struct
    type IBox =
        abstract Get : unit -> int
    type OptClass(?x: int) =
        val mutable v : int
        abstract Tag : unit -> string
        member this.Get () = match x with | Some n -> n + v | None -> v
    type UnannotOpt(?y) =
        member this.Y () = y
end
type MyAlias = int
type MyAlias with
    member x.PlusTen () = x + 10
type System.Double with
    member x.TimesTwo () = x * 2.0
type System.Boolean with
    member b.Not () = not b
type unit with
    member u.UnitOk () = 1
(1.PlusTen (), (2.0).TimesTwo (), true.Not (), ().UnitOk ())
`)
	wp12ExpectErr(t, "iface_bad_member_type", `type I = abstract Foo : NoSuchType`)
	wp12ExpectErr(t, "class_bad_param_annot", `type C(x: NoSuchType) = member this.F () = 1`)
	wp12ExpectErr(t, "class_bad_inherit_err", `type C(x: int) =
    inherit (1 + "bad")
    member this.F () = 1`)
	wp12ExpectErr(t, "class_bad_val_type", `type C(x: int) =
    val f : NoSuchType
    member this.F () = 1`)
	wp12ExpectErr(t, "class_bad_abstract_type", `type C(x: int) =
    abstract F : NoSuchType`)
	wp12ExpectErr(t, "class_bad_member_body", `type C(x: int) =
    member this.F () = 1 + "bad"`)
	wp12ExpectErr(t, "objexpr_unknown_iface", `{ new NoIface with member _.F () = 1 }`)
	wp12ExpectErr(t, "objexpr_bad_member_body", `type I = abstract F : unit -> int
{ new I with member _.F () = 1 + "bad" }`)
	wp12ExpectErr(t, "objexpr_missing_member", `type I = abstract F : unit -> int
{ new I with member _.G () = 1 }`)
	wp12ExpectErr(t, "objexpr_member_mismatch", `type I = abstract F : unit -> int
{ new I with member _.F () = "nope" }`)
	wp12ExpectErr(t, "typeext_unknown_target", `type NoType with
    member x.F () = 1`)
	wp12ExpectErr(t, "typeext_bad_body", `type int with
    member x.F () = x + "bad"`)

	// Computation expression builder errors & containsSeqYield branches
	wp12ExpectErr(t, "ce_unknown_builder", `noBuilder { return 1 }`)
	wp12ExpectErr(t, "ce_record_missing_method", `let b = { Return = fn x -> x }
b {
    let! x = 1
    return x
}`)
	wp12ExpectErr(t, "ce_non_builder_type", `let b = 42
b { return 1 }`)
	wp12ExpectErr(t, "ce_numeric_var_builder", `fn b ->
    let _ = b + 1 in
    b { return 1 }`)
	wp12ExpectErr(t, "ce_module_missing_method", `module EmptyB = struct let x = 1 end
EmptyB { return 1 }`)
	wp12ExpectOK(t, "ce_poly_var_builder", `fn b -> b {
    let! x = 1
    return x
}`)
	wp12ExpectOK(t, "seq_yield_all_constructs", `
let s = seq {
    let (a, _) = (1, 2)
    if a > 0 then
        yield a
    else
        yield 0
    for i = 0 to 1 do
        yield i
    for j in [1] do
        yield! seq { yield j }
    while false do
        yield 2
    match a with
    | 1 -> yield 3
    | _ -> yield 4
    try
        yield 5
    with
    | _ -> yield 6
    try
        yield 7
    finally
        ()
}
s
`)

	// resolveProviderPath & mergeJSONTypes & inferJSONValueType direct tests
	t.Run("provider_paths_and_json_merging", func(t *testing.T) {
		t.Parallel()
		st := token.NewStringTable(256, 32)
		chk := NewChecker(ast.NewArena(16, 16, st), nil)

		if _, err := chk.resolveProviderPath(""); err == nil {
			t.Fatalf("expected error for empty path")
		}
		if _, err := chk.resolveProviderPath("a\x00b"); err == nil {
			t.Fatalf("expected error for NUL byte path")
		}
		if _, err := chk.resolveProviderPath("/etc/passwd"); err == nil {
			t.Fatalf("expected error for absolute path")
		}
		if _, err := chk.resolveProviderPath("../escape.json"); err == nil {
			t.Fatalf("expected error for escaping path with empty BaseDir")
		}
		chk.BaseDir = t.TempDir()
		if _, err := chk.resolveProviderPath("../escape.json"); err == nil {
			t.Fatalf("expected error for escaping path with BaseDir")
		}
		if got, err := chk.resolveProviderPath("data.json"); err != nil || !strings.HasSuffix(got, "data.json") {
			t.Fatalf("expected valid relative path, got %q %v", got, err)
		}
		chk.AllowExternalProviderPaths = true
		if got, err := chk.resolveProviderPath("sub/file.json"); err != nil || !strings.HasSuffix(got, "file.json") {
			t.Fatalf("expected external relative path, got %q %v", got, err)
		}
		if got, err := chk.resolveProviderPath("/tmp/file.json"); err != nil || got != "/tmp/file.json" {
			t.Fatalf("expected external abs path, got %q %v", got, err)
		}

		// mergeJSONTypes all branches
		optInt := chk.Types.Add(TypeNode{Kind: TyOption, Left: uint32(TypeInt)})
		optFloat := chk.Types.Add(TypeNode{Kind: TyOption, Left: uint32(TypeFloat)})
		fv := chk.Types.FreshVar()
		listInt := chk.Types.Add(TypeNode{Kind: TyList, Left: uint32(TypeInt)})
		listFloat := chk.Types.Add(TypeNode{Kind: TyList, Left: uint32(TypeFloat)})

		if chk.mergeJSONTypes(TypeInt, TypeInt) != TypeInt {
			t.Fatalf("merge identical failed")
		}
		if chk.Types.Nodes[chk.mergeJSONTypes(optInt, optFloat)].Kind != TyOption {
			t.Fatalf("merge opt+opt failed")
		}
		if chk.Types.Nodes[chk.mergeJSONTypes(optInt, TypeFloat)].Kind != TyOption {
			t.Fatalf("merge opt+concrete failed")
		}
		if chk.Types.Nodes[chk.mergeJSONTypes(TypeFloat, optInt)].Kind != TyOption {
			t.Fatalf("merge concrete+opt failed")
		}
		if chk.mergeJSONTypes(fv, TypeString) != TypeString || chk.mergeJSONTypes(TypeString, fv) != TypeString {
			t.Fatalf("merge var failed")
		}
		if chk.mergeJSONTypes(TypeInt, TypeFloat) != TypeFloat || chk.mergeJSONTypes(TypeFloat, TypeInt) != TypeFloat {
			t.Fatalf("merge int+float failed")
		}
		if chk.Types.Nodes[chk.mergeJSONTypes(listInt, listFloat)].Kind != TyList {
			t.Fatalf("merge list+list failed")
		}
		if chk.Types.Nodes[chk.mergeJSONTypes(TypeBool, TypeString)].Kind != TyVar {
			t.Fatalf("merge incompatible should return fresh var")
		}

		// inferJSONValueType edge cases: float64, empty slice, objects+nil slice, mixed slice, unknown go type
		_ = chk.inferJSONValueType("f", float64(1.5))
		_ = chk.inferJSONValueType("jn", json.Number("3.14"))
		_ = chk.inferJSONValueType("empty", []any{})
		_ = chk.inferJSONValueType("objs", []any{nil, map[string]any{"a": json.Number("1")}})
		_ = chk.inferJSONValueType("mixed", []any{json.Number("1"), float64(2.5), nil})
		_ = chk.inferJSONValueType("other", struct{}{})
	})
}

func TestWP12InferEdgeBranches(t *testing.T) {
	t.Parallel()

	// 1. First-class Some/Ok/Error constructors, yield! on list/array/var in seq,
	//    formatted interpolation with measure/decimal/padding/percent specs.
	wp12ExpectOK(t, "first_class_ctors_yield_interp", `
[<Measure>] type m
let fSome = Some
let fOk = Ok
let fErr = Error
let s = seq {
    yield! [1; 2]
    yield! [|3; 4|]
    yield 5
}
let dist = 12.5<m>
let strs = (
    $"a={dist:0.00}",
    $"b={42:0000}",
    $"c={dist:.2f}",
    $"d={dist:f2}",
    $"e={42:x4}",
    $"f={42:%d}"
)
(fSome 1, fOk 2, fErr "e", s, strs)
`)

	// 2. Mutation errors (immutable module binding, abstract type field, immutable record field, invalid target, type mismatch)
	wp12ExpectErr(t, "mutate_immutable_mod_binding", `
module M = struct let x = 1 end
M.x <- 2
`)
	wp12ExpectErr(t, "mutate_abstract_field", `
module type S = sig type t val v : t end
module M : S = struct type t = { mutable x: int } let v = { x = 1 } end
M.v.x <- 2
`)
	wp12ExpectErr(t, "mutate_immutable_record_field", `
type R = { x: int }
let r = { x = 1 }
r.x <- 2
`)
	wp12ExpectErr(t, "mutate_invalid_target", `
let mutable x = 1
(x + 1) <- 2
`)
	wp12ExpectErr(t, "mutate_type_mismatch", `
let mutable x = 1
x <- "bad"
`)

	// 3. yield / return outside CE, custom CE yield/yield! errors, seq yield! mismatch
	wp12ExpectErr(t, "yield_outside_seq_ce", `yield 1`)
	wp12ExpectErr(t, "return_outside_ce", `return 1`)
	wp12ExpectErr(t, "seq_yield_bang_elem_mismatch", `
seq {
    yield 1
    yield! ["bad"]
}`)
	wp12ExpectErr(t, "seq_yield_bang_non_seq", `
seq {
    yield 1
    yield! 42
}`)
	wp12ExpectErr(t, "ce_yield_type_mismatch", `
let b = { Yield = fn (x: int) -> x; YieldFrom = fn (x: int) -> x }
b { yield "bad" }
`)
	wp12ExpectErr(t, "ce_yield_bang_type_mismatch", `
let b = { Yield = fn (x: int) -> x; YieldFrom = fn (x: int) -> x }
b { yield! "bad" }
`)

	// 4. OR-pattern match arms (valid with guard, missing var, extra var, type mismatch, bad guard, bad body)
	wp12ExpectOK(t, "or_pattern_with_guard", `
type E = | A of int | B of int
let f e =
    match e with
    | A x | B x when x > 0 -> x
    | _ -> 0
f (A 1)
`)
	wp12ExpectErr(t, "or_pattern_missing_var", `
type E = | A of int | B
match A 1 with
| A x | B -> x
`)
	wp12ExpectErr(t, "or_pattern_extra_var", `
type E = | A | B of int
match A with
| A | B x -> 1
`)
	wp12ExpectErr(t, "or_pattern_var_type_mismatch", `
type E = | A of int | B of string
match A 1 with
| A x | B x -> 1
`)
	wp12ExpectErr(t, "or_pattern_guard_non_bool", `
type E = | A of int | B of int
match A 1 with
| A x | B x when x -> x
| _ -> 0
`)
	wp12ExpectErr(t, "or_pattern_guard_err", `
type E = | A of int | B of int
match A 1 with
| A x | B x when x + "bad" -> x
| _ -> 0
`)
	wp12ExpectErr(t, "or_pattern_body_err", `
type E = | A of int | B of int
match A 1 with
| A x | B x -> x + "bad"
`)
	wp12ExpectErr(t, "or_pattern_body_mismatch", `
type E = | A of int | B of int | C
match A 1 with
| C -> "str"
| A x | B x -> x
`)

	// 5. Interpolation format spec errors
	wp12ExpectErr(t, "interp_bad_percent", `$"x={1:%}"`)
	wp12ExpectErr(t, "interp_bad_decimal_on_str", `$"x={"hi":0.00}"`)
	wp12ExpectErr(t, "interp_bad_pad_on_str", `$"x={"hi":0000}"`)
	wp12ExpectErr(t, "interp_bad_dotf_on_str", `$"x={"hi":.2f}"`)
	wp12ExpectErr(t, "interp_bad_f_on_str", `$"x={"hi":f2}"`)
	wp12ExpectErr(t, "interp_bad_d_on_str", `$"x={"hi":d}"`)
	wp12ExpectErr(t, "interp_invalid_spec", `$"x={1:zzz}"`)

	// 6. Infer with source attached (covers Infer error formatting path)
	src := []byte("let x = 1 + \"bad\"\n")
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	chk.AttachSource(src, p.Arena.Tokens)
	if _, err := chk.Infer(root); err == nil || !strings.Contains(err.Error(), "--> line 1") {
		t.Fatalf("expected formatted error with source line, got %v", err)
	}

	// 7. Exhaustiveness (isLetPatternTotal, mergeAndMPat, active pattern groups) & builtinTypeCtorArity & measure subst
	wp12ExpectOK(t, "exhaustive_and_let_patterns_and_measure_subst", `
[<Measure>] type kg
[<Measure>] type m

type SingleDU = | Only of int
type MultiDU = | M1 of int | M2 of string
type PairRec = { a: int; b: string }

let checkLets (s: SingleDU) (r: PairRec) (mu: MultiDU) (xs: int list) =
    let (Only v) = s in
    let ({ a = ra; b = rb } as whole) = r in
    let (x1 & x2) = (v, ra) in
    let (M1 mv) = mu in
    let [h1; h2] = xs in
    (whole, x1, x2, mv, h1, h2, rb)

let (|Even|Odd|) n = if n % 2 == 0 then Even n else Odd n
let checkAndPat x y =
    match (x, y) with
    | (Even a & Even b, 1) -> a + b
    | (Odd a & _, _) -> a
    | _ -> 0

let polyMeas (x: float<'u>) (y: float<'u>) = (x + y, x * y, x / y)
let mRes = polyMeas 2.0<kg> 3.0<kg>
let mRes2 = polyMeas 4.0<m> 5.0<m>
(checkLets, checkAndPat, mRes, mRes2)
`)
	wp12ExpectErr(t, "builtin_type_ctor_arity_list", `let f (x: list<int, string>) = x`)
	wp12ExpectErr(t, "builtin_type_ctor_arity_result", `let f (x: Result<int>) = x`)
	wp12ExpectErr(t, "builtin_type_ctor_arity_option", `let f (x: option<int, int>) = x`)
	wp12ExpectErr(t, "builtin_type_ctor_arity_async", `let f (x: Async<int, int>) = x`)
	wp12ExpectErr(t, "builtin_type_ctor_arity_array", `let f (x: array<int, int>) = x`)
}
