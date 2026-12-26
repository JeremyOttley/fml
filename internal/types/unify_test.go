package types

import (
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/token"
)

func TestUnify(t *testing.T) {
	t.Parallel()
	ta := NewTypeArena(512, nil)

	// Unify ('a -> int) with (bool -> 'b)
	a := ta.FreshVar()
	b := ta.FreshVar()
	fn1 := ta.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(TypeInt)})
	fn2 := ta.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeBool), Right: uint32(b)})

	if err := ta.Unify(fn1, fn2); err != nil {
		t.Fatalf("expected arrow unification to succeed, got: %v", err)
	}
	if ta.Find(a) != TypeBool {
		t.Fatalf("expected 'a == bool, got %s", ta.Format(a))
	}
	if ta.Find(b) != TypeInt {
		t.Fatalf("expected 'b == int, got %s", ta.Format(b))
	}

	// Verify Occurs Check rejects infinite cyclic type: 'c = 'c -> int
	c := ta.FreshVar()
	selfArrow := ta.Add(TypeNode{Kind: TyArrow, Left: uint32(c), Right: uint32(TypeInt)})
	if err := ta.Unify(c, selfArrow); err == nil {
		t.Fatalf("expected occurs check error on self-referential type a = a -> b")
	}

	// Verify incompatible concrete types fail
	if err := ta.Unify(TypeInt, TypeString); err == nil {
		t.Fatalf("expected error unifying int with string")
	}
}

func TestUnifyRowRecords(t *testing.T) {
	t.Parallel()
	st := token.NewStringTable(32, 32)
	ta := NewTypeArena(128, st)
	fA := st.InternString("a")
	fB := st.InternString("b")
	fC := st.InternString("c")

	makeClosedRow := func(fields map[token.StringID]TypeID) TypeID {
		id := ta.Add(TypeNode{Kind: TyRecord})
		ta.RowFields[id] = fields
		return id
	}

	t.Run("matching_closed_rows_unify_field_types", func(t *testing.T) {
		v := ta.FreshVar()
		r1 := makeClosedRow(map[token.StringID]TypeID{fA: TypeInt, fB: v})
		r2 := makeClosedRow(map[token.StringID]TypeID{fA: TypeInt, fB: TypeString})
		if err := ta.Unify(r1, r2); err != nil {
			t.Fatalf("expected matching closed row records to unify, got: %v", err)
		}
		if ta.Find(v) != TypeString {
			t.Fatalf("expected field b var to unify to string, got %s", ta.Format(v))
		}
	})

	t.Run("missing_field_in_rhs_fails", func(t *testing.T) {
		r1 := makeClosedRow(map[token.StringID]TypeID{fA: TypeInt, fB: TypeBool})
		r2 := makeClosedRow(map[token.StringID]TypeID{fA: TypeInt})
		err := ta.Unify(r1, r2)
		if err == nil || !strings.Contains(err.Error(), "missing field 'b'") {
			t.Fatalf("expected missing field 'b' error, got: %v", err)
		}
	})

	t.Run("unexpected_extra_field_in_rhs_fails", func(t *testing.T) {
		r1 := makeClosedRow(map[token.StringID]TypeID{fA: TypeInt})
		r2 := makeClosedRow(map[token.StringID]TypeID{fA: TypeInt, fC: TypeFloat})
		err := ta.Unify(r1, r2)
		if err == nil || !strings.Contains(err.Error(), "unexpected field 'c'") {
			t.Fatalf("expected unexpected field 'c' error, got: %v", err)
		}
	})
}

func TestUnifyRowPolyTyVarConstraintsAndCycles(t *testing.T) {
	t.Parallel()
	st := token.NewStringTable(32, 32)
	fX := st.InternString("X")
	fY := st.InternString("Y")
	fSelf := st.InternString("Self")

	t.Run("unconstrained_lhs_preserves_rhs_row_fields", func(t *testing.T) {
		ta := NewTypeArena(128, st)
		x := ta.FreshVar()
		y := ta.FreshVar()
		ta.SetRowField(y, fY, ta.FreshVar())

		if err := ta.Unify(x, y); err != nil {
			t.Fatalf("expected row var unification to succeed, got: %v", err)
		}
		if err := ta.Unify(x, TypeInt); err == nil {
			t.Fatalf("expected unifying row-constrained var with int to fail")
		}
	})

	t.Run("unconstrained_rhs_preserves_lhs_row_fields", func(t *testing.T) {
		ta := NewTypeArena(128, st)
		x := ta.FreshVar()
		y := ta.FreshVar()
		ta.SetRowField(x, fY, ta.FreshVar())

		if err := ta.Unify(x, y); err != nil {
			t.Fatalf("expected row var unification to succeed, got: %v", err)
		}
		if err := ta.Unify(y, TypeInt); err == nil {
			t.Fatalf("expected unifying row-constrained var with int to fail")
		}
	})

	t.Run("merges_both_sides_row_fields_and_mutability", func(t *testing.T) {
		ta := NewTypeArena(128, st)
		x := ta.FreshVar()
		y := ta.FreshVar()
		ta.SetRowField(x, fX, TypeInt)
		ta.SetRowField(y, fY, TypeString)
		ta.SetRowMutable(y, fY, true)

		if err := ta.Unify(x, y); err != nil {
			t.Fatalf("expected merge to succeed, got: %v", err)
		}

		// Record missing X must fail
		onlyY := ta.Add(TypeNode{Kind: TyRecord})
		ta.SetRowField(onlyY, fY, TypeString)
		ta.SetRowMutable(onlyY, fY, true)
		if err := ta.Unify(x, onlyY); err == nil {
			t.Fatalf("expected missing field X to fail")
		}

		// Record with immutable Y must fail
		immutBoth := ta.Add(TypeNode{Kind: TyRecord})
		ta.SetRowField(immutBoth, fX, TypeInt)
		ta.SetRowField(immutBoth, fY, TypeString)
		if err := ta.Unify(x, immutBoth); err == nil {
			t.Fatalf("expected immutable field Y to fail")
		}

		// Record with X: int and mutable Y: string must succeed
		mutBoth := ta.Add(TypeNode{Kind: TyRecord})
		ta.SetRowField(mutBoth, fX, TypeInt)
		ta.SetRowField(mutBoth, fY, TypeString)
		ta.SetRowMutable(mutBoth, fY, true)
		if err := ta.Unify(x, mutBoth); err != nil {
			t.Fatalf("expected matching mutable record to succeed, got: %v", err)
		}
	})

	t.Run("conflicting_shared_row_field_types_fail", func(t *testing.T) {
		ta := NewTypeArena(128, st)
		x := ta.FreshVar()
		y := ta.FreshVar()
		ta.SetRowField(x, fX, TypeInt)
		ta.SetRowField(y, fX, TypeString)
		if err := ta.Unify(x, y); err == nil {
			t.Fatalf("expected conflicting row field types to fail")
		}
	})

	t.Run("symmetric_occurs_check_rejects_row_self_cycle", func(t *testing.T) {
		ta := NewTypeArena(128, st)
		x := ta.FreshVar()
		y := ta.FreshVar()
		ta.SetRowField(x, fSelf, y)
		if err := ta.Unify(x, y); err == nil || !strings.Contains(err.Error(), "occurs check") {
			t.Fatalf("expected occurs check error unifying x:{Self:y} with y, got: %v", err)
		}

		ta2 := NewTypeArena(128, st)
		a := ta2.FreshVar()
		b := ta2.FreshVar()
		ta2.SetRowField(b, fSelf, a)
		if err := ta2.Unify(a, b); err == nil || !strings.Contains(err.Error(), "occurs check") {
			t.Fatalf("expected occurs check error unifying a with b:{Self:a}, got: %v", err)
		}

		ta3 := NewTypeArena(128, st)
		c := ta3.FreshVar()
		d := ta3.FreshVar()
		listD := ta3.Add(TypeNode{Kind: TyList, Left: uint32(d)})
		ta3.SetRowField(c, fSelf, listD)
		if err := ta3.Unify(c, d); err == nil || !strings.Contains(err.Error(), "occurs check") {
			t.Fatalf("expected occurs check error unifying c:{Self:d list} with d, got: %v", err)
		}
	})

	t.Run("visited_guard_terminates_on_cyclic_rows", func(t *testing.T) {
		ta := NewTypeArena(128, st)
		ta.Level = 3
		rec := ta.Add(TypeNode{Kind: TyRecord, Name: st.InternString("Node")})
		optRec := ta.Add(TypeNode{Kind: TyOption, Left: uint32(rec)})
		v := ta.FreshVar()
		ta.SetRowField(rec, fSelf, optRec)
		ta.SetRowField(rec, fX, v)

		ta.ClampLevel(rec, 1)
		if ta.Nodes[v].Left != 1 {
			t.Fatalf("expected ClampLevel to lower reachable var level to 1, got %d", ta.Nodes[v].Left)
		}
		if ta.OccursIn(ta.FreshVar(), rec) {
			t.Fatalf("unrelated var should not occur in cyclic record")
		}
		if !ta.OccursIn(v, rec) {
			t.Fatalf("expected v to occur in cyclic record")
		}
	})
}

func TestTypeFlagHasRowAndUnifyFastPaths(t *testing.T) {
	t.Parallel()
	st := token.NewStringTable(64, 64)
	fX := st.InternString("x")
	fY := st.InternString("y")

	t.Run("flag_lifecycle_on_set_merge_and_unify", func(t *testing.T) {
		ta := NewTypeArena(128, st)
		v1 := ta.FreshVar()
		v2 := ta.FreshVar()
		if ta.Nodes[v1].Flags&TypeFlagHasRow != 0 {
			t.Fatalf("fresh var must not have TypeFlagHasRow")
		}
		ta.SetRowMutable(v1, fX, false)
		if ta.Nodes[v1].Flags&TypeFlagHasRow != 0 {
			t.Fatalf("SetRowMutable(false) must not set TypeFlagHasRow")
		}
		ta.SetRowField(v1, fX, TypeInt)
		if ta.Nodes[v1].Flags&TypeFlagHasRow == 0 {
			t.Fatalf("SetRowField must set TypeFlagHasRow")
		}
		ta.SetRowMutable(v2, fY, true)
		if ta.Nodes[v2].Flags&TypeFlagHasRow == 0 {
			t.Fatalf("SetRowMutable(true) must set TypeFlagHasRow")
		}

		// Merge v1 and v2: root must keep TypeFlagHasRow, absorbed node must clear it.
		if err := ta.Unify(v1, v2); err != nil {
			t.Fatalf("unify row vars failed: %v", err)
		}
		root := ta.Find(v1)
		other := v1
		if root == v1 {
			other = v2
		}
		if ta.Nodes[root].Flags&TypeFlagHasRow == 0 {
			t.Fatalf("merged root must retain TypeFlagHasRow")
		}
		if ta.Nodes[other].Flags&TypeFlagHasRow != 0 {
			t.Fatalf("absorbed var must clear TypeFlagHasRow")
		}

		// Unify merged row var with concrete matching record: row var clears TypeFlagHasRow.
		rec := ta.Add(TypeNode{Kind: TyRecord})
		ta.SetRowField(rec, fX, TypeInt)
		ta.SetRowField(rec, fY, TypeString)
		ta.SetRowMutable(rec, fY, true)
		if err := ta.Unify(root, rec); err != nil {
			t.Fatalf("unify row var with matching record failed: %v", err)
		}
		if ta.Nodes[root].Flags&TypeFlagHasRow != 0 {
			t.Fatalf("resolved row var must clear TypeFlagHasRow")
		}
		if len(ta.RowFields[root]) != 0 || len(ta.RowMutable[root]) != 0 {
			t.Fatalf("resolved row var maps must be cleared")
		}
	})

	t.Run("plain_var_and_leaf_unify_skip_occurs_epoch_and_preserve_levels", func(t *testing.T) {
		ta := NewTypeArena(128, st)
		// Populate RowFields with an unrelated record (mirroring httpServerTy in NewChecker).
		dummyRec := ta.Add(TypeNode{Kind: TyRecord})
		ta.SetRowField(dummyRec, fX, TypeString)

		ta.Level = 5
		vHigh := ta.FreshVar()
		ta.Level = 2
		vLow := ta.FreshVar()
		epochBefore := ta.visitEpoch

		// Plain TyVar-to-TyVar must skip occursAndAdjustLevel and preserve minLevel.
		if err := ta.Unify(vHigh, vLow); err != nil {
			t.Fatalf("plain var unify failed: %v", err)
		}
		if ta.visitEpoch != epochBefore {
			t.Fatalf("expected plain var-var Unify to skip visitEpoch (before=%d, after=%d)", epochBefore, ta.visitEpoch)
		}
		if gotLvl := ta.Nodes[ta.Find(vHigh)].Left; gotLvl != 2 {
			t.Fatalf("expected minLevel=2 preserved, got %d", gotLvl)
		}

		// Plain TyVar-to-leaf primitives (both directions) must skip visitEpoch.
		vInt := ta.FreshVar()
		vStr := ta.FreshVar()
		if err := ta.Unify(vInt, TypeInt); err != nil {
			t.Fatalf("var->int unify failed: %v", err)
		}
		if err := ta.Unify(TypeString, vStr); err != nil {
			t.Fatalf("string->var unify failed: %v", err)
		}
		// Concrete measure with no measure vars (float<m>) must also skip visitEpoch.
		mSym := st.InternString("m")
		mID := ta.AddMeasure([]MeasureTerm{{Unit: mSym, Exp: 1}})
		floatM := ta.MakeMeasureType(TypeFloat, mID)
		vMeas := ta.FreshVar()
		if err := ta.Unify(vMeas, floatM); err != nil {
			t.Fatalf("var->float<m> unify failed: %v", err)
		}
		if ta.visitEpoch != epochBefore {
			t.Fatalf("expected leaf primitive/concrete-measure Unify to skip visitEpoch (before=%d, after=%d)", epochBefore, ta.visitEpoch)
		}

		// ClampLevel on leaf primitive and plain TyVar must also skip visitEpoch.
		ta.Level = 7
		vPlain := ta.FreshVar()
		ta.ClampLevel(TypeInt, 1)
		ta.ClampLevel(vPlain, 3)
		if ta.visitEpoch != epochBefore {
			t.Fatalf("expected ClampLevel fast path to skip visitEpoch")
		}
		if ta.Nodes[vPlain].Left != 3 {
			t.Fatalf("expected plain TyVar level clamped to 3, got %d", ta.Nodes[vPlain].Left)
		}

		// Measure WITH a measure variable must still run occursAndAdjustLevel and clamp the measure var level.
		ta.Level = 8
		mv := ta.FreshMeasureVar()
		mvMeas := ta.addMeasureExpr(nil, []MeasureVarTerm{{Var: mv, Exp: 1}})
		floatMV := ta.MakeMeasureType(TypeFloat, mvMeas)
		ta.Level = 2
		vOuter := ta.FreshVar()
		if err := ta.Unify(vOuter, floatMV); err != nil {
			t.Fatalf("var->float<'u> unify failed: %v", err)
		}
		if ta.Nodes[mv].Left != 2 {
			t.Fatalf("expected measure var level clamped to 2, got %d", ta.Nodes[mv].Left)
		}
		if ta.visitEpoch == epochBefore {
			t.Fatalf("expected var->float<'u> to run occursAndAdjustLevel")
		}
	})

	t.Run("row_var_level_clamping_and_generalize_instantiate_with_httpServerTy", func(t *testing.T) {
		arena := ast.NewArena(64, 64, st)
		chk := NewChecker(arena, nil)
		// Sanity: NewChecker pre-populates RowFields (httpServerTy).
		if len(chk.Types.RowFields) == 0 {
			t.Fatalf("expected NewChecker to pre-populate RowFields")
		}

		// Row-constrained var at level 2 whose field var is at level 4:
		// ClampLevel(rowVar, 1) must still descend into RowFields and clamp fieldVar to 1.
		chk.Types.Level = 2
		rv := chk.Types.FreshVar()
		chk.Types.Level = 4
		fv := chk.Types.FreshVar()
		chk.Types.SetRowField(rv, fX, fv)
		chk.Types.ClampLevel(rv, 1)
		if chk.Types.Nodes[fv].Left != 1 {
			t.Fatalf("expected field var inside row var clamped to 1, got %d", chk.Types.Nodes[fv].Left)
		}

		// Generalize + Instantiate of a row-polymorphic function still copies RowFields/RowMutable.
		chk.Types.Level = 2
		polyRow := chk.Types.FreshVar()
		polyField := chk.Types.FreshVar()
		chk.Types.SetRowField(polyRow, fX, polyField)
		chk.Types.SetRowMutable(polyRow, fX, true)
		fnTy := chk.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(polyRow), Right: uint32(polyField)})
		scheme := chk.GeneralizeAtLevel(fnTy, 1)
		if len(scheme.Vars) != 2 {
			t.Fatalf("expected 2 generalized vars (row + field), got %d", len(scheme.Vars))
		}
		inst := chk.Instantiate(scheme)
		instArg := chk.Types.Find(TypeID(chk.Types.Nodes[inst].Left))
		instRet := chk.Types.Find(TypeID(chk.Types.Nodes[inst].Right))
		if chk.Types.Nodes[instArg].Flags&TypeFlagHasRow == 0 {
			t.Fatalf("instantiated row var must have TypeFlagHasRow")
		}
		if chk.Types.RowFields[instArg][fX] != instRet {
			t.Fatalf("instantiated row field type must match return var")
		}
		if !chk.Types.IsRowMutable(instArg, fX) {
			t.Fatalf("instantiated row var must preserve mutability")
		}
	})
}

func BenchmarkUnifyM2F03M2F04(b *testing.B) {
	b.Run("VarToPrimitive_WithHttpRows", func(b *testing.B) {
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		ta := chk.Types
		baseNodes := len(ta.Nodes)

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			v := ta.FreshVar()
			if err := ta.Unify(v, TypeInt); err != nil {
				b.Fatal(err)
			}
			ta.Nodes = ta.Nodes[:baseNodes]
		}
	})

	b.Run("VarToVarPlain_WithHttpRows", func(b *testing.B) {
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		ta := chk.Types
		baseNodes := len(ta.Nodes)

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			ta.Level = 3
			v1 := ta.FreshVar()
			ta.Level = 1
			v2 := ta.FreshVar()
			if err := ta.Unify(v1, v2); err != nil {
				b.Fatal(err)
			}
			ta.Nodes = ta.Nodes[:baseNodes]
		}
	})

	b.Run("InstantiateNonRowScheme_WithHttpRows", func(b *testing.B) {
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		tv1 := chk.Types.FreshVar()
		tv2 := chk.Types.FreshVar()
		arr1 := chk.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(tv1), Right: uint32(tv2)})
		arr2 := chk.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(tv2), Right: uint32(tv1)})
		body := chk.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(arr1), Right: uint32(arr2)})
		scheme := TypeScheme{Vars: []TypeID{tv1, tv2}, Body: body}
		baseNodes := len(chk.Types.Nodes)

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			_ = chk.Instantiate(scheme)
			chk.Types.Nodes = chk.Types.Nodes[:baseNodes]
		}
	})
}
