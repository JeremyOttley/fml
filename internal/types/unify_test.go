package types

import (
	"strings"
	"testing"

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
