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
