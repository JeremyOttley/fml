package types

import (
	"testing"

	"fml/internal/parser"
	"fml/internal/token"
)

func TestExhaustiveAndFunctors(t *testing.T) {
	// 1. Non-exhaustive Option match (missing None) must fail
	nonExOpt := []byte(`
let unwrap x =
    match x with
    | Some v -> v
`)
	p1, r1, err := parser.ParseSource(nonExOpt, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c1 := NewChecker(p1.Arena, nil)
	if _, err := c1.Infer(r1); err == nil {
		t.Fatalf("expected non-exhaustive Option match error when None is missing")
	}

	// 2. Non-exhaustive ADT match (missing Rect) must fail
	nonExADT := []byte(`
type Shape = Circle of float | Rect of float * float
let area s =
    match s with
    | Circle r -> r * r
`)
	p2, r2, err := parser.ParseSource(nonExADT, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c2 := NewChecker(p2.Arena, nil)
	if _, err := c2.Infer(r2); err == nil {
		t.Fatalf("expected non-exhaustive ADT match error when Rect is missing")
	}

	// 3. Complete ADT match and SML Parametric Module Functor instantiation
	validSrc := []byte(`
type Shape = Circle of float | Rect of float * float
let area s =
    match s with
    | Circle r -> r * r
    | Rect p -> 0.0

module IntOrd =
    let compare a b = if a == b then 0 else 1

module MakeMap (Ord: COMPARABLE) =
    let check x y = Ord.compare x y

module IntMap = MakeMap(IntOrd)
`)
	p3, r3, err := parser.ParseSource(validSrc, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c3 := NewChecker(p3.Arena, nil)
	// Register COMPARABLE signature requiring `compare : 'a -> 'a -> int`
	tv := c3.Types.FreshVar()
	cmpTy := c3.Types.Add(TypeNode{
		Kind:  TyArrow,
		Left:  uint32(tv),
		Right: uint32(c3.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(tv), Right: uint32(TypeInt)})),
	})
	c3.Functors.RegisterSignature(ModuleSig{
		Name: c3.AST.Strings.InternString("COMPARABLE"),
		Values: map[token.StringID]TypeID{
			c3.AST.Strings.InternString("compare"): cmpTy,
		},
	})

	if _, err := c3.Infer(r3); err != nil {
		t.Fatalf("expected exhaustive ADT match and functor instantiation to pass, got: %v", err)
	}

	// 4. Nested non-total tuple pattern `(1, x)` without catch-all must fail exhaustiveness
	nonTotalTuple := []byte(`
let badPair p =
    match p with
    | (1, x) -> x
`)
	p4, r4, err := parser.ParseSource(nonTotalTuple, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c4 := NewChecker(p4.Arena, nil)
	if _, err := c4.Infer(r4); err == nil {
		t.Fatalf("expected non-exhaustive error for tuple pattern with constant element (1, x)")
	}

	// 5. Partial Active Pattern without catch-all `_` must fail exhaustiveness
	nonExPartial := []byte(`
let (|Positive|_|) n = if n > 0 then Some n else None
let check x =
    match x with
    | Positive v -> v
`)
	p5, r5, err := parser.ParseSource(nonExPartial, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c5 := NewChecker(p5.Arena, nil)
	if _, err := c5.Infer(r5); err == nil {
		t.Fatalf("expected non-exhaustive error when matching partial active pattern without fallback")
	}

	// 6. Active Pattern domain type mismatch (matching string against int active pattern) must fail
	badActiveDomain := []byte(`
let (|Even|Odd|) n = if n % 2 == 0 then Even else Odd
let bad =
    match "not_an_int" with
    | Even -> 1
    | Odd -> 0
`)
	p6, r6, err := parser.ParseSource(badActiveDomain, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c6 := NewChecker(p6.Arena, nil)
	if _, err := c6.Infer(r6); err == nil {
		t.Fatalf("expected type error when matching string against int active pattern")
	}

	// 7. `as` pattern over exhaustive Option arms must pass exhaustiveness
	asOpt := []byte(`
let inspect o =
    match o with
    | Some v as whole -> v
    | None as empty -> 0
`)
	p7, r7, err := parser.ParseSource(asOpt, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c7 := NewChecker(p7.Arena, nil)
	if _, err := c7.Infer(r7); err != nil {
		t.Fatalf("expected exhaustive Option match with `as` patterns to pass, got: %v", err)
	}

	// 8. `&` AND pattern over total tuple patterns must pass exhaustiveness
	andTuple := []byte(`
let sumBoth p =
    match p with
    | (x, _) & (_, y) -> x + y
`)
	p8, r8, err := parser.ParseSource(andTuple, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c8 := NewChecker(p8.Arena, nil)
	if _, err := c8.Infer(r8); err != nil {
		t.Fatalf("expected exhaustive `&` tuple pattern to pass, got: %v", err)
	}

	// 9. Negative number pattern without wildcard must still fail exhaustiveness
	negNonEx := []byte(`
let badNeg n =
    match n with
    | -1 -> 1
    | 0 -> 0
`)
	p9, r9, err := parser.ParseSource(negNonEx, nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c9 := NewChecker(p9.Arena, nil)
	if _, err := c9.Infer(r9); err == nil {
		t.Fatalf("expected non-exhaustive error for negative int match without wildcard")
	}
}
