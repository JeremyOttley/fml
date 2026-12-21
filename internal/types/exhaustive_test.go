package types

import (
	"strings"
	"testing"

	"fml/internal/ast"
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

func TestExhaustiveTuplesAndRedundantArms(t *testing.T) {
	t.Parallel()
	validCases := []struct {
		name string
		src  string
	}{
		{
			name: "bool_pair_all_4_cases",
			src: `
let xor a b =
    match (a, b) with
    | (true, true) -> false
    | (true, false) -> true
    | (false, true) -> true
    | (false, false) -> false
`,
		},
		{
			name: "option_pair_all_4_cases",
			src: `
let mergeOpt a b =
    match (a, b) with
    | (Some x, Some y) -> x + y
    | (Some x, None) -> x
    | (None, Some y) -> y
    | (None, None) -> 0
`,
		},
		{
			name: "nested_option_of_bool",
			src: `
let optBool o =
    match o with
    | Some true -> 1
    | Some false -> 2
    | None -> 0
`,
		},
		{
			name: "record_of_bool_fields",
			src: `
type Switch = { On: bool }
let checkSwitch (s: Switch) =
    match s with
    | { On = true } -> 1
    | { On = false } -> 0
`,
		},
		{
			name: "list_nil_singleton_and_two_plus",
			src: `
let classify xs =
    match xs with
    | [] -> 0
    | [_] -> 1
    | _ :: _ :: _ -> 2
`,
		},
		{
			name: "guarded_arm_before_unguarded_same_ctor",
			src: `
let absOpt o =
    match o with
    | Some x when x > 0 -> x
    | Some x -> 0 - x
    | None -> 0
`,
		},
	}

	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("expected exhaustive/valid match, got: %v", err)
			}
		})
	}

	invalidCases := []struct {
		name    string
		src     string
		wantSub string
	}{
		{
			name: "bool_pair_missing_one_case",
			src: `
let bad a b =
    match (a, b) with
    | (true, true) -> 1
    | (true, false) -> 2
    | (false, false) -> 3
`,
			wantSub: "non-exhaustive",
		},
		{
			name: "option_pair_missing_none_some",
			src: `
let bad a b =
    match (a, b) with
    | (Some x, Some y) -> x + y
    | (Some x, None) -> x
    | (None, None) -> 0
`,
			wantSub: "non-exhaustive",
		},
		{
			name: "redundant_non_catchall_option_arm",
			src: `
let dup o =
    match o with
    | Some x -> x
    | Some y -> y + 1
    | None -> 0
`,
			wantSub: "redundant pattern match arm at index 1",
		},
		{
			name: "redundant_nested_tuple_arm",
			src: `
let dupTuple a b =
    match (a, b) with
    | (true, _) -> 1
    | (true, false) -> 2
    | (false, _) -> 3
`,
			wantSub: "redundant pattern match arm at index 1",
		},
		{
			name: "redundant_duplicate_literal_arm",
			src: `
let dupLit n =
    match n with
    | 1 -> "one"
    | 1 -> "still one"
    | _ -> "other"
`,
			wantSub: "redundant pattern match arm at index 1",
		},
		{
			name: "redundant_guarded_arm_after_unguarded",
			src: `
let dupGuard o =
    match o with
    | Some x -> x
    | Some x when x > 0 -> x + 1
    | None -> 0
`,
			wantSub: "redundant pattern match arm at index 1",
		},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected error containing %q, got nil", tc.wantSub)
			} else if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("expected error containing %q, got: %v", tc.wantSub, err)
			}
		})
	}
}

func TestExhaustiveFlatFastPathAndBailout(t *testing.T) {
	validCases := []struct {
		name string
		src  string
	}{
		{
			name: "bool_both_ctors",
			src: `
let f b =
    match b with
    | true -> 1
    | false -> 0
`,
		},
		{
			name: "bool_guarded_then_both_ctors",
			src: `
let f b =
    match b with
    | true when b -> 1
    | true -> 2
    | false -> 3
`,
		},
		{
			name: "bool_as_pattern",
			src: `
let f b =
    match b with
    | true as t -> t
    | false as fl -> fl
`,
		},
		{
			name: "option_flat_some_none",
			src: `
let f o =
    match o with
    | Some x -> x
    | None -> 0
`,
		},
		{
			name: "option_guarded_then_wildcard",
			src: `
let f o =
    match o with
    | Some x when x > 0 -> x
    | _ -> 0
`,
		},
		{
			name: "result_flat_ok_error",
			src: `
let f r =
    match r with
    | Ok v -> v
    | Error _ -> 0
`,
		},
		{
			name: "result_guarded_then_ok_error",
			src: `
let f r =
    match r with
    | Ok v when v > 10 -> v
    | Ok v -> v + 1
    | Error e -> String.length e
`,
		},
		{
			name: "list_flat_nil_cons",
			src: `
let f xs =
    match xs with
    | [] -> 0
    | h :: _ -> h
`,
		},
		{
			name: "list_guarded_cons_then_cons_nil",
			src: `
let f xs =
    match xs with
    | h :: t when h > 0 -> h
    | h :: t -> 0 - h
    | [] -> 0
`,
		},
		{
			name: "bailout_nested_result_bool_payload",
			src: `
let f r =
    match r with
    | Ok true -> 1
    | Ok false -> 2
    | Error _ -> 0
`,
		},
		{
			name: "bailout_active_pattern_on_bool",
			src: `
let (|Yes|No|) b = if b then Yes else No
let f b =
    match b with
    | Yes -> 1
    | No -> 0
`,
		},
	}

	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("expected valid match, got: %v", err)
			}
		})
	}

	invalidCases := []struct {
		name    string
		src     string
		wantSub string
	}{
		{
			name: "bool_missing_false",
			src: `
let f b =
    match b with
    | true -> 1
`,
			wantSub: "non-exhaustive boolean match: must cover both true and false",
		},
		{
			name: "bool_guarded_only_not_exhaustive",
			src: `
let f b =
    match b with
    | true -> 1
    | false when b -> 0
`,
			wantSub: "non-exhaustive boolean match: must cover both true and false",
		},
		{
			name: "bool_redundant_duplicate",
			src: `
let f b =
    match b with
    | true -> 1
    | true -> 2
    | false -> 0
`,
			wantSub: "redundant pattern match arm at index 1",
		},
		{
			name: "bool_redundant_wildcard_after_both",
			src: `
let f b =
    match b with
    | true -> 1
    | false -> 0
    | _ -> 2
`,
			wantSub: "redundant pattern match arm at index 2",
		},
		{
			name: "option_missing_none",
			src: `
let f o =
    match o with
    | Some x -> x
`,
			wantSub: "non-exhaustive option match: missing Some or None case",
		},
		{
			name: "option_redundant_after_wildcard",
			src: `
let f o =
    match o with
    | _ -> 0
    | None -> 1
`,
			wantSub: "redundant pattern match arm at index 1",
		},
		{
			name: "result_missing_error",
			src: `
let f r =
    match r with
    | Ok x -> x
`,
			wantSub: "non-exhaustive Result match: missing Ok or Error case",
		},
		{
			name: "result_redundant_guarded_after_unguarded",
			src: `
let f r =
    match r with
    | Ok x -> x
    | Ok x when x > 0 -> x + 1
    | Error _ -> 0
`,
			wantSub: "redundant pattern match arm at index 1",
		},
		{
			name: "list_missing_cons",
			src: `
let f xs =
    match xs with
    | [] -> 0
`,
			wantSub: "non-exhaustive list match: missing [] or h :: t case",
		},
		{
			name: "list_redundant_cons_duplicate",
			src: `
let f xs =
    match xs with
    | [] -> 0
    | h :: t -> h
    | a :: b -> a + 1
`,
			wantSub: "redundant pattern match arm at index 2",
		},
		{
			name: "bailout_nested_option_missing_some_false",
			src: `
let f o =
    match o with
    | Some true -> 1
    | None -> 0
`,
			wantSub: "non-exhaustive option match",
		},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected error containing %q, got nil", tc.wantSub)
			} else if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("expected error containing %q, got: %v", tc.wantSub, err)
			}
		})
	}
}

func findFirstMatchNode(arena *ast.Arena) ast.NodeID {
	for i := 1; i < len(arena.Nodes); i++ {
		if arena.Nodes[i].Kind == ast.KindMatch {
			return ast.NodeID(i)
		}
	}
	return ast.NoNode
}

func BenchmarkCheckExhaustiveFlat(b *testing.B) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "bool",
			src: `
let f (x: bool) =
    match x with
    | true -> 1
    | false -> 0
`,
		},
		{
			name: "option",
			src: `
let f (x: int option) =
    match x with
    | Some v -> v
    | None -> 0
`,
		},
		{
			name: "result",
			src: `
let f (x: Result<int, string>) =
    match x with
    | Ok v -> v
    | Error _ -> 0
`,
		},
		{
			name: "list",
			src: `
let f (xs: int list) =
    match xs with
    | [] -> 0
    | h :: _ -> h
`,
		},
	}

	for _, tc := range cases {
		b.Run(tc.name, func(b *testing.B) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				b.Fatal(err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				b.Fatal(err)
			}
			matchID := findFirstMatchNode(p.Arena)
			if matchID == ast.NoNode {
				b.Fatalf("match node not found")
			}
			scrutID := ast.NodeID(p.Arena.Get(matchID).Left)
			scrutTy := chk.NodeTypes[scrutID]

			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				if err := chk.CheckExhaustive(matchID, scrutTy); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
