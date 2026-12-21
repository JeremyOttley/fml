package parser

import (
	"testing"

	"fml/internal/ast"
)

func TestParsePatternMatching(t *testing.T) {
	t.Parallel()
	src := []byte(`
let (|Even|Odd|) n = if n % 2 == 0 then Even else Odd
let classify x =
    match x with
    | 1 -> "one"
    | a when a > 0 -> "positive"
    | _ -> "other"
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 2 {
		t.Fatalf("expected 2 items, got %d", len(items))
	}
	if p.Arena.Get(ast.NodeID(items[0])).Kind != ast.KindActivePattern {
		t.Fatalf("expected KindActivePattern, got %v", p.Arena.Get(ast.NodeID(items[0])).Kind)
	}

	fnLet := p.Arena.Get(ast.NodeID(items[1]))
	lam := p.Arena.Get(ast.NodeID(fnLet.Left))
	matchNode := p.Arena.Get(ast.NodeID(lam.Right))
	if matchNode.Kind != ast.KindMatch {
		t.Fatalf("expected KindMatch inside classify body, got %v", matchNode.Kind)
	}
	armBlock := p.Arena.Get(ast.NodeID(matchNode.Right))
	arms := p.Arena.ExtraSlice(armBlock.Left, armBlock.Right)
	if len(arms) != 3 {
		t.Fatalf("expected 3 match arms, got %d", len(arms))
	}
	secondArm := p.Arena.Get(ast.NodeID(arms[1]))
	if secondArm.Data == 0 || p.Arena.Get(ast.NodeID(secondArm.Data)).Kind != ast.KindGuard {
		t.Fatalf("expected KindGuard on second match arm")
	}
}

func TestParseNegativeAsAndPatterns(t *testing.T) {
	t.Parallel()
	src := []byte(`
let describe x =
    match x with
    | -1 -> "neg one"
    | -42 -> "neg forty-two"
    | 0 -> "zero"
    | _ -> "other"

let describeFloat f =
    match f with
    | -3.14 -> "neg pi"
    | _ -> "other"

let listInfo xs =
    match xs with
    | [] -> 0
    | (h :: _) as all -> h
    | _ -> 0

let both p =
    match p with
    | (x, _) & (_, y) -> x + y
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 4 {
		t.Fatalf("expected 4 items, got %d", len(items))
	}

	// Verify -1 produces KindPatConst wrapping KindInt(-1)
	fn0 := p.Arena.Get(ast.NodeID(items[0]))
	lam0 := p.Arena.Get(ast.NodeID(fn0.Left))
	m0 := p.Arena.Get(ast.NodeID(lam0.Right))
	arms0 := p.Arena.ExtraSlice(p.Arena.Get(ast.NodeID(m0.Right)).Left, p.Arena.Get(ast.NodeID(m0.Right)).Right)
	pat0 := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(arms0[0])).Left))
	if pat0.Kind != ast.KindPatConst || int64(pat0.Data) != -1 {
		t.Fatalf("expected KindPatConst(-1), got kind=%v data=%d", pat0.Kind, int64(pat0.Data))
	}

	// Verify `(h :: _) as all` produces KindPatAs wrapping KindPatCons
	fn2 := p.Arena.Get(ast.NodeID(items[2]))
	lam2 := p.Arena.Get(ast.NodeID(fn2.Left))
	m2 := p.Arena.Get(ast.NodeID(lam2.Right))
	arms2 := p.Arena.ExtraSlice(p.Arena.Get(ast.NodeID(m2.Right)).Left, p.Arena.Get(ast.NodeID(m2.Right)).Right)
	patAs := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(arms2[1])).Left))
	if patAs.Kind != ast.KindPatAs {
		t.Fatalf("expected KindPatAs, got %v", patAs.Kind)
	}
	if p.Arena.Get(ast.NodeID(patAs.Left)).Kind != ast.KindPatCons {
		t.Fatalf("expected KindPatCons inside KindPatAs, got %v", p.Arena.Get(ast.NodeID(patAs.Left)).Kind)
	}

	// Verify `(x, _) & (_, y)` produces KindPatAnd
	fn3 := p.Arena.Get(ast.NodeID(items[3]))
	lam3 := p.Arena.Get(ast.NodeID(fn3.Left))
	m3 := p.Arena.Get(ast.NodeID(lam3.Right))
	arms3 := p.Arena.ExtraSlice(p.Arena.Get(ast.NodeID(m3.Right)).Left, p.Arena.Get(ast.NodeID(m3.Right)).Right)
	patAnd := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(arms3[0])).Left))
	if patAnd.Kind != ast.KindPatAnd {
		t.Fatalf("expected KindPatAnd, got %v", patAnd.Kind)
	}
}

func TestParseFunctionMatchLambdaAndMalformedPatterns(t *testing.T) {
	t.Parallel()
	t.Run("function_match_lambda_valid", func(t *testing.T) {
		t.Parallel()
		src := []byte(`
let describe = function
    | 0 -> "zero"
    | n when n > 0 -> "pos"
    | _ -> "neg"

let inlineFn = function | Some x -> x | None -> 0
`)
		p, root, err := ParseSource(src, nil)
		if err != nil {
			t.Fatalf("unexpected parse error: %v", err)
		}
		prog := p.Arena.Get(root)
		items := p.Arena.ExtraSlice(prog.Left, prog.Right)
		if len(items) != 2 {
			t.Fatalf("expected 2 items, got %d", len(items))
		}
		for i, itemID := range items {
			letNode := p.Arena.Get(ast.NodeID(itemID))
			lam := p.Arena.Get(ast.NodeID(letNode.Left))
			if lam.Kind != ast.KindLambda {
				t.Fatalf("item[%d]: expected KindLambda from function match, got %v", i, lam.Kind)
			}
			body := p.Arena.Get(ast.NodeID(lam.Right))
			if body.Kind != ast.KindMatch {
				t.Fatalf("item[%d]: expected KindMatch inside function lambda, got %v", i, body.Kind)
			}
		}
	})

	t.Run("malformed_match_and_function_errors", func(t *testing.T) {
		t.Parallel()
		badCases := []struct {
			name string
			src  string
		}{
			{"match_missing_with", "match x\n| 1 -> 2"},
			{"match_missing_arrow", "match x with | 1 2"},
			{"function_no_arms", "let f = function"},
			{"function_missing_arrow", "let f = function | 1 2"},
			{"unclosed_tuple_pattern", "match x with | (a, b -> a"},
			{"unclosed_list_pattern", "match x with | [a; b -> a"},
			{"unclosed_record_pattern", "match x with | { x = 1 -> 1"},
			{"bad_as_pattern_rhs", "match x with | a as 123 -> a"},
			{"bad_negative_pattern", "match x with | -\"abc\" -> 0"},
		}
		for _, tc := range badCases {
			t.Run(tc.name, func(t *testing.T) {
				t.Parallel()
				if _, _, err := ParseSource([]byte(tc.src), nil); err == nil {
					t.Fatalf("expected parse error for %s (%q)", tc.name, tc.src)
				}
			})
		}
	})
}

func TestParseAllAtomicAndActivePatterns(t *testing.T) {
	t.Parallel()
	src := []byte(`
let (|Positive|_|) n = if n > 0 then Some n else None
let matchAll x =
    match x with
    | 3.14 -> 1
    | "hello" -> 2
    | true -> 3
    | false -> 4
    | () -> 5
    | ( ) -> 6
    | None -> 7
    | Some v -> 8
    | Ok v -> 9
    | Error e -> 10
    | :? System.Exception -> 11
    | [| a; b |] -> 12
    | [c; d] -> 13
    | { X = rx; Y = ry } -> 14
    | (p, q, r) -> 15
    | (single) -> 16
    | _ -> 0
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 2 {
		t.Fatalf("expected 2 items, got %d", len(items))
	}
	if p.Arena.Get(ast.NodeID(items[0])).Kind != ast.KindActivePattern {
		t.Fatalf("expected KindActivePattern, got %v", p.Arena.Get(ast.NodeID(items[0])).Kind)
	}
	fnLet := p.Arena.Get(ast.NodeID(items[1]))
	lam := p.Arena.Get(ast.NodeID(fnLet.Left))
	matchN := p.Arena.Get(ast.NodeID(lam.Right))
	armBlock := p.Arena.Get(ast.NodeID(matchN.Right))
	arms := p.Arena.ExtraSlice(armBlock.Left, armBlock.Right)
	if len(arms) != 17 {
		t.Fatalf("expected 17 match arms, got %d", len(arms))
	}
	// Spot-check array pattern at arm index 11.
	arrArm := p.Arena.Get(ast.NodeID(arms[11]))
	if got := p.Arena.Get(ast.NodeID(arrArm.Left)).Kind; got != ast.KindPatArray {
		t.Fatalf("arm[11]: expected KindPatArray, got %v", got)
	}
}
