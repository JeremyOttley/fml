package parser

import (
	"testing"

	"fml/internal/ast"
	"fml/internal/token"
)

func assertASTArenaEquivalent(t *testing.T, shorthandSrc, explicitSrc string) {
	t.Helper()
	pShort, rootShort, err := ParseSource([]byte(shorthandSrc), nil)
	if err != nil {
		t.Fatalf("shorthand %q parse error: %v", shorthandSrc, err)
	}
	pExpl, rootExpl, err := ParseSource([]byte(explicitSrc), nil)
	if err != nil {
		t.Fatalf("explicit %q parse error: %v", explicitSrc, err)
	}
	if rootShort != rootExpl {
		t.Fatalf("root mismatch for %q vs %q: got %d vs %d", shorthandSrc, explicitSrc, rootShort, rootExpl)
	}
	if len(pShort.Arena.Nodes) != len(pExpl.Arena.Nodes) {
		t.Fatalf("arena node count mismatch for %q vs %q: got %d vs %d",
			shorthandSrc, explicitSrc, len(pShort.Arena.Nodes), len(pExpl.Arena.Nodes))
	}
	for i := range pShort.Arena.Nodes {
		ns := pShort.Arena.Nodes[i]
		ne := pExpl.Arena.Nodes[i]
		if ns.Kind != ne.Kind || ns.Op != ne.Op || ns.Left != ne.Left || ns.Right != ne.Right {
			t.Fatalf("node[%d] structural mismatch for %q vs %q: got %+v vs %+v",
				i, shorthandSrc, explicitSrc, ns, ne)
		}
	}
}

func TestLambdaShorthandASTEquivalence(t *testing.T) {
	t.Parallel()
	cases := []struct {
		shorthand string
		explicit  string
	}{
		{"_.Field", "(fn x -> x.Field)"},
		{"_.Order.Customer.Name", "(fn x -> x.Order.Customer.Name)"},
		{"(_.Age >= 18)", "(fn x -> x.Age >= 18)"},
		{"(_ * 2)", "(fn x -> x * 2)"},
		{"(_ > 0)", "(fn x -> x > 0)"},
		{"users |> List.map _.Name", "users |> List.map (fn x -> x.Name)"},
		{"orders |> List.map _.Customer.Address.City", "orders |> List.map (fn x -> x.Customer.Address.City)"},
		{"users |> List.filter (_.Age >= 18)", "users |> List.filter (fn x -> x.Age >= 18)"},
		{"[1; 2; 3; 4] |> List.map (_ * 2)", "[1; 2; 3; 4] |> List.map (fn x -> x * 2)"},
	}
	for _, tc := range cases {
		assertASTArenaEquivalent(t, tc.shorthand, tc.explicit)
	}
}

func TestBareUnderscoreInExpressionErrors(t *testing.T) {
	t.Parallel()
	_, _, err := ParseSource([]byte("let x = _"), nil)
	if err == nil {
		t.Fatalf("expected parse error for bare '_' in expression position")
	}
}

func TestParseInterpolatedStrings(t *testing.T) {
	t.Parallel()
	src := `
let a = $"Hello, {name}! Total: ${price:0.00}"
let b = $"{{\"status\": 200, \"data\": \"{result}\"}}"
let c = $"Status: {if isPaid then "PAID" else "PENDING"}"
let d = $"No holes {{literal}}"
let e = $"Nested {$"inner {x}"}"
`
	p, root, err := ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 5 {
		t.Fatalf("expected 5 let statements, got %d", len(items))
	}
	for i, item := range items {
		letNode := p.Arena.Get(ast.NodeID(item))
		rhs := p.Arena.Get(ast.NodeID(letNode.Left))
		if rhs.Kind != ast.KindInterpolatedString {
			t.Fatalf("item %d: expected KindInterpolatedString, got %v", i, rhs.Kind)
		}
	}

	// Verify first interpolated string has format spec "0.00" on second hole
	rhs0 := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[0])).Left))
	parts0 := p.Arena.ExtraSlice(rhs0.Left, rhs0.Right)
	if len(parts0) != 4 {
		t.Fatalf("expected 4 parts in first interpolated string, got %d", len(parts0))
	}
	hole2 := p.Arena.Get(ast.NodeID(parts0[3]))
	if hole2.Kind != ast.KindInterpHole {
		t.Fatalf("expected KindInterpHole, got %v", hole2.Kind)
	}
	if got := p.Arena.Strings.String(token.StringID(hole2.Data)); got != "0.00" {
		t.Fatalf("expected format spec %q, got %q", "0.00", got)
	}
}

func TestFnLambdaAndFunIdentifier(t *testing.T) {
	t.Parallel()
	p, root, err := ParseSource([]byte("let fun = fn x -> x + 1"), nil)
	if err != nil {
		t.Fatalf("expected 'let fun = fn x -> x + 1' to parse cleanly, got: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 1 {
		t.Fatalf("expected 1 top-level item, got %d", len(items))
	}
	letNode := p.Arena.Get(ast.NodeID(items[0]))
	if got := p.Arena.Strings.String(token.StringID(letNode.Data)); got != "fun" {
		t.Fatalf("expected identifier name %q, got %q", "fun", got)
	}
	if rhs := p.Arena.Get(ast.NodeID(letNode.Left)); rhs.Kind != ast.KindLambda {
		t.Fatalf("expected KindLambda RHS, got %v", rhs.Kind)
	}

	if _, _, err := ParseSource([]byte("let inc = fun x -> x + 1"), nil); err == nil {
		t.Fatalf("expected parse error for legacy 'fun x -> ...' syntax")
	}
}

func TestParseExprOperatorsMeasuresResultsAndEscapes(t *testing.T) {
	t.Parallel()
	src := []byte(`
let thunk = fn -> 42
let neg = -x
let inv = not flag
let boom () = raise (Fail "err")
let kwIdents = seq + async + task
let logic = a || b && c <> d != e < f <= g > h >= i
let listOps = 1 :: xs @ ys
let mathOps = (a / b) % c ^ 2
let compLeft = f << g
let okVal = Ok 123
let errVal = Error "nope"
let noneArg = f None
let unitParen = ( )
let annotated = (x : int)
let mInt = 10<m/s^2>
let mFloat = 5.0<kg*m/s^2>
let mInv = 2<1/s>
let notMeasure1 = 10 < y
let notMeasure2 = 10 < (a + b)
let interpEsc = $"a\nb\tc\rd\"e\\f\z {x}"
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 20 {
		t.Fatalf("expected 20 top-level items, got %d", len(items))
	}

	// Verify Ok and Error parsed as KindResult with tag 1 and 0.
	okNode := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[9])).Left))
	if okNode.Kind != ast.KindResult || okNode.Data != 1 {
		t.Fatalf("expected KindResult(1) for Ok 123, got %v(%d)", okNode.Kind, okNode.Data)
	}
	errNode := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[10])).Left))
	if errNode.Kind != ast.KindResult || errNode.Data != 0 {
		t.Fatalf("expected KindResult(0) for Error, got %v(%d)", errNode.Kind, errNode.Data)
	}
	// Verify annotated expression and unit paren.
	unitN := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[12])).Left))
	if unitN.Kind != ast.KindUnit {
		t.Fatalf("expected KindUnit for ( ), got %v", unitN.Kind)
	}
	annN := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[13])).Left))
	if annN.Kind != ast.KindTypeAnnot {
		t.Fatalf("expected KindTypeAnnot for (x : int), got %v", annN.Kind)
	}
	// Verify measures.
	for _, idx := range []int{14, 15, 16} {
		mN := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[idx])).Left))
		if mN.Kind != ast.KindMeasure {
			t.Fatalf("item[%d]: expected KindMeasure, got %v", idx, mN.Kind)
		}
	}
}
