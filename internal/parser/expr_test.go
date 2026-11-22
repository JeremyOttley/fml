package parser

import (
	"testing"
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
	cases := []struct {
		shorthand string
		explicit  string
	}{
		{"_.Field", "(fun x -> x.Field)"},
		{"_.Order.Customer.Name", "(fun x -> x.Order.Customer.Name)"},
		{"(_.Age >= 18)", "(fun x -> x.Age >= 18)"},
		{"(_ * 2)", "(fun x -> x * 2)"},
		{"(_ > 0)", "(fun x -> x > 0)"},
		{"users |> List.map _.Name", "users |> List.map (fun x -> x.Name)"},
		{"orders |> List.map _.Customer.Address.City", "orders |> List.map (fun x -> x.Customer.Address.City)"},
		{"users |> List.filter (_.Age >= 18)", "users |> List.filter (fun x -> x.Age >= 18)"},
		{"[1; 2; 3; 4] |> List.map (_ * 2)", "[1; 2; 3; 4] |> List.map (fun x -> x * 2)"},
	}
	for _, tc := range cases {
		assertASTArenaEquivalent(t, tc.shorthand, tc.explicit)
	}
}

func TestBareUnderscoreInExpressionErrors(t *testing.T) {
	_, _, err := ParseSource([]byte("let x = _"), nil)
	if err == nil {
		t.Fatalf("expected parse error for bare '_' in expression position")
	}
}
