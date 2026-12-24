package parser

import (
	"testing"

	"fml/internal/ast"
)

func TestWP08_FE14_UnitsOfMeasureParserForms(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name string
		src  string
	}{
		{
			name: "negative_exponent_in_type_and_literal",
			src: `
[<Measure>] type m
[<Measure>] type s
let accel (x: float<m * s^-2>) : float<m * s^-2> = x
let g = 9.81<m * s^-2>
`,
		},
		{
			name: "parenthesized_measure_expressions",
			src: `
[<Measure>] type kg
[<Measure>] type m
[<Measure>] type s
let f (x: float<kg / (m * s)>) : float<(m * s)^2> = 1.0<(m * s)^2>
`,
		},
		{
			name: "measure_variable_annotation",
			src: `
let sq (x: float<'u>) = x * x
let div (a: float<'u>) (b: float<'v>) : float<'u / 'v> = a / b
`,
		},
		{
			name: "nested_generics_with_right_shift_split",
			src: `
[<Measure>] type kg
[<Measure>] type m
[<Measure>] type s
let xs : list<float<kg>> = [1.0<kg>; 2.0<kg>]
let r : Result<float<m * s^-2>, list<float<kg>>> = Ok 9.8<m * s^-2>
`,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			p, root, err := ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("expected %s to parse cleanly, got error: %v", tc.name, err)
			}
			if root == ast.NoNode {
				t.Fatalf("expected non-empty AST root")
			}
			if len(p.Errors) > 0 {
				t.Fatalf("expected 0 parse errors, got: %v", p.Errors)
			}
		})
	}
}

func TestWP08_FE14_ComparisonNotMisparsedAsMeasure(t *testing.T) {
	t.Parallel()
	// Ensure `1 < x - y` and `1 < x && y > 2` are NOT misparsed as measure literals.
	src := `
let f x y = if 1 < x - y then 1 else 0
let g x y = if 1 < x && y > 2 then true else false
`
	p, _, err := ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	for i := 1; i < len(p.Arena.Nodes); i++ {
		if p.Arena.Nodes[i].Kind == ast.KindMeasure {
			t.Fatalf("unexpected KindMeasure node in comparison expression")
		}
	}
}
