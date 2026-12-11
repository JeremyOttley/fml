package ir

import (
	"testing"

	"fml/internal/parser"
	"fml/internal/types"
)

func TestMatchDecisionTree(t *testing.T) {
	t.Parallel()
	src := []byte(`
type Shape = Circle of float | Rect of float * float | Point
let classify s =
    match s with
    | Circle r -> r
    | Rect (w, h) -> w * h
    | Point -> 0.0
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}

	prog := Lower(p.Arena, chk.Types, root)

	// Verify all three ADT cases are grouped into a single IRSwitch instruction
	switchCount := 0
	for _, ins := range prog.Instrs {
		if ins.Kind == IRSwitch {
			switchCount++
			if ins.Data != 3 {
				t.Fatalf("expected 3 grouped cases in single IRSwitch decision tree, got %d", ins.Data)
			}
		}
	}
	if switchCount != 1 {
		t.Fatalf("expected exactly 1 IRSwitch instruction for 3-way ADT match, got %d", switchCount)
	}
}

func TestMatchCompileAllPatternForms(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name      string
		src       string
		wantKinds []IRKind
	}{
		{
			name: "const_int_neg_float_bool_string_unit",
			src: `
let f x =
    match x with
    | -1 -> 10
    | 0 | 1 -> 20
    | n when n > 5 -> n
    | _ -> 0
let g b = match b with | true -> 1 | false -> 0
let h s = match s with | "a" -> 1 | "b" -> 2 | _ -> 3
let k u = match u with | () -> 1 | _ -> 0
let m fl = match fl with | -3.14 -> 1 | 2.5 -> 2 | _ -> 0
`,
			wantKinds: []IRKind{IRSwitch, IRPrim},
		},
		{
			name: "tuple_list_cons_record_as_and_patterns",
			src: `
type Pt = { X: int; Y: int }
let matchTuple p =
    match p with
    | (0, (b, c)) -> b + c
    | (x, _) & (_, (y, _)) -> x + y
let matchList xs =
    match xs with
    | [] -> 0
    | [only] -> only
    | 1 :: 2 :: rest -> List.length rest
    | (h :: _) as all -> h + List.length all
let matchRec r =
    match r with
    | { X = 0; Y = y } -> y
    | { X = x; Y = y } -> x + y
`,
			wantKinds: []IRKind{IRLoad, IRSwitch, IRLet},
		},
		{
			name: "option_result_active_and_type_test_patterns",
			src: `
exception BadInput of string
let (|Even|Odd|) n = if n % 2 = 0 then Even else Odd
let (|Pos|_|) n = if n > 0 then Some n else None
let f opt res n e =
    let a = match opt with | Some x -> x | None -> 0
    let b = match res with | Ok v -> v | Error _ -> -1
    let c = match n with | Even -> 2 | Odd -> 1
    let d = match n with | Pos p -> p | _ -> 0
    let g = match e with | :? BadInput -> 1 | _ -> 0
    a + b + c + d + g
`,
			wantKinds: []IRKind{IRSwitch, IRApp, IRPrim},
		},
		{
			name: "non_exhaustive_match_emits_raise_fallback",
			src: `
let onlyOne x =
    match x with
    | 1 -> "one"
`,
			wantKinds: []IRKind{IRSwitch, IRPrim},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse failed: %v", err)
			}
			chk := types.NewChecker(p.Arena, nil)
			if tc.name != "non_exhaustive_match_emits_raise_fallback" {
				if _, err := chk.Infer(root); err != nil {
					t.Fatalf("infer failed: %v", err)
				}
			}
			prog := Lower(p.Arena, chk.Types, root)
			seen := make(map[IRKind]bool)
			for _, ins := range prog.Instrs {
				seen[ins.Kind] = true
			}
			for _, wk := range tc.wantKinds {
				if !seen[wk] {
					t.Fatalf("%s: expected instruction kind %v in lowered IR", tc.name, wk)
				}
			}
		})
	}
}
