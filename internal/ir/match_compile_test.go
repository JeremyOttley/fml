package ir

import (
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/token"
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
let k u = match u with | () -> 1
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

func TestMatchCompileTagBucketsAndNestedPatterns(t *testing.T) {
	t.Parallel()
	src := `
type Expr =
    | Num of int
    | Pair of int * int
    | Empty

type Box = { Tag: int; Val: int }

let (|ModEq|_|) d rem n = if n % d == rem then Some (n / d) else None
let (|SplitSign|SplitZero|) offset n =
    if n + offset == 0 then SplitZero else SplitSign (n + offset)

let matchADT e =
    match e with
    | Num n when n > 10 -> n * 2
    | Num 0 -> 100
    | Num n -> n
    | Pair (0, y) when y > 0 -> y
    | Pair (x, y) -> x + y
    | Empty when true -> 1
    | Empty -> 0

let matchLists xs =
    match xs with
    | [] -> 0
    | [1] -> 10
    | [1; 2] -> 20
    | [1; x] when x > 5 -> x
    | [a; b] -> a + b
    | 0 :: y :: rest when y > 0 -> y + List.length rest
    | h :: rest -> h + List.length rest

let matchArrays arr =
    match arr with
    | [| |] -> 0
    | [| 1; 2 |] -> 12
    | [| 1; x |] -> x
    | [| a; b; c |] -> a + b + c
    | _ -> -1

let matchRecords b =
    match b with
    | { Tag = 1; Val = v } when v > 0 -> v
    | { Tag = 1; Val = v } -> -v
    | { Tag = t; Val = v } -> t + v

let matchActive n =
    let a =
        match n with
        | ModEq 3 0 q when q > 2 -> q
        | ModEq 3 0 q -> q + 10
        | _ -> 0
    let b =
        match n with
        | SplitSign 1 v when v > 0 -> v
        | SplitSign 1 v -> -v
        | SplitZero 1 -> 0
        | _ -> 0
    a + b

let matchInSeq e = seq {
    match e with
    | Num n when n > 0 -> yield n
    | Num _ -> yield 0
    | _ -> yield -1
}

(matchADT (Num 5), matchLists [1; 2], matchArrays [| 1; 2 |], matchRecords { Tag = 1; Val = 3 }, matchActive 9, matchInSeq (Num 2))
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)

	switches := 0
	for _, ins := range prog.Instrs {
		if ins.Kind == IRSwitch {
			switches++
		}
	}
	if switches < 6 {
		t.Fatalf("expected multiple IRSwitch decision trees, got %d", switches)
	}

	// Verify emitPatternCondition direct wrapper on literal and type-test patterns
	l := &Lowerer{
		AST:               p.Arena,
		Types:             chk.Types,
		Prog:              NewProgram(32, p.Arena.Strings),
		ActivePatFns:      make(map[token.StringID]token.StringID),
		PartialActivePats: make(map[token.StringID]token.StringID),
	}
	lit := p.Arena.Add(ast.Node{Kind: ast.KindInt, Data: 7})
	pat := p.Arena.Add(ast.Node{Kind: ast.KindPatConst, Left: uint32(lit)})
	scrut := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 7})
	if cond := l.emitPatternCondition(pat, scrut); cond == NoInstr {
		t.Fatalf("expected non-empty condition from emitPatternCondition for int literal pattern")
	}
	// Type-test fallback branches when TypeTestKind is not recorded in TypeArena
	ttAnyExn := p.Arena.Add(ast.Node{Kind: ast.KindPatTypeTest, Data: uint64(p.Arena.Strings.InternString("exn"))})
	if cond := l.emitPatternCondition(ttAnyExn, scrut); cond == NoInstr {
		t.Fatalf("expected non-empty condition for :? exn type test")
	}
	ttStatic := p.Arena.Add(ast.Node{Kind: ast.KindPatTypeTest, Data: uint64(p.Arena.Strings.InternString("int"))})
	if cond := l.emitPatternCondition(ttStatic, scrut); cond != NoInstr {
		t.Fatalf("expected NoInstr for static :? int type test, got %d", cond)
	}
	ttCustom := p.Arena.Add(ast.Node{Kind: ast.KindPatTypeTest, Data: uint64(p.Arena.Strings.InternString("MyExn"))})
	if cond := l.emitPatternCondition(ttCustom, scrut); cond == NoInstr {
		t.Fatalf("expected non-empty condition for :? MyExn type test")
	}
}
