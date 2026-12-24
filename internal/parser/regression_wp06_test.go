package parser

import (
	"testing"

	"fml/internal/ast"
	"fml/internal/token"
)

func TestFE11_ParserRejectsUnterminatedTokens(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		src  string
	}{
		{"unterminated_string", `let s = "unterminated`},
		{"unterminated_triple_string", "let s = \"\"\"unterminated"},
		{"unterminated_verbatim", `let s = @"unterminated`},
		{"unterminated_block_comment", `let x = 1 (* unclosed`},
		{"unterminated_interp", `let s = $"hello`},
		{"newline_in_interp_fmt", "let s = $\"x={v:0.0\n}\""},
		{"empty_hex_literal", `let x = 0x_`},
		{"empty_bin_literal", `let x = 0b_`},
		{"empty_oct_literal", `let x = 0o_`},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, _, err := ParseSource([]byte(tc.src), nil); err == nil {
				t.Fatalf("expected parse error for %s (%q), got nil", tc.name, tc.src)
			}
		})
	}
}

func TestFE15_RecAndPreservesReturnType(t *testing.T) {
	t.Parallel()
	src := `
let rec isEven (n: int) : bool =
    if n == 0 then true else isOdd (n - 1)
and isOdd (n: int) : bool =
    if n == 0 then false else isEven (n - 1)
`
	p, root, err := ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 1 {
		t.Fatalf("expected 1 top-level let rec, got %d", len(items))
	}
	evenLet := p.Arena.Get(ast.NodeID(items[0]))
	oddLet := p.Arena.Get(ast.NodeID(evenLet.Right))
	if oddLet.Kind != ast.KindLetRec {
		t.Fatalf("expected KindLetRec for `and isOdd`, got %v", oddLet.Kind)
	}
	// Peel off lambda parameter to reach return body
	oddLam := p.Arena.Get(ast.NodeID(oddLet.Left))
	if oddLam.Kind != ast.KindLambda {
		t.Fatalf("expected KindLambda for odd, got %v", oddLam.Kind)
	}
	oddBody := p.Arena.Get(ast.NodeID(oddLam.Right))
	if oddBody.Kind != ast.KindTypeAnnot {
		t.Fatalf("expected KindTypeAnnot preserving `: bool` on `and isOdd`, got %v", oddBody.Kind)
	}
}

func TestFE15_StaticMemberWithoutSelf(t *testing.T) {
	t.Parallel()
	src := `
type Counter(init: int) =
    static member Zero = 0
    static member Create x = Counter x
    static member Counter.Legacy () = 1
    member this.Value = init
`
	p, root, err := ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	cls := p.Arena.Get(ast.NodeID(items[0]))
	if cls.Kind != ast.KindClass {
		t.Fatalf("expected KindClass, got %v", cls.Kind)
	}
	mems := p.Arena.Get(ast.NodeID(cls.Right))
	memList := p.Arena.ExtraSlice(mems.Left, mems.Right)
	if len(memList) != 4 {
		t.Fatalf("expected 4 members, got %d", len(memList))
	}
	m0 := p.Arena.Get(ast.NodeID(memList[0]))
	if m0.Flags&ast.FlagStatic == 0 || p.Arena.Strings.String(token.StringID(m0.Data)) != "Zero" || m0.Right != 0 {
		t.Fatalf("unexpected static member Zero: flags=%d name=%q self=%d", m0.Flags, p.Arena.Strings.String(token.StringID(m0.Data)), m0.Right)
	}
	m1 := p.Arena.Get(ast.NodeID(memList[1]))
	if m1.Flags&ast.FlagStatic == 0 || p.Arena.Strings.String(token.StringID(m1.Data)) != "Create" || m1.Right != 0 {
		t.Fatalf("unexpected static member Create: flags=%d name=%q self=%d", m1.Flags, p.Arena.Strings.String(token.StringID(m1.Data)), m1.Right)
	}
}

func TestFE15_FirstClassOptionAndResultConstructors(t *testing.T) {
	t.Parallel()
	src := `
let a = List.map Some [1; 2]
let b = List.map Ok [1; 2]
let c = List.map Error ["e1"; "e2"]
let d = 42 |> Some
let e = 42 |> Ok
let f = "err" |> Error
let g = Some
let h = Some 10
let i = Ok 20
let j = Error "bad"
`
	p, root, err := ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 10 {
		t.Fatalf("expected 10 items, got %d", len(items))
	}
	// Applied forms still produce KindOption / KindResult
	if k := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[7])).Left)).Kind; k != ast.KindOption {
		t.Fatalf("expected KindOption for `Some 10`, got %v", k)
	}
	if k := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[8])).Left)).Kind; k != ast.KindResult {
		t.Fatalf("expected KindResult for `Ok 20`, got %v", k)
	}
	if k := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[9])).Left)).Kind; k != ast.KindResult {
		t.Fatalf("expected KindResult for `Error \"bad\"`, got %v", k)
	}
}

func TestFE15_MultiPlaceholderLambdaDistinctArgs(t *testing.T) {
	t.Parallel()
	p, root, err := ParseSource([]byte("let add = _ + _"), nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	letNode := p.Arena.Get(ast.NodeID(items[0]))
	outer := p.Arena.Get(ast.NodeID(letNode.Left))
	if outer.Kind != ast.KindLambda {
		t.Fatalf("expected outer KindLambda, got %v", outer.Kind)
	}
	inner := p.Arena.Get(ast.NodeID(outer.Right))
	if inner.Kind != ast.KindLambda {
		t.Fatalf("expected inner KindLambda for second `_`, got %v", inner.Kind)
	}
	p0 := p.Arena.Strings.String(token.StringID(outer.Data))
	p1 := p.Arena.Strings.String(token.StringID(inner.Data))
	if p0 == p1 {
		t.Fatalf("expected distinct parameter names for `_ + _`, both were %q", p0)
	}
	body := p.Arena.Get(ast.NodeID(inner.Right))
	if body.Kind != ast.KindInfix || token.TokenKind(body.Op) != token.TokenPlus {
		t.Fatalf("expected KindInfix(+), got kind=%v op=%v", body.Kind, token.TokenKind(body.Op))
	}
	lhs := p.Arena.Get(ast.NodeID(body.Left))
	rhs := p.Arena.Get(ast.NodeID(body.Right))
	if p.Arena.Strings.String(token.StringID(lhs.Data)) != p0 || p.Arena.Strings.String(token.StringID(rhs.Data)) != p1 {
		t.Fatalf("expected body `%s + %s`, got `%s + %s`",
			p0, p1,
			p.Arena.Strings.String(token.StringID(lhs.Data)),
			p.Arena.Strings.String(token.StringID(rhs.Data)))
	}
}

func TestFE15_OperatorTokenIdxPointsToOperator(t *testing.T) {
	t.Parallel()
	cases := []struct {
		src      string
		wantKind token.TokenKind
		nodeKind ast.NodeKind
	}{
		{"a + (b * c)", token.TokenPlus, ast.KindInfix},
		{"x |> f y", token.TokenPipeRight, ast.KindPipeRight},
		{"f <| (x + 1)", token.TokenPipeLeft, ast.KindPipeLeft},
		{"f >> g", token.TokenComposeRight, ast.KindCompose},
		{"f << g", token.TokenComposeLeft, ast.KindCompose},
		{"1 .. (2 + 3)", token.TokenRange, ast.KindRange},
		{"x <- (y + 1)", token.TokenMutate, ast.KindMutate},
	}

	for _, tc := range cases {
		p, root, err := ParseSource([]byte(tc.src), nil)
		if err != nil {
			t.Fatalf("parse %q error: %v", tc.src, err)
		}
		prog := p.Arena.Get(root)
		items := p.Arena.ExtraSlice(prog.Left, prog.Right)
		node := p.Arena.Get(ast.NodeID(items[0]))
		if node.Kind != tc.nodeKind {
			t.Fatalf("%q: expected %v, got %v", tc.src, tc.nodeKind, node.Kind)
		}
		tok := p.Tokens()[node.TokenIdx]
		if tok.Kind != tc.wantKind {
			t.Fatalf("%q: expected TokenIdx to point to %v, got %v (idx=%d)", tc.src, tc.wantKind, tok.Kind, node.TokenIdx)
		}
	}
}

func TestFE15_MultilineObjectExprAndSubPatterns(t *testing.T) {
	t.Parallel()
	src := `
type IPrintable =
    abstract member Print : unit -> unit
    abstract member Label : unit -> string

let obj1 = {
    new IPrintable with
        member _.Print () =
            let msg = "hi"
            printfn msg
        member _.Label () = "obj1"
}

let obj2 = { new IPrintable () with
    member _.Print () = ()
    member _.Label () = "obj2"
}

let testMatch x =
    match x with
    | Some Ok v -> v
    | Some Error _ -> 0
    | None -> -1

let _ = 1
let ignoreParam (_: int) = 42
`
	if _, _, err := ParseSource([]byte(src), nil); err != nil {
		t.Fatalf("unexpected parse error for multi-line obj expr / sub-patterns: %v", err)
	}
}

func TestFE20_StringEscapesNullHexUnicode(t *testing.T) {
	t.Parallel()
	src := `
let sNull = "a\0b"
let sHex = "\x41\x62\x7a"
let sUni = "\u0041\u03B1\u2603"
let sInterp = $"x\0\x41\u03B1{1}"
let cNull = '\0'
let cHex = '\x41'
let cUni = '\u03B1'
`
	p, root, err := ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 7 {
		t.Fatalf("expected 7 items, got %d", len(items))
	}

	getStr := func(idx int) string {
		letN := p.Arena.Get(ast.NodeID(items[idx]))
		rhs := p.Arena.Get(ast.NodeID(letN.Left))
		if rhs.Kind != ast.KindString {
			t.Fatalf("item[%d]: expected KindString, got %v", idx, rhs.Kind)
		}
		return p.Arena.Strings.String(token.StringID(rhs.Data))
	}

	if got, want := getStr(0), "a\x00b"; got != want {
		t.Fatalf("sNull = %q, want %q", got, want)
	}
	if got, want := getStr(1), "Abz"; got != want {
		t.Fatalf("sHex = %q, want %q", got, want)
	}
	if got, want := getStr(2), "A\u03B1\u2603"; got != want {
		t.Fatalf("sUni = %q, want %q", got, want)
	}
	// Check interpolated string literal chunk
	interpNode := p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[3])).Left))
	parts := p.Arena.ExtraSlice(interpNode.Left, interpNode.Right)
	chunk0 := p.Arena.Get(ast.NodeID(parts[0]))
	if got, want := p.Arena.Strings.String(token.StringID(chunk0.Data)), "x\x00A\u03B1"; got != want {
		t.Fatalf("sInterp chunk0 = %q, want %q", got, want)
	}
	if got, want := getStr(4), "\x00"; got != want {
		t.Fatalf("cNull = %q, want %q", got, want)
	}
	if got, want := getStr(5), "A"; got != want {
		t.Fatalf("cHex = %q, want %q", got, want)
	}
	if got, want := getStr(6), "\u03B1"; got != want {
		t.Fatalf("cUni = %q, want %q", got, want)
	}
}
