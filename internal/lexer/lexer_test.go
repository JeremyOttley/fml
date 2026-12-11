package lexer

import (
	"testing"

	"fml/internal/token"
)

func TestLexerAllTokens(t *testing.T) {
	src := []byte(`
// Line comment
(* Nested (* block *) comment *)
[<Measure>] type kg
let mutable x = 10
x <- 20
let rec fact n = if n <= 1 then 1 else n * fact (n - 1)
let f = fn a -> a |> g >> h <| 5.0<kg>
let arr = [| 1; 2; 3 |]
let xs = [1 .. 10]
let q = <@ 1 + 1 @>
let (|Even|Odd|) n = ()
async { let! res = op() do! act() use! r = res return res }
match x with | :? Exn -> true | _ -> false
`)

	buf := make([]token.Token, 0, 256)
	l := New(src, buf)
	toks := l.ScanRaw()

	expectedSubset := []token.TokenKind{
		token.TokenLAttr, token.TokenMeasure, token.TokenRAttr, token.TokenType, token.TokenIdent,
		token.TokenLet, token.TokenMutable, token.TokenIdent, token.TokenAssign, token.TokenInt,
		token.TokenIdent, token.TokenMutate, token.TokenInt,
		token.TokenLet, token.TokenRec,
		token.TokenFn, token.TokenPipeRight, token.TokenComposeRight, token.TokenPipeLeft, token.TokenFloat,
		token.TokenLArray, token.TokenRArray,
		token.TokenRange,
		token.TokenLQuote, token.TokenRQuote,
		token.TokenLActive, token.TokenRActive, token.TokenUnit,
		token.TokenAsync, token.TokenLetBang, token.TokenDoBang, token.TokenUseBang, token.TokenReturn,
		token.TokenMatch, token.TokenWith, token.TokenColonQMark, token.TokenUnderscore,
		token.TokenEOF,
	}

	idx := 0
	for _, tok := range toks {
		if idx < len(expectedSubset) && tok.Kind == expectedSubset[idx] {
			idx++
		}
	}
	if idx != len(expectedSubset) {
		t.Fatalf("failed to match expected token sequence at index %d (%v)", idx, expectedSubset[idx])
	}

	// Verify 0 allocs/op on pre-sized buffer
	allocs := testing.AllocsPerRun(100, func() {
		l.Reset(src, false)
		_ = l.ScanRaw()
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op in Lexer.ScanRaw, got %v", allocs)
	}
}

func BenchmarkLexerScanAll(b *testing.B) {
	src := []byte(`
let compute x y =
    let a = x + y
    let b = a * 2
    match b with
    | 0 -> 1
    | _ -> b |> transform
`)
	buf := make([]token.Token, 0, 128)
	l := New(src, buf)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		l.Reset(src, true)
		_ = l.ScanAll()
	}
}

func TestLexerInterpolatedStrings(t *testing.T) {
	src := []byte(`let s = $"Hello, {name}! Total: ${price:0.00} ({if ok then "A" else "B"}) {{escaped}}"`)
	buf := make([]token.Token, 0, 64)
	l := New(src, buf)
	toks := l.ScanRaw()

	expected := []token.TokenKind{
		token.TokenLet,
		token.TokenIdent,
		token.TokenAssign,
		token.TokenInterpStart,
		token.TokenIdent,
		token.TokenInterpMid,
		token.TokenIdent,
		token.TokenInterpFmt,
		token.TokenInterpMid,
		token.TokenIf,
		token.TokenIdent,
		token.TokenThen,
		token.TokenString,
		token.TokenElse,
		token.TokenString,
		token.TokenInterpEnd,
		token.TokenEOF,
	}
	if len(toks) != len(expected) {
		t.Fatalf("expected %d tokens, got %d: %v", len(expected), len(toks), toks)
	}
	for i, want := range expected {
		if toks[i].Kind != want {
			t.Fatalf("token[%d]: expected %v, got %v (%q)", i, want, toks[i].Kind, toks[i].Slice(src))
		}
	}
	if got := string(toks[7].Slice(src)); got != "0.00" {
		t.Fatalf("expected format spec %q, got %q", "0.00", got)
	}
	if got := string(toks[15].Slice(src)); got != ") {{escaped}}" {
		t.Fatalf("expected ending chunk %q, got %q", ") {{escaped}}", got)
	}

	// Verify 0 allocs/op on pre-sized buffer
	allocs := testing.AllocsPerRun(100, func() {
		l.Reset(src, false)
		_ = l.ScanRaw()
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op scanning interpolated string, got %v", allocs)
	}
}

func TestFnKeywordAndFunIdent(t *testing.T) {
	src := []byte("let fun = fn x -> function | _ -> functor")
	l := New(src, make([]token.Token, 0, 32))
	toks := l.ScanRaw()

	expected := []token.TokenKind{
		token.TokenLet,
		token.TokenIdent, // fun is now a regular identifier
		token.TokenAssign,
		token.TokenFn, // fn is the lambda keyword
		token.TokenIdent,
		token.TokenArrow,
		token.TokenFunction, // function remains a keyword
		token.TokenPipe,
		token.TokenUnderscore,
		token.TokenArrow,
		token.TokenFunctor, // functor remains a keyword
		token.TokenEOF,
	}
	if len(toks) != len(expected) {
		t.Fatalf("expected %d tokens, got %d: %v", len(expected), len(toks), toks)
	}
	for i, want := range expected {
		if toks[i].Kind != want {
			t.Fatalf("token[%d]: expected %v, got %v (%q)", i, want, toks[i].Kind, toks[i].Slice(src))
		}
	}
	if token.TokenFn.String() != "fn" {
		t.Fatalf("expected TokenFn.String() == %q, got %q", "fn", token.TokenFn.String())
	}
}

func TestLexerEdgeCasesErrorsAndKeywords(t *testing.T) {
	t.Run("scientific_notation_and_numbers", func(t *testing.T) {
		src := []byte("0 42 3.14 1.5e-3 2.0E+5 7.5e2 10.0<kg>")
		l := New(src, nil) // also covers nil buf allocation
		toks := l.ScanRaw()
		want := []token.TokenKind{
			token.TokenInt, token.TokenInt, token.TokenFloat,
			token.TokenFloat, token.TokenFloat, token.TokenFloat,
			token.TokenFloat, token.TokenLt, token.TokenIdent, token.TokenGt,
			token.TokenEOF,
		}
		if len(toks) != len(want) {
			t.Fatalf("expected %d tokens, got %d: %v", len(want), len(toks), toks)
		}
		for i, k := range want {
			if toks[i].Kind != k {
				t.Fatalf("tok[%d] = %v (%q), want %v", i, toks[i].Kind, toks[i].Slice(src), k)
			}
		}
	})

	t.Run("negative_unterminated_strings_comments_and_utf8", func(t *testing.T) {
		cases := []struct {
			name    string
			src     []byte
			wantHas token.TokenKind
		}{
			{"unterminated_string", []byte(`let s = "unterminated`), token.TokenString},
			{"unterminated_string_escape", []byte(`"abc\`), token.TokenString},
			{"escaped_string_and_newline", []byte("\"a\\nb\\\"c\\\\d\"\n"), token.TokenString},
			{"unterminated_interp", []byte(`$"hello {x`), token.TokenEOF},
			{"unterminated_interp_text", []byte(`$"hello`), token.TokenEOF},
			{"interp_with_escapes", []byte(`$"a\"b\nc {x} d"`), token.TokenInterpEnd},
			{"unclosed_block_comment", []byte("let x = 1 (* unclosed (* nested *)"), token.TokenEOF},
			{"line_comment_at_eof", []byte("let x = 1 // trailing"), token.TokenEOF},
			{"malformed_utf8_and_illegal", []byte{0xff, 0xfe, '`', '~', '\\', '\x00'}, token.TokenEOF},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				l := New(tc.src, nil)
				toks := l.ScanAll()
				if len(toks) == 0 || toks[len(toks)-1].Kind != token.TokenEOF {
					t.Fatalf("%s: expected TokenEOF terminator, got %v", tc.name, toks)
				}
				found := false
				for _, tk := range toks {
					if tk.Kind == tc.wantHas {
						found = true
						break
					}
				}
				if !found {
					t.Fatalf("%s: expected token %v in %v", tc.name, tc.wantHas, toks)
				}
			})
		}
	})

	t.Run("all_keywords_and_operators", func(t *testing.T) {
		src := []byte(`
module sig struct end open functor interface member new static override inherit
type of and as when with match function try finally raise exception
let rec mutable use in if then else elif
for to downto while do done
fun fn true false not lazy seq async yield yield! return return! do! let! use!
'a _
+ - * / % = == <> != < <= > >= && || :: := <- -> |> <| >> << .. ; : , . ?
( ) [ ] { } [| |] [< >] <@ @> (| |) :? & | !
`)
		l := New(src, nil)
		toks := l.ScanRaw()
		if len(toks) < 60 || toks[len(toks)-1].Kind != token.TokenEOF {
			t.Fatalf("unexpected token count %d", len(toks))
		}
	})

	t.Run("offside_brackets_tabs_and_continuations", func(t *testing.T) {
		src := []byte("let f x =\n\tlet y =\n\t\t(\n\t\t\tx +\n\t\t\t1\n\t\t)\n\tlet z = [\n\t\t1;\n\t\t2\n\t]\n\tlet a = [|\n\t\t3;\n\t\t4\n\t|]\n\tlet r = {\n\t\tk = 5\n\t}\n\tif y > 0\n\tthen\n\t\ty\n\t\t|> g\n\t\t+ 1\n\telse\n\t\t0")
		l := New(src, nil)
		toks := l.ScanAll()
		hasIndent, hasDedent := false, false
		for _, tk := range toks {
			if tk.Kind == token.TokenIndent {
				hasIndent = true
			}
			if tk.Kind == token.TokenDedent {
				hasDedent = true
			}
		}
		if !hasIndent || !hasDedent {
			t.Fatalf("expected INDENT and DEDENT tokens, got hasIndent=%v hasDedent=%v", hasIndent, hasDedent)
		}
	})
}
