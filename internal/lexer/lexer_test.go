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
