package lexer

import (
	"testing"

	"fml/internal/token"
)

func TestOffside(t *testing.T) {
	src := []byte(`let calc x =
    let a = x + 1
    let b = a * 2
    b |> double
let next = 10
`)
	buf := make([]token.Token, 0, 128)
	l := New(src, buf)
	toks := l.ScanAll()

	var indentCount, dedentCount, semiCount int
	for _, tk := range toks {
		switch tk.Kind {
		case token.TokenIndent:
			indentCount++
		case token.TokenDedent:
			dedentCount++
		case token.TokenSemi:
			semiCount++
		}
	}

	if indentCount != 1 {
		t.Fatalf("expected 1 TokenIndent, got %d", indentCount)
	}
	if dedentCount != 1 {
		t.Fatalf("expected 1 TokenDedent, got %d", dedentCount)
	}
	if semiCount < 2 {
		t.Fatalf("expected at least 2 TokenSemi tokens inside indented block, got %d", semiCount)
	}

	allocs := testing.AllocsPerRun(100, func() {
		l.Reset(src, true)
		_ = l.ScanAll()
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op in off-side lexer, got %v", allocs)
	}
}

func TestOffsideLeadingNewlineAndBracketDedent(t *testing.T) {
	t.Parallel()
	// Leading newline exercises handleOffsideNewlineAt when prev == TokenEOF.
	// Closing ')' while inside an indented block exercises updateBracketDepth dedent flushing.
	src := []byte("\nlet x = (\n    let a =\n        1\n    a\n)\nlet y = 2\n")
	l := New(src, nil)
	toks := l.ScanAll()

	var indentCount, dedentCount int
	for _, tk := range toks {
		switch tk.Kind {
		case token.TokenIndent:
			indentCount++
		case token.TokenDedent:
			dedentCount++
		}
	}
	if indentCount == 0 || indentCount != dedentCount {
		t.Fatalf("expected balanced non-zero indents/dedents, got indent=%d dedent=%d", indentCount, dedentCount)
	}
	if toks[len(toks)-1].Kind != token.TokenEOF {
		t.Fatalf("expected TokenEOF terminator, got %v", toks[len(toks)-1].Kind)
	}
}

func TestOffsideNestedBracketInnerIndentClose(t *testing.T) {
	t.Parallel()
	// Closing ')' directly at an indented column forces updateBracketDepth to pop inner indents.
	src := []byte("let x = (\n    let a =\n        1)\n")
	l := New(src, nil)
	toks := l.ScanAll()

	var indentCount, dedentCount int
	for _, tk := range toks {
		switch tk.Kind {
		case token.TokenIndent:
			indentCount++
		case token.TokenDedent:
			dedentCount++
		}
	}
	if indentCount != 1 || dedentCount != 1 {
		t.Fatalf("expected 1 indent and 1 dedent, got indent=%d dedent=%d (toks=%v)", indentCount, dedentCount, toks)
	}
	// Verify TokenDedent is emitted right before TokenRParen.
	foundDedentBeforeRParen := false
	for i := 0; i+1 < len(toks); i++ {
		if toks[i].Kind == token.TokenDedent && toks[i+1].Kind == token.TokenRParen {
			foundDedentBeforeRParen = true
			break
		}
	}
	if !foundDedentBeforeRParen {
		t.Fatalf("expected TokenDedent immediately before TokenRParen, got %v", toks)
	}
}
