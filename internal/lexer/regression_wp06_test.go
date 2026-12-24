package lexer

import (
	"strings"
	"testing"

	"fml/internal/token"
)

func hasIllegalToken(toks []token.Token) bool {
	for _, tk := range toks {
		if tk.Kind == token.TokenIllegal {
			return true
		}
	}
	return false
}

func TestFE11_UnterminatedStringsAndBlockComments(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		src  string
	}{
		{"unterminated_string", `let s = "unterminated`},
		{"unterminated_string_trailing_backslash", `let s = "abc\`},
		{"unterminated_triple_string", "let s = \"\"\"unterminated\nline2"},
		{"unterminated_verbatim_string", `let s = @"unterminated`},
		{"unterminated_verbatim_doubled_quote", `let s = @"abc""`},
		{"unterminated_interp_string", `let s = $"hello`},
		{"unterminated_interp_after_hole", `let s = $"hello {x} world`},
		{"unterminated_block_comment", `let x = 1 (* unclosed comment`},
		{"unterminated_nested_block_comment", `let x = 1 (* outer (* inner *) still open`},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			l := New([]byte(tc.src), nil)
			toks := l.ScanAll()
			if !hasIllegalToken(toks) {
				t.Fatalf("expected TokenIllegal for %s (%q), got tokens: %v", tc.name, tc.src, toks)
			}
		})
	}
}

func TestFE12_DeepNestingNoSilentOverflow(t *testing.T) {
	t.Parallel()

	t.Run("deep_parens_over_64", func(t *testing.T) {
		const depth = 80
		src := "let x = " + strings.Repeat("(", depth) + "\n    let a =\n        1\n    a" + strings.Repeat(")", depth) + "\nlet y = 2\n"
		l := New([]byte(src), nil)
		toks := l.ScanAll()
		var indents, dedents int
		for _, tk := range toks {
			switch tk.Kind {
			case token.TokenIndent:
				indents++
			case token.TokenDedent:
				dedents++
			case token.TokenIllegal:
				t.Fatalf("unexpected TokenIllegal in deep parens: %v", tk)
			}
		}
		if indents == 0 || indents != dedents {
			t.Fatalf("expected balanced indents/dedents with >64 parens, got indent=%d dedent=%d", indents, dedents)
		}
	})

	t.Run("deep_indents_over_64", func(t *testing.T) {
		const depth = 72
		var b strings.Builder
		for i := 0; i < depth; i++ {
			b.WriteString(strings.Repeat(" ", i*2))
			b.WriteString("let f =\n")
		}
		b.WriteString(strings.Repeat(" ", depth*2))
		b.WriteString("1\n")
		l := New([]byte(b.String()), nil)
		toks := l.ScanAll()
		var indents, dedents int
		for _, tk := range toks {
			switch tk.Kind {
			case token.TokenIndent:
				indents++
			case token.TokenDedent:
				dedents++
			}
		}
		if indents != depth || dedents != depth {
			t.Fatalf("expected %d indents and %d dedents, got indent=%d dedent=%d", depth, depth, indents, dedents)
		}
	})

	t.Run("deep_interpolated_strings_over_16", func(t *testing.T) {
		const depth = 20
		src := strings.Repeat(`$"a{`, depth) + "1" + strings.Repeat(`}b"`, depth)
		l := New([]byte(src), nil)
		toks := l.ScanAll()
		var starts, ends int
		for _, tk := range toks {
			switch tk.Kind {
			case token.TokenInterpStart:
				starts++
			case token.TokenInterpEnd:
				ends++
			case token.TokenIllegal:
				t.Fatalf("unexpected TokenIllegal in deeply nested interp string: %v", tk)
			}
		}
		if starts != depth || ends != depth {
			t.Fatalf("expected %d InterpStart and %d InterpEnd, got start=%d end=%d", depth, depth, starts, ends)
		}
	})
}

func TestFE12_OffsideContinuationSets(t *testing.T) {
	t.Parallel()

	noSemiCases := []struct {
		name string
		src  string
	}{
		{"cons_prev", "let xs = 1 ::\n[2; 3]"},
		{"cons_start", "let xs = 1\n:: [2; 3]"},
		{"append_prev", "let xs = [1] @\n[2]"},
		{"append_start", "let xs = [1]\n@ [2]"},
		{"percent_prev", "let r = 10 %\n3"},
		{"percent_start", "let r = 10\n% 3"},
		{"caret_prev", "let s = \"a\" ^\n\"b\""},
		{"caret_start", "let s = \"a\"\n^ \"b\""},
		{"eq_prev", "let b = 1 ==\n2"},
		{"neq_prev", "let b = 1 <>\n2"},
		{"lt_prev", "let b = 1 <\n2"},
		{"le_prev", "let b = 1 <=\n2"},
		{"gt_start", "let b = 1\n> 2"},
		{"ge_prev", "let b = 1 >=\n2"},
		{"mutate_prev", "x <-\n1"},
		{"elif_prev", "if a then 1 elif\nb then 2 else 3"},
		{"try_prev", "try\n1 with | _ -> 0"},
		{"finally_prev", "try 1 finally\n()"},
	}

	for _, tc := range noSemiCases {
		t.Run(tc.name, func(t *testing.T) {
			l := New([]byte(tc.src), nil)
			toks := l.ScanAll()
			for _, tk := range toks {
				if tk.Kind == token.TokenSemi {
					t.Fatalf("unexpected spurious TokenSemi for %s (%q): %v", tc.name, tc.src, toks)
				}
			}
		})
	}

	// Ensure `try` CAN still start a new statement on the next line (must emit TokenSemi).
	t.Run("try_starts_new_stmt", func(t *testing.T) {
		src := "let x = 1\ntry x with | _ -> 0\n"
		l := New([]byte(src), nil)
		toks := l.ScanAll()
		foundSemi := false
		for _, tk := range toks {
			if tk.Kind == token.TokenSemi {
				foundSemi = true
				break
			}
		}
		if !foundSemi {
			t.Fatalf("expected TokenSemi before `try` starting a new statement, got: %v", toks)
		}
	})

	// Ensure `let mass = 12.5<kg>\nmass` DOES emit TokenSemi (measure closing '>').
	t.Run("measure_gt_emits_semi", func(t *testing.T) {
		src := "let mass = 12.5<kg>\nmass\n"
		l := New([]byte(src), nil)
		toks := l.ScanAll()
		foundSemi := false
		for _, tk := range toks {
			if tk.Kind == token.TokenSemi {
				foundSemi = true
				break
			}
		}
		if !foundSemi {
			t.Fatalf("expected TokenSemi after measure literal 12.5<kg>, got: %v", toks)
		}
	})
}

func TestFE12_InterpFormatNewlineAndEOF(t *testing.T) {
	t.Parallel()
	cases := []string{
		"let s = $\"val={x:0.0\n}\"",
		`let s = $"val={x:0.0`,
	}
	for _, src := range cases {
		l := New([]byte(src), nil)
		toks := l.ScanAll()
		if !hasIllegalToken(toks) {
			t.Fatalf("expected TokenIllegal for malformed interp format spec %q, got %v", src, toks)
		}
	}
}

func TestFE20_EmptyBaseLiteralsLineSaturationAndCharEscapes(t *testing.T) {
	t.Parallel()

	for _, bad := range []string{"0x_", "0X_", "0b_", "0B_", "0o_", "0O_", "0x___", "0b__", "0o__"} {
		l := New([]byte(bad), nil)
		toks := l.ScanRaw()
		if len(toks) < 1 || toks[0].Kind != token.TokenIllegal {
			t.Fatalf("expected TokenIllegal for empty base literal %q, got %v", bad, toks)
		}
	}

	for _, good := range []string{"0xFF", "0x1_A", "0b10_10", "0o7_55"} {
		l := New([]byte(good), nil)
		toks := l.ScanRaw()
		if len(toks) < 1 || toks[0].Kind != token.TokenInt {
			t.Fatalf("expected TokenInt for valid base literal %q, got %v", good, toks)
		}
	}

	// Verify line numbers saturate at uint16 max instead of wrapping to 0.
	manyLines := strings.Repeat("\n", 66000) + "let x = 1"
	l := New([]byte(manyLines), nil)
	toks := l.ScanRaw()
	if len(toks) < 2 {
		t.Fatalf("expected tokens after 66000 newlines, got %v", toks)
	}
	if toks[0].Line == 0 || toks[0].Line != 65535 {
		t.Fatalf("expected saturated line 65535 after 66000 newlines, got %d", toks[0].Line)
	}

	// Verify char literals with \0, \xNN, \uNNNN lex as TokenString.
	for _, chLit := range []string{`'\0'`, `'\x41'`, `'\u0041'`} {
		l := New([]byte(chLit), nil)
		toks := l.ScanRaw()
		if len(toks) != 2 || toks[0].Kind != token.TokenString {
			t.Fatalf("expected TokenString for char literal %s, got %v", chLit, toks)
		}
	}
}
