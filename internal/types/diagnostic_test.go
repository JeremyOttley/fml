package types

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
)

func TestSourceDiagnosticsWithLineColAndCarets(t *testing.T) {
	t.Parallel()
	src := []byte(`let x = 10
let y = "hello"
let bad = x + y
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	_, err = chk.Infer(root)
	if err == nil {
		t.Fatalf("expected type error on x + y")
	}
	msg := err.Error()
	if !strings.Contains(msg, "--> line 3") || !strings.Contains(msg, "let bad = x + y") || !strings.Contains(msg, "^") {
		t.Fatalf("expected rich diagnostic with line 3, source snippet, and caret underline; got:\n%s", msg)
	}
}

func TestM2F08ExtractSourceLineAndSinglePassDiagnostic(t *testing.T) {
	t.Parallel()

	t.Run("extractSourceLine_edge_cases", func(t *testing.T) {
		t.Parallel()
		cases := []struct {
			name    string
			src     string
			line    int
			want    string
			wantOK  bool
		}{
			{"first_line", "a\nb\nc", 1, "a", true},
			{"middle_line", "a\nb\nc", 2, "b", true},
			{"last_line_no_nl", "a\nb\nc", 3, "c", true},
			{"oob_no_nl", "a\nb\nc", 4, "", false},
			{"trailing_empty_line", "a\nb\n", 3, "", true},
			{"oob_with_nl", "a\nb\n", 4, "", false},
			{"zero_line", "a\nb", 0, "", false},
			{"negative_line", "a\nb", -2, "", false},
			{"empty_middle", "a\n\nc", 2, "", true},
		}
		for _, tc := range cases {
			got, ok := extractSourceLine([]byte(tc.src), tc.line)
			if ok != tc.wantOK || got != tc.want {
				t.Errorf("%s: extractSourceLine(%q, %d) = (%q, %v), want (%q, %v)",
					tc.name, tc.src, tc.line, got, ok, tc.want, tc.wantOK)
			}
		}
	})

	t.Run("deep_nested_error_in_large_file", func(t *testing.T) {
		t.Parallel()
		var sb strings.Builder
		for i := 0; i < 400; i++ {
			fmt.Fprintf(&sb, "let v%d = %d\n", i, i)
		}
		sb.WriteString("let deep = ")
		for i := 0; i < 20; i++ {
			sb.WriteString("if true then ")
		}
		sb.WriteString("1 + \"boom\"")
		for i := 0; i < 20; i++ {
			sb.WriteString(" else 0")
		}
		sb.WriteString("\n")
		src := []byte(sb.String())

		p, root, err := parser.ParseSource(src, nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		chk.AttachSource(p.Source(), p.Tokens())
		_, err = chk.Infer(root)
		if err == nil {
			t.Fatalf("expected type error on deeply nested 1 + \"boom\"")
		}
		msg := err.Error()
		if !strings.Contains(msg, "--> line 401") || !strings.Contains(msg, "^") {
			t.Fatalf("expected caret diagnostic at line 401, got:\n%s", msg)
		}
		// Ensure wrapper does not leak when no source is attached.
		chkNoSrc := NewChecker(p.Arena, nil)
		chkNoSrc.AST.Sources.Files = nil
		_, errNoSrc := chkNoSrc.Infer(root)
		if errNoSrc == nil {
			t.Fatalf("expected type error without source")
		}
		var de *diagNodeError
		if errors.As(errNoSrc, &de) {
			t.Fatalf("internal diagNodeError wrapper leaked from Infer")
		}
	})
}

func BenchmarkFormatDiagnosticM2F08(b *testing.B) {
	var sb strings.Builder
	for i := 0; i < 500; i++ {
		fmt.Fprintf(&sb, "let lineVar%d = %d + 1\n", i, i)
	}
	sb.WriteString("let bad = 1 + \"oops\"\n")
	src := []byte(sb.String())

	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		b.Fatal(err)
	}
	// Find the last KindInfix node (1 + "oops").
	errNode := ast.NoNode
	for i := len(p.Arena.Nodes) - 1; i >= 1; i-- {
		if p.Arena.Nodes[i].Kind == ast.KindInfix {
			errNode = ast.NodeID(i)
			break
		}
	}
	if errNode == ast.NoNode {
		b.Fatal("expected KindInfix node")
	}
	chk := NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	baseErr := errors.New("type mismatch: cannot unify int with string")

	b.Run("LargeFile500Lines_FormatDiagnostic", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if out := chk.FormatDiagnostic(errNode, baseErr); out == nil {
				b.Fatal("expected non-nil error")
			}
		}
	})

	b.Run("LargeFile500Lines_InferError", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			c := NewChecker(p.Arena, nil)
			c.AttachSource(p.Source(), p.Tokens())
			if _, err := c.Infer(root); err == nil {
				b.Fatal("expected type error")
			}
		}
	})
}
