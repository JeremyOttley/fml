package parser

import (
	"testing"

	"fml/internal/ast"
	"fml/internal/token"
)

func TestParseDataTypes(t *testing.T) {
	src := []byte(`
let t = (1, "hello")
type Person = { Name: string; Age: int }
type Shape = Circle of float | Rect of float * float
let xs = [1; 2; 3]
let arr = [| 1; 2; 3 |]
let s = seq { 1 .. 10 }
let optSome = Some 5
let optNone = None
[<Measure>] type kg
let w = 5.0<kg>
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}

	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 10 {
		t.Fatalf("expected 10 items, got %d", len(items))
	}

	// Verify tuple, record type, DU type, list, array, seq, options, measure
	if p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[0])).Left)).Kind != ast.KindTuple {
		t.Fatalf("expected KindTuple")
	}
	if p.Arena.Get(ast.NodeID(items[1])).Kind != ast.KindRecordType {
		t.Fatalf("expected KindRecordType")
	}
	if p.Arena.Get(ast.NodeID(items[2])).Kind != ast.KindDUType {
		t.Fatalf("expected KindDUType")
	}
	if p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[3])).Left)).Kind != ast.KindList {
		t.Fatalf("expected KindList")
	}
	if p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[4])).Left)).Kind != ast.KindArray {
		t.Fatalf("expected KindArray")
	}
	if p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[5])).Left)).Kind != ast.KindSeq {
		t.Fatalf("expected KindSeq")
	}
	if p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[6])).Left)).Kind != ast.KindOption {
		t.Fatalf("expected KindOption for Some 5")
	}
	if p.Arena.Get(ast.NodeID(items[8])).Kind != ast.KindMeasure {
		t.Fatalf("expected KindMeasure for [<Measure>] type kg")
	}
	if p.Arena.Get(ast.NodeID(p.Arena.Get(ast.NodeID(items[9])).Left)).Kind != ast.KindMeasure {
		t.Fatalf("expected KindMeasure for 5.0<kg>")
	}
}

func TestParseTypeAliasesAndDisambiguation(t *testing.T) {
	src := []byte(`
type UserID = string
type Point = float * float
type Transform = Point -> Point
type Predicate<'a> = 'a -> bool
type AsyncResult<'a> = Async<Result<'a, string>>
type Status = Active
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 6 {
		t.Fatalf("expected 6 items, got %d", len(items))
	}
	for i := 0; i < 5; i++ {
		if got := p.Arena.Get(ast.NodeID(items[i])).Kind; got != ast.KindTypeAlias {
			t.Fatalf("item %d: expected KindTypeAlias, got %v", i, got)
		}
	}
	if got := p.Arena.Get(ast.NodeID(items[5])).Kind; got != ast.KindDUType {
		t.Fatalf("item 5 (single-case nullary DU): expected KindDUType, got %v", got)
	}
}

func TestParseExceptionDeclarations(t *testing.T) {
	src := []byte(`
exception EmptyStack
exception NotFound of string
exception HttpError of int * string
exception ValidationFailed of string list
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 4 {
		t.Fatalf("expected 4 exception declarations, got %d", len(items))
	}

	want := []struct {
		name       string
		hasPayload bool
		payKind    ast.NodeKind
	}{
		{"EmptyStack", false, 0},
		{"NotFound", true, ast.KindTypeIdent},
		{"HttpError", true, ast.KindTypeTuple},
		{"ValidationFailed", true, ast.KindTypeApp},
	}

	for i, w := range want {
		n := p.Arena.Get(ast.NodeID(items[i]))
		if n.Kind != ast.KindExceptionDecl {
			t.Fatalf("item %d: expected KindExceptionDecl, got %v", i, n.Kind)
		}
		gotName := p.Arena.Strings.String(token.StringID(n.Data))
		if gotName != w.name {
			t.Fatalf("item %d: expected name %q, got %q", i, w.name, gotName)
		}
		if w.hasPayload {
			if n.Left == 0 {
				t.Fatalf("item %d (%s): expected payload type node", i, w.name)
			}
			pk := p.Arena.Get(ast.NodeID(n.Left)).Kind
			if pk != w.payKind {
				t.Fatalf("item %d (%s): expected payload kind %v, got %v", i, w.name, w.payKind, pk)
			}
		} else if n.Left != 0 {
			t.Fatalf("item %d (%s): expected nil payload for nullary exception", i, w.name)
		}
	}
}
