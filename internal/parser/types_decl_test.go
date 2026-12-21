package parser

import (
	"testing"

	"fml/internal/ast"
	"fml/internal/token"
)

func TestParseDataTypes(t *testing.T) {
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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

func TestParseMutuallyRecursiveTypesAndTypeParams(t *testing.T) {
	t.Parallel()
	src := []byte(`
type Expr =
    | Lit of int
    | Add of Term * Term
and Term =
    | Num of int
    | Group of Expr

type Box 'a = { Val: 'a }
type Pair<T, 'b> = { First: T; Second: 'b }
type Opaque
type Empty() =
    member _.IsOk = true
type Nested = int list option
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 6 {
		t.Fatalf("expected 6 top-level type items, got %d", len(items))
	}
	// Mutually recursive type group is wrapped in KindBlock with FlagRec.
	recGroup := p.Arena.Get(ast.NodeID(items[0]))
	if recGroup.Kind != ast.KindBlock || recGroup.Flags&ast.FlagRec == 0 || recGroup.Right != 2 {
		t.Fatalf("expected recursive KindBlock with 2 types, got kind=%v flags=%d count=%d", recGroup.Kind, recGroup.Flags, recGroup.Right)
	}
	if got := p.Arena.Get(ast.NodeID(items[1])).Kind; got != ast.KindRecordType {
		t.Fatalf("item[1]: expected KindRecordType for Box 'a, got %v", got)
	}
	if got := p.Arena.Get(ast.NodeID(items[2])).Kind; got != ast.KindRecordType {
		t.Fatalf("item[2]: expected KindRecordType for Pair<T, 'b>, got %v", got)
	}
	if got := p.Arena.Get(ast.NodeID(items[3])).Kind; got != ast.KindMeasure {
		t.Fatalf("item[3]: expected KindMeasure for bare abstract type Opaque, got %v", got)
	}
	if got := p.Arena.Get(ast.NodeID(items[4])).Kind; got != ast.KindClass {
		t.Fatalf("item[4]: expected KindClass for Empty(), got %v", got)
	}
	if got := p.Arena.Get(ast.NodeID(items[5])).Kind; got != ast.KindTypeAlias {
		t.Fatalf("item[5]: expected KindTypeAlias for Nested, got %v", got)
	}
}
