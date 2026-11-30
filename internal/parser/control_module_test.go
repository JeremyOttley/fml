package parser

import (
	"testing"

	"fml/internal/ast"
)

func TestParseControlModulesAndMetaprogramming(t *testing.T) {
	src := []byte(`
namespace MyCompany.Project
module MyModule
open System.Collections.Generic

let b = if x > 0 then "positive" else "non-positive"
for x in xs do printfn "%d" x
for i = 1 to 10 do step i
while x > 0 do x <- x - 1
try riskyOp () with | :? System.Exception -> 0
try work () finally cleanup ()

type MyClass(x: int) = member _.X = x
type IPrintable = abstract member Print: unit -> unit
let obj = { new IPrintable with member _.Print() = () }
type System.Int32 with member this.IsEven = this % 2 == 0

let wf = async {
    let! x = fetch ()
    do! log x
    use! r = acquire ()
    return x
}

module MakeSet (Ord: COMPARABLE) =
    let empty = []

let q = <@ 1 + 1 @>
type DB = SqlDataProvider<...>
[<CLIMutable>]
type Row = { Id: int }
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) < 16 {
		t.Fatalf("expected at least 16 top-level constructs, got %d", len(items))
	}

	seen := make(map[ast.NodeKind]bool)
	for i := 1; i < len(p.Arena.Nodes); i++ {
		seen[p.Arena.Nodes[i].Kind] = true
	}

	required := []ast.NodeKind{
		ast.KindNamespace,
		ast.KindModule,
		ast.KindOpen,
		ast.KindIf,
		ast.KindForIn,
		ast.KindForTo,
		ast.KindWhile,
		ast.KindTryWith,
		ast.KindTryFinally,
		ast.KindClass,
		ast.KindInterface,
		ast.KindObjExpr,
		ast.KindTypeExt,
		ast.KindCompExpr,
		ast.KindBindBang,
		ast.KindReturn,
		ast.KindFunctor,
		ast.KindQuote,
		ast.KindTypeProvider,
		ast.KindAttr,
	}
	for _, k := range required {
		if !seen[k] {
			t.Fatalf("missing expected AST NodeKind %v in parsed arena", k)
		}
	}
}

func TestParseStructModuleInheritValAndOptionalParam(t *testing.T) {
	src := []byte(`
module MathStruct = struct
    let double x = x * 2
    let triple x = x * 3
end

type Child(x: int) =
    inherit Base(x)
    val mutable count : int
    member _.Get (?offset: int) = x + offset
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 2 {
		t.Fatalf("expected 2 top-level declarations, got %d", len(items))
	}
	modNode := p.Arena.Get(ast.NodeID(items[0]))
	if modNode.Kind != ast.KindModule {
		t.Fatalf("expected KindModule, got %v", modNode.Kind)
	}
	bodyBlock := p.Arena.Get(ast.NodeID(modNode.Left))
	if bodyBlock.Kind != ast.KindBlock || bodyBlock.Right != 2 {
		t.Fatalf("expected KindBlock with 2 statements inside struct...end, got kind=%v count=%d", bodyBlock.Kind, bodyBlock.Right)
	}
	clsNode := p.Arena.Get(ast.NodeID(items[1]))
	if clsNode.Kind != ast.KindClass {
		t.Fatalf("expected KindClass, got %v", clsNode.Kind)
	}
	memBlock := p.Arena.Get(ast.NodeID(clsNode.Right))
	if memBlock.Right != 3 {
		t.Fatalf("expected 3 class members (inherit, val, member), got %d", memBlock.Right)
	}
}
