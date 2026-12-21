package parser

import (
	"testing"

	"fml/internal/ast"
	"fml/internal/token"
)

func TestParseControlModulesAndMetaprogramming(t *testing.T) {
	t.Parallel()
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
	t.Parallel()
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

func TestParseModuleSignaturesAndConstraints(t *testing.T) {
	t.Parallel()
	src := []byte(`
module type COUNTER = sig
    type t
    val create : unit -> t
    val increment : t -> int -> t
    val read : t -> int
end

module type STACK = sig
    type t<'a>
    type size = int
    val empty : unit -> t<'a>
    val push : 'a -> t<'a> -> t<'a>
end

module Counter : COUNTER =
    type t = { count: int }
    let validateStep step = if step <= 0 then 1 else step
    let create () = { count = 0 }
    let increment c step = { count = c.count + (validateStep step) }
    let read c = c.count

module InlineMod : sig
    type secret
    val make : int -> secret
end = struct
    type secret = int
    let make x = x
end

module MakeBox (X: COUNTER) : COUNTER = struct
    type t = X.t
    let create () = X.create ()
    let increment c s = X.increment c s
    let read c = X.read c
end
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 5 {
		t.Fatalf("expected 5 top-level declarations, got %d", len(items))
	}

	// 1. Named signature COUNTER
	sig1 := p.Arena.Get(ast.NodeID(items[0]))
	if sig1.Kind != ast.KindSig {
		t.Fatalf("expected KindSig, got %v", sig1.Kind)
	}
	if got := p.Arena.Strings.String(token.StringID(sig1.Data)); got != "COUNTER" {
		t.Fatalf("expected signature name COUNTER, got %q", got)
	}
	specs1 := p.Arena.ExtraSlice(sig1.Left, sig1.Right)
	if len(specs1) != 4 {
		t.Fatalf("expected 4 specs in COUNTER, got %d", len(specs1))
	}
	tSpec := p.Arena.Get(ast.NodeID(specs1[0]))
	if tSpec.Kind != ast.KindTypeAlias || tSpec.Flags&ast.FlagAbstract == 0 || tSpec.Left != 0 {
		t.Fatalf("expected abstract KindTypeAlias for `type t`, got kind=%v flags=%d left=%d", tSpec.Kind, tSpec.Flags, tSpec.Left)
	}
	valSpec := p.Arena.Get(ast.NodeID(specs1[1]))
	if valSpec.Kind != ast.KindValDecl {
		t.Fatalf("expected KindValDecl for `val create`, got %v", valSpec.Kind)
	}

	// 2. Named signature STACK with parameterized abstract type and transparent alias
	sig2 := p.Arena.Get(ast.NodeID(items[1]))
	if sig2.Kind != ast.KindSig || sig2.Right != 4 {
		t.Fatalf("expected KindSig STACK with 4 specs, got kind=%v count=%d", sig2.Kind, sig2.Right)
	}
	specs2 := p.Arena.ExtraSlice(sig2.Left, sig2.Right)
	paramSpec := p.Arena.Get(ast.NodeID(specs2[0]))
	if paramSpec.Kind != ast.KindTypeAlias || paramSpec.Flags&ast.FlagAbstract == 0 || paramSpec.Right == 0 {
		t.Fatalf("expected parameterized abstract type t<'a>, got kind=%v flags=%d right=%d", paramSpec.Kind, paramSpec.Flags, paramSpec.Right)
	}
	transSpec := p.Arena.Get(ast.NodeID(specs2[1]))
	if transSpec.Kind != ast.KindTypeAlias || transSpec.Flags&ast.FlagAbstract != 0 || transSpec.Left == 0 {
		t.Fatalf("expected transparent alias `type size = int`, got kind=%v flags=%d left=%d", transSpec.Kind, transSpec.Flags, transSpec.Left)
	}

	// 3. Constrained offside module Counter : COUNTER
	mod1 := p.Arena.Get(ast.NodeID(items[2]))
	if mod1.Kind != ast.KindModule || mod1.Right == 0 {
		t.Fatalf("expected constrained KindModule, got kind=%v right=%d", mod1.Kind, mod1.Right)
	}
	sigRef := p.Arena.Get(ast.NodeID(mod1.Right))
	if sigRef.Kind != ast.KindIdent || p.Arena.Strings.String(token.StringID(sigRef.Data)) != "COUNTER" {
		t.Fatalf("expected KindIdent COUNTER constraint, got kind=%v name=%q", sigRef.Kind, p.Arena.Strings.String(token.StringID(sigRef.Data)))
	}

	// 4. Inline anonymous signature constraint + struct...end body
	mod2 := p.Arena.Get(ast.NodeID(items[3]))
	if mod2.Kind != ast.KindModule || mod2.Right == 0 {
		t.Fatalf("expected inline-constrained KindModule, got kind=%v right=%d", mod2.Kind, mod2.Right)
	}
	inlineSig := p.Arena.Get(ast.NodeID(mod2.Right))
	if inlineSig.Kind != ast.KindSig || inlineSig.Data != 0 || inlineSig.Right != 2 {
		t.Fatalf("expected anonymous KindSig with 2 specs, got kind=%v data=%d count=%d", inlineSig.Kind, inlineSig.Data, inlineSig.Right)
	}

	// 5. Functor with return signature constraint
	functor := p.Arena.Get(ast.NodeID(items[4]))
	if functor.Kind != ast.KindFunctor {
		t.Fatalf("expected KindFunctor, got %v", functor.Kind)
	}
	paramNode := p.Arena.Get(ast.NodeID(functor.Left))
	if paramNode.Right == 0 {
		t.Fatalf("expected functor output signature node in paramNode.Right")
	}
}

func TestParseFunctorExpressionSyntax(t *testing.T) {
	t.Parallel()
	src := []byte(`
module MakeEq = functor (Ord: COMPARABLE) -> struct
    let eq a b = (Ord.compare a b) == 0
end

module MakeSealed = functor (Ord: COMPARABLE) : EQ ->
    let eq a b = (Ord.compare a b) == 0
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 2 {
		t.Fatalf("expected 2 functor declarations, got %d", len(items))
	}
	f1 := p.Arena.Get(ast.NodeID(items[0]))
	if f1.Kind != ast.KindFunctor || p.Arena.Strings.String(token.StringID(f1.Data)) != "MakeEq" {
		t.Fatalf("expected KindFunctor MakeEq, got kind=%v name=%q", f1.Kind, p.Arena.Strings.String(token.StringID(f1.Data)))
	}
	p1 := p.Arena.Get(ast.NodeID(f1.Left))
	if p.Arena.Strings.String(token.StringID(p1.Data)) != "Ord" || p.Arena.Strings.String(token.StringID(p1.Left)) != "COMPARABLE" {
		t.Fatalf("unexpected functor param metadata: name=%q sig=%q", p.Arena.Strings.String(token.StringID(p1.Data)), p.Arena.Strings.String(token.StringID(p1.Left)))
	}
	f2 := p.Arena.Get(ast.NodeID(items[1]))
	if f2.Kind != ast.KindFunctor || p.Arena.Get(ast.NodeID(f2.Left)).Right == 0 {
		t.Fatalf("expected sealed KindFunctor MakeSealed with output signature")
	}
}

func TestParseElifTryFinallyBuildersAndFunctorApp(t *testing.T) {
	t.Parallel()
	src := []byte(`
let grade x =
    if x >= 90 then "A"
    elif x >= 80 then "B"
    elif x >= 70 then "C"
    else "F"

let safeOp () =
    try risky ()
    with | _ -> 0
    finally cleanup ()

for i = 10 downto 1 do step i

let custom = myBuilder {
    let! a = getA ()
    yield a
    yield! more ()
    return! finish a
}

let recArg = apply { X = 1; Y = 2 }
let recUpd = apply { r with X = 3 }
let objArg = apply { new IPrintable with member _.Print() = () }

module type INDENTED =
    sig
        val mutable count : int
        exception BadArg of string
    end

module IntMap = MakeMap(IntOrd)
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 9 {
		t.Fatalf("expected 9 top-level items, got %d", len(items))
	}

	// Verify try ... with ... finally wraps KindTryWith inside KindTryFinally.
	safeLet := p.Arena.Get(ast.NodeID(items[1]))
	safeLam := p.Arena.Get(ast.NodeID(safeLet.Left))
	tryFin := p.Arena.Get(ast.NodeID(safeLam.Right))
	if tryFin.Kind != ast.KindTryFinally || p.Arena.Get(ast.NodeID(tryFin.Left)).Kind != ast.KindTryWith {
		t.Fatalf("expected KindTryFinally(KindTryWith), got %v(%v)", tryFin.Kind, p.Arena.Get(ast.NodeID(tryFin.Left)).Kind)
	}

	// Verify custom computation expression parsed as KindCompExpr.
	customLet := p.Arena.Get(ast.NodeID(items[3]))
	if p.Arena.Get(ast.NodeID(customLet.Left)).Kind != ast.KindCompExpr {
		t.Fatalf("expected KindCompExpr for myBuilder { ... }, got %v", p.Arena.Get(ast.NodeID(customLet.Left)).Kind)
	}

	// Verify record/update/object args after identifier parsed as KindApply, not KindCompExpr.
	for _, idx := range []int{4, 5, 6} {
		letN := p.Arena.Get(ast.NodeID(items[idx]))
		if p.Arena.Get(ast.NodeID(letN.Left)).Kind != ast.KindApply {
			t.Fatalf("item[%d]: expected KindApply, got %v", idx, p.Arena.Get(ast.NodeID(letN.Left)).Kind)
		}
	}

	// Verify indented signature with val mutable and exception.
	sigN := p.Arena.Get(ast.NodeID(items[7]))
	if sigN.Kind != ast.KindSig || sigN.Right != 2 {
		t.Fatalf("expected KindSig with 2 specs, got kind=%v count=%d", sigN.Kind, sigN.Right)
	}

	// Verify functor application `module IntMap = MakeMap(IntOrd)`.
	appMod := p.Arena.Get(ast.NodeID(items[8]))
	if appMod.Kind != ast.KindModule || p.Arena.Get(ast.NodeID(appMod.Left)).Kind != ast.KindApply {
		t.Fatalf("expected KindModule wrapping KindApply, got %v(%v)", appMod.Kind, p.Arena.Get(ast.NodeID(appMod.Left)).Kind)
	}

	// Error recovery inside signature block with unexpected token.
	if _, _, err := ParseSource([]byte("module type Bad = sig 123 val x : int end"), nil); err == nil {
		t.Fatalf("expected parse error for unexpected token in module signature")
	}
}
