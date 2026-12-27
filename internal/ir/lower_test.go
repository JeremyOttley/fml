package ir

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func TestLowerDesugar(t *testing.T) {
	t.Parallel()
	src := []byte(`
let nested =
    let a = 1 in
    let b = 2 in
    a + b
let inc x = x + 1
let dbl x = x * 2
let comp = inc >> dbl
let piped = 10 |> comp
let wf = async {
    let! v = Async.Return piped
    return v + 1
}
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}

	prog := Lower(p.Arena, chk.Types, root)
	if prog.Root == NoInstr || len(prog.Instrs) == 0 {
		t.Fatalf("expected non-empty lowered IR program")
	}

	var hasApp, hasFn, hasLet bool
	for _, ins := range prog.Instrs {
		switch ins.Kind {
		case IRApp:
			hasApp = true
		case IRFn:
			hasFn = true
		case IRLet:
			hasLet = true
		}
	}
	if !hasApp || !hasFn || !hasLet {
		t.Fatalf("expected desugared IRApp, IRFn, and IRLet instructions in lowered program")
	}
}

func TestLowerModuleSignatureFiltersPrivateExports(t *testing.T) {
	t.Parallel()
	src := []byte(`
module type COUNTER = sig
    type t
    val create : unit -> t
    val increment : t -> int -> t
    val read : t -> int
end

module Counter : COUNTER = struct
    type t = { count: int }
    let validateStep step = if step <= 0 then 1 else step
    let secretFactor = 10
    let create () = { count = 0 }
    let increment c step = { count = c.count + (validateStep step) }
    let read c = c.count
end

let c = Counter.create ()
let c2 = Counter.increment c 5
Counter.read c2
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)

	// Find the module AllocRecord for Counter and verify private bindings are omitted.
	foundCounterRec := false
	for _, ins := range prog.Instrs {
		if ins.Kind == IRAlloc && ins.SubOp == AllocRecord {
			kv := prog.Extra[ins.Arg0 : ins.Arg0+ins.Arg1]
			fields := make(map[string]bool)
			for i := 0; i+1 < len(kv); i += 2 {
				fields[prog.Strings.String(token.StringID(kv[i]))] = true
			}
			if fields["create"] && fields["increment"] && fields["read"] {
				foundCounterRec = true
				if fields["validateStep"] || fields["secretFactor"] {
					t.Fatalf("expected private bindings to be filtered from module record, got fields=%v", fields)
				}
				if len(fields) != 3 {
					t.Fatalf("expected exactly 3 exported fields, got %v", fields)
				}
			}
		}
	}
	if !foundCounterRec {
		t.Fatalf("did not find filtered AllocRecord for Counter module")
	}
}

func lowerChecked(t *testing.T, src string, baseDir string) *Program {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v\nsource:\n%s", err, src)
	}
	chk := types.NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	if baseDir != "" {
		chk.BaseDir = baseDir
	}
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v\nsource:\n%s", err, src)
	}
	prog := Lower(p.Arena, chk.Types, root)
	if prog.Root == NoInstr || len(prog.Instrs) == 0 {
		t.Fatalf("expected non-empty IR program")
	}
	return prog
}

func TestLowerAllLanguageConstructs(t *testing.T) {
	t.Parallel()
	t.Run("open_modules_functors_and_aliases", func(t *testing.T) {
		src := `
module type ADDABLE = sig
    val base : int
end
module Five : ADDABLE = struct
    let base = 5
end
module MakeAdder (X : ADDABLE) = struct
    let add n = X.base + n
end
module Adder = MakeAdder(Five)
module AliasAdder = Adder
open AliasAdder
add 37
`
		prog := lowerChecked(t, src, "")
		hasFieldLoad := false
		for _, ins := range prog.Instrs {
			if ins.Kind == IRLoad && ins.SubOp == LoadRecordField {
				hasFieldLoad = true
			}
		}
		if !hasFieldLoad {
			t.Fatalf("expected LoadField instructions for module/functor/open lowering")
		}
	})

	t.Run("quotations_and_interpolated_strings", func(t *testing.T) {
		src := `
let q1 = <@ let a = 1 in (fn x -> a + x) 2 @>
let q2 = <@ () @>
let q3 = <@ 3.14 @>
let q4 = <@ true @>
let q5 = <@ "str" @>
let n = 42
let f = 3.14159
let msg = $"n={n}, f={f:0.00}, lit={{ok}}"
msg
`
		prog := lowerChecked(t, src, "")
		hasADT, hasSprintf := false, false
		for _, ins := range prog.Instrs {
			if ins.Kind == IRAlloc && ins.SubOp == AllocADT {
				hasADT = true
			}
			if ins.Kind == IRPrim && ins.SubOp == PrimSprintf {
				hasSprintf = true
			}
		}
		if !hasADT || !hasSprintf {
			t.Fatalf("expected AllocADT for quotes and PrimSprintf for interpolation; adt=%v sprintf=%v", hasADT, hasSprintf)
		}
	})

	t.Run("type_providers_json_csv_env", func(t *testing.T) {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "cfg.json"), []byte(`{"host":"localhost","port":8080}`), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "rows.csv"), []byte("name,val\na,1\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "app.env"), []byte("PORT=8080\nDEBUG=true\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		src := fmt.Sprintf(`
type Cfg = JsonProvider<"cfg.json">
type Rows = CsvProvider<"rows.csv">
type AppEnv = EnvProvider<"app.env">
let c = Cfg.Load %q
let r = Rows.Load %q
let e = AppEnv.Load %q
c.port + e.PORT + (List.length r)
`, filepath.Join(dir, "cfg.json"), filepath.Join(dir, "rows.csv"), filepath.Join(dir, "app.env"))
		prog := lowerChecked(t, src, dir)
		if len(prog.Instrs) < 10 {
			t.Fatalf("expected lowered type provider instructions, got %d", len(prog.Instrs))
		}
	})

	t.Run("classes_interfaces_objexpr_and_type_extensions", func(t *testing.T) {
		src := `
type IGreeter =
    abstract member Greet : string -> string

type Base(seed: int) =
    member _.Seed = seed

type Box(init: int) =
    inherit Base(init)
    val mutable count : int
    val label : string
    val flag : bool
    val ratio : float
    member this.Get () = this.Seed + this.count
    member this.Set x = this.count <- x

type Point = { X: int; Y: int }
type Point with
    member this.Sum () = this.X + this.Y

let b = Box 10
b.Set 5
let g = { new IGreeter with member _.Greet name = "hi " + name }
let p = { X = 3; Y = 4 }
let _s = g.Greet "fml"
b.Get () + p.Sum ()
`
		prog := lowerChecked(t, src, "")
		hasRec := false
		for _, ins := range prog.Instrs {
			if ins.Kind == IRAlloc && ins.SubOp == AllocRecord {
				hasRec = true
			}
		}
		if !hasRec {
			t.Fatalf("expected AllocRecord for classes/objexpr/type extensions")
		}
	})

	t.Run("refutable_let_diagnostics_mutables_loops_try_seq_async_closures", func(t *testing.T) {
		src := `
exception Boom of string
type Rec = { mutable Count: int; Tag: string }

let rec even n = if n = 0 then true else odd (n - 1)
and odd n = if n = 0 then false else even (n - 1)

let optAdd ?step x =
    let d = Option.defaultValue 1 step
    x + d

let Some unwrapped = Some 10
let (a, b) = (1, 2)
let arr = [| 10; 20; 30 |]
Array.set arr 0 99
let r = { Count = 1; Tag = "ok" }
r.Count <- 5
let r2 = { r with Tag = "next" }
let mutable total = unwrapped + a + b + (Array.get arr 0) + r2.Count

for i = 1 to 3 do
    total <- total + i
for j = 3 downto 1 do
    total <- total + j
for k in [1; 2] do
    total <- total + k
while total < 130 do
    total <- total + 1

let handled =
    try
        if false then raise (Boom "x") else total
    with
    | Boom _ -> -1

let finallyVal =
    try
        handled
    finally
        total <- total + 0

let lz = fn () -> finallyVal + optAdd () 5 + optAdd 2 5 + optAdd (Some 3) 5
let s = seq {
    yield 1
    yield 2
}
let wf = async {
    let! v = async { return 1 }
    do! async { return () }
    return! async { return v }
}

// Nested closure capturing multiple free variables across IR kinds
let makeAdder baseVal =
    let mutable acc = baseVal
    fn x ->
        match x with
        | 0 -> acc + r.Count + (Array.get arr 0)
        | _ ->
            acc <- acc + x
            try acc with | _ -> 0

let _f = makeAdder 1
let _s = s
let _w = wf
let _e = even 4
lz ()
`
		prog := lowerChecked(t, src, "")
		// Verify refutable let failure message includes source line diagnostic from formatLetMatchFailure/findTokenForNode
		foundLetMsg := false
		for _, ins := range prog.Instrs {
			if ins.Kind == IRConst && ins.SubOp == ConstString {
				s := prog.Strings.String(token.StringID(ins.Data))
				if strings.Contains(s, "match failure in let binding at line") {
					foundLetMsg = true
					break
				}
			}
		}
		if !foundLetMsg {
			t.Fatalf("expected refutable let failure diagnostic string with line info in string table")
		}
		// Verify closure conversion recorded free variables on IRFn
		foundClosure := false
		for _, ins := range prog.Instrs {
			if ins.Kind == IRFn && ins.Arg1 > 0 {
				foundClosure = true
				break
			}
		}
		if !foundClosure {
			t.Fatalf("expected at least one IRFn with captured free variables")
		}
	})

	t.Run("use_bang_comp_expr_and_seq_disposal_ir", func(t *testing.T) {
		src := `
let optUse = option {
    use! res = Some "handle"
    return res
}
let asyncUse = async {
    use! ares = async { return "async-handle" }
    return ares
}
let letBangNoDispose = option {
    let! plain = Some 10
    return plain
}
let seqUseBlock = seq {
    use s1 = "block-handle"
    yield s1
}
let seqUseIn = seq {
    use s2 = "in-handle" in yield s2
}
(optUse, asyncUse, letBangNoDispose, seqUseBlock, seqUseIn)
`
		prog := lowerChecked(t, src, "")

		// Verify `use!` inside option and async emits an IRFn with a fresh
		// `use_bang` temp parameter whose body is an IRLet with IRFlagDispose
		// binding the user variable (`res` / `ares`) from IRVar(use_bang).
		foundDisposeFor := map[string]bool{}
		foundPlainDispose := false
		foundSeqTryFinallyDispose := false
		for _, ins := range prog.Instrs {
			if ins.Kind == IRFn {
				fnParamName := prog.Strings.String(token.StringID(ins.Data))
				bodyID := InstrID(ins.Arg0)
				if bodyID != NoInstr && int(bodyID) < len(prog.Instrs) {
					body := prog.Instrs[bodyID]
					if body.Kind == IRLet && body.Flags&IRFlagDispose != 0 && InstrID(body.Arg1) != NoInstr {
						arg0ID := InstrID(body.Arg0)
						if arg0ID != NoInstr && int(arg0ID) < len(prog.Instrs) {
							arg0 := prog.Instrs[arg0ID]
							if arg0.Kind == IRVar && arg0.Data == ins.Data && strings.HasPrefix(fnParamName, "__use_bang_") {
								foundDisposeFor[prog.Strings.String(token.StringID(body.Data))] = true
							}
						}
					}
				}
			}
			if ins.Kind == IRLet && ins.Flags&IRFlagDispose != 0 {
				name := prog.Strings.String(token.StringID(ins.Data))
				if name == "plain" {
					foundPlainDispose = true
				}
				if name == "s2" && InstrID(ins.Arg1) != NoInstr {
					foundDisposeFor["s2"] = true
				}
			}
			if ins.Kind == IRPrim && ins.SubOp == PrimTryFinally && ins.Flags&IRFlagDispose != 0 {
				arg1ID := InstrID(ins.Arg1)
				if arg1ID != NoInstr && int(arg1ID) < len(prog.Instrs) {
					if prog.Strings.String(token.StringID(prog.Instrs[arg1ID].Data)) == "s1" {
						foundSeqTryFinallyDispose = true
					}
				}
			}
		}
		for _, want := range []string{"res", "ares", "s2"} {
			if !foundDisposeFor[want] {
				t.Fatalf("expected IRFlagDispose lowering for %q, found=%v", want, foundDisposeFor)
			}
		}
		if foundPlainDispose {
			t.Fatalf("let! binding 'plain' must not emit IRFlagDispose")
		}
		if !foundSeqTryFinallyDispose {
			t.Fatalf("expected PrimTryFinally with IRFlagDispose for block-style `use s1` inside seq")
		}
	})
}

func TestLowerSeqExpressionsAllForms(t *testing.T) {
	t.Parallel()
	src := `
let s1 = seq {
    let mutable n = 0
    if n == 0 then
        yield 1
    else
        yield! [2; 3]
    if n < 5 then
        yield 4
    for x in [10; 20] do
        yield x
    for i = 1 to 3 do
        yield i
    for j = 3 downto 1 do
        yield j
    while n < 2 do
        n <- n + 1
        yield n
    match n with
    | 2 -> yield 200
    | _ -> yield 0
    let (a, b) = (7, 8) in yield (a + b)
    let k = 9 in yield k
    let ignored = 123
    try
        yield 300
    finally
        n <- n + 0
    try
        yield 400
    with
    | _ -> yield 401
}
let s2 = seq {
    let x = 10
    ()
}
(s1, s2)
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)

	seenHelpers := map[string]bool{}
	for _, ins := range prog.Instrs {
		if ins.Kind == IRVar {
			name := prog.Strings.String(token.StringID(ins.Data))
			if strings.HasPrefix(name, "Seq.") {
				seenHelpers[name] = true
			}
		}
	}
	for _, want := range []string{"Seq.singleton", "Seq.ofSeq", "Seq.empty", "Seq.collect", "Seq.forTo", "Seq.whileLoop", "Seq.append", "Seq.delay"} {
		if !seenHelpers[want] {
			t.Fatalf("expected %s helper in lowered seq IR, seen=%v", want, seenHelpers)
		}
	}

	// Verify direct lowerSeqNode edge cases: NoNode and KindBindBang with/without FlagUse
	st := p.Arena.Strings
	l := &Lowerer{
		AST:               p.Arena,
		Types:             chk.Types,
		Prog:              NewProgram(32, st),
		ModuleExports:     make(map[token.StringID][]token.StringID),
		ActivePatFns:      make(map[token.StringID]token.StringID),
		PartialActivePats: make(map[token.StringID]token.StringID),
	}
	if emptyID := l.lowerSeqNode(ast.NoNode); emptyID == NoInstr {
		t.Fatalf("expected Seq.empty instr for NoNode")
	}
	rhs := p.Arena.Add(ast.Node{Kind: ast.KindInt, Data: 1})
	body := p.Arena.Add(ast.Node{Kind: ast.KindReturn, Op: uint16(token.TokenYield), Left: uint32(rhs)})
	bindNode := p.Arena.Add(ast.Node{
		Kind:  ast.KindBindBang,
		Flags: ast.FlagUse,
		Left:  uint32(rhs),
		Right: uint32(body),
		Data:  uint64(st.InternString("res")),
	})
	if !l.containsSeqYield(bindNode) {
		t.Fatalf("expected containsSeqYield=true for KindBindBang wrapping yield")
	}
	bindInstr := l.lowerSeqNode(bindNode)
	if l.Prog.Instrs[bindInstr].Kind != IRLet || l.Prog.Instrs[bindInstr].Flags&IRFlagDispose == 0 {
		t.Fatalf("expected IRLet with IRFlagDispose for KindBindBang in seq, got %+v", l.Prog.Instrs[bindInstr])
	}
	if l.containsSeqYield(ast.NoNode) {
		t.Fatalf("expected containsSeqYield(NoNode)=false")
	}
}

func TestLowerCompExprOpenQuotesExtAndInterp(t *testing.T) {
	t.Parallel()
	src := `
module EmptyMod = struct
end
open EmptyMod

module OneMod = struct
    let only = 11
end
open OneMod

module MultiMod = struct
    let a = 1
    let b = 2
end
open MultiMod

type System.Double with
    member this.Half () = this / 2.0
    member this.Neg () = -this

type System.String with
    member this.Same () = this

type System.Boolean with
    member this.Flip () = not this

type PlainClass(seed: int) =
    val mutable count : int
    val ratio : float
    val ok : bool
    val label : string
    val extra : unit
    member _.Get () = seed

let optWithLetAndUse = option {
    let x = 10
    use h = "handle"
    let ignored = x + 1
    return x
}

let optTailLet = option {
    let x = 5
    return x
}

let optEmpty = option {
    if false then return 1 else return! None
}

let qUnit = <@ () @>
let qLetSeq = <@ let a = 1 in let b = 2 in a + b @>
let qRec = <@ let rec f n = if n == 0 then 0 else f (n - 1) in f 3 @>

let sEmpty = $""
let sLit = $"plain"
let sInterp = $"a={a} b={b:d}!"

let (|AlwaysEven|AlwaysOdd|) n = if n % 2 == 0 then AlwaysEven else AlwaysOdd
let (AlwaysEven as ae) = 2
let [la; lb] = [1; 2]
type PairR = { X: int; Y: int }
let { X = 1; Y = ry } = { X = 1; Y = 9 }

let pc = PlainClass 3
(only, a, b, (4.0).Half (), (4.0).Neg (), ("hi").Same (), (true).Flip (), pc.Get (), optWithLetAndUse, optTailLet, optEmpty, qUnit, qLetSeq, qRec, sEmpty, sLit, sInterp, ae, la + lb + ry)
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	if prog.Root == NoInstr || len(prog.Instrs) == 0 {
		t.Fatalf("expected non-empty IR program")
	}

	// Verify empty builder body emits Zero call and interpolated strings fold literals
	foundSprintf := false
	foundPlain := false
	for _, ins := range prog.Instrs {
		if ins.Kind == IRPrim && ins.SubOp == PrimSprintf {
			foundSprintf = true
		}
		if ins.Kind == IRConst && ins.SubOp == ConstString && prog.Strings.String(token.StringID(ins.Data)) == "plain" {
			foundPlain = true
		}
	}
	if !foundSprintf || !foundPlain {
		t.Fatalf("expected PrimSprintf=%v and folded ConstString(\"plain\")=%v", foundSprintf, foundPlain)
	}

	// Verify formatLetMatchFailure fallback when no tokens exist and empty comp expr Zero lowering
	l := &Lowerer{
		AST:   ast.NewArena(32, 32, token.NewStringTable(64, 16)),
		Types: types.NewTypeArena(64, nil),
		Prog:  NewProgram(32, token.NewStringTable(64, 16)),
	}
	if msg := l.formatLetMatchFailure(ast.NoNode, 0); msg != "match failure in let binding" {
		t.Fatalf("unexpected fallback message: %q", msg)
	}
	zeroID := l.lowerCompStmts(l.AST.Strings.InternString("option"), nil, true)
	if l.Prog.Instrs[zeroID].Kind != IRApp || l.Prog.Instrs[zeroID].Flags&IRFlagTailCall == 0 {
		t.Fatalf("expected tail IRApp to Zero for empty comp stmts, got %+v", l.Prog.Instrs[zeroID])
	}
	// Verify lowerQuote block forms (empty, single-stmt, multi-stmt let, multi-stmt non-let, and NoNode)
	if l.lowerQuote(ast.NoNode) == NoInstr {
		t.Fatalf("expected QUnit for lowerQuote(NoNode)")
	}
	emptyBlk := l.AST.Add(ast.Node{Kind: ast.KindBlock})
	if l.lowerQuote(emptyBlk) == NoInstr {
		t.Fatalf("expected QUnit for empty quote block")
	}
	n1 := l.AST.Add(ast.Node{Kind: ast.KindInt, Data: 1})
	n2 := l.AST.Add(ast.Node{Kind: ast.KindInt, Data: 2})
	s1, c1 := l.AST.AddExtra([]ast.NodeID{n1})
	if l.lowerQuote(l.AST.Add(ast.Node{Kind: ast.KindBlock, Left: s1, Right: c1})) == NoInstr {
		t.Fatalf("expected QInt for single-stmt quote block")
	}
	letNode := l.AST.Add(ast.Node{Kind: ast.KindLet, Left: uint32(n1), Data: uint64(l.AST.Strings.InternString("x"))})
	s2, c2 := l.AST.AddExtra([]ast.NodeID{letNode, n2})
	if l.lowerQuote(l.AST.Add(ast.Node{Kind: ast.KindBlock, Left: s2, Right: c2})) == NoInstr {
		t.Fatalf("expected QLet for multi-stmt let quote block")
	}
	s3, c3 := l.AST.AddExtra([]ast.NodeID{n1, n2})
	if l.lowerQuote(l.AST.Add(ast.Node{Kind: ast.KindBlock, Left: s3, Right: c3})) == NoInstr {
		t.Fatalf("expected QInt for multi-stmt non-let quote block")
	}
}

func TestM3F09LowerCompStmtsFieldAccessAndLazyMatch(t *testing.T) {
	t.Parallel()

	t.Run("long_comp_expr_preserves_order_and_verifies", func(t *testing.T) {
		t.Parallel()
		var sb strings.Builder
		sb.WriteString("let res = option {\n")
		sb.WriteString("    let! x0 = Some 1\n")
		for i := 1; i < 64; i++ {
			fmt.Fprintf(&sb, "    let! x%d = Some (x%d + 1)\n", i, i-1)
		}
		sb.WriteString("    if x63 > 0 then\n        return x63\n    else\n        return 0\n}\nres\n")
		prog := lowerChecked(t, sb.String(), "")
		if err := Verify(prog); err != nil {
			t.Fatalf("Verify failed for 64-bind computation expression: %v", err)
		}
		// Count Bind method loads: 64 let! binds
		bindLoads := 0
		for _, ins := range prog.Instrs {
			if ins.Kind == IRLoad && ins.SubOp == LoadRecordField && ins.Aux != 0 &&
				prog.Strings.String(token.StringID(ins.Aux)) == "option.Bind" {
				bindLoads++
			}
		}
		if bindLoads < 64 {
			t.Fatalf("expected at least 64 option.Bind loads, got %d", bindLoads)
		}
	})

	t.Run("local_record_field_access_skips_unused_qual_interning", func(t *testing.T) {
		t.Parallel()
		src := `
type Pt = { X: int; Y: int }
type Box(v: int) =
    static member Create x = x + 1
    member this.Get () = v
let sumPt (p: Pt) = p.X + p.Y
let localRec = { X = 10; Y = 20 }
let fromOpt =
    match Some localRec with
    | Some u -> u.X + u.Y
    | None -> 0
let b = Box 5
localRec.X + localRec.Y + sumPt localRec + fromOpt + List.length [1; 2] + Box.Create 3 + b.Get ()
`
		prog := lowerChecked(t, src, "")
		if err := Verify(prog); err != nil {
			t.Fatalf("Verify failed: %v", err)
		}
		// Local record/class variables must NOT pollute StringTable with unused "var.Field" names.
		for _, unwanted := range []string{"localRec.X", "localRec.Y", "p.X", "p.Y", "u.X", "u.Y", "b.Get"} {
			if _, exists := prog.Strings.Lookup([]byte(unwanted)); exists {
				t.Fatalf("unexpected unused qualified string %q interned for local variable", unwanted)
			}
		}
		// Stdlib module and static class member accesses MUST retain Aux qualified symbols.
		foundListLen := false
		foundBoxCreate := false
		for _, ins := range prog.Instrs {
			if ins.Kind == IRLoad && ins.SubOp == LoadRecordField && ins.Aux != 0 {
				q := prog.Strings.String(token.StringID(ins.Aux))
				if q == "List.length" {
					foundListLen = true
				}
				if q == "Box.Create" {
					foundBoxCreate = true
				}
			}
		}
		if !foundListLen || !foundBoxCreate {
			t.Fatalf("expected Aux qualified loads for List.length (%v) and Box.Create (%v)", foundListLen, foundBoxCreate)
		}
	})

	t.Run("lazy_match_tagBuckets_and_partialCache", func(t *testing.T) {
		t.Parallel()
		src := `
let (|Even|_|) n = if n % 2 == 0 then Some (n / 2) else None
let f x =
    let a = match (x, x + 1) with | (0, y) -> y | (u, v) -> u + v
    let b = match x with | Even k -> k | _ -> x
    let c = match Some x with | Some n -> n | None -> 0
    a + b + c
f 4
`
		prog := lowerChecked(t, src, "")
		if err := Verify(prog); err != nil {
			t.Fatalf("Verify failed for lazy match compilation: %v", err)
		}
	})
}

func BenchmarkM3F09LowerCompExprAndRecords(b *testing.B) {
	b.Run("CompExprLetBang/M=128", func(b *testing.B) {
		var sb strings.Builder
		sb.WriteString("let res = option {\n")
		sb.WriteString("    let! x0 = Some 1\n")
		for i := 1; i < 128; i++ {
			fmt.Fprintf(&sb, "    let! x%d = Some (x%d + 1)\n", i, i-1)
		}
		sb.WriteString("    return x127\n}\nres\n")
		src := []byte(sb.String())
		p, root, err := parser.ParseSource(src, nil)
		if err != nil {
			b.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatalf("infer failed: %v", err)
		}
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			b.StopTimer()
			st := token.NewStringTable(p.Arena.Strings.Len()*12+64, p.Arena.Strings.Len()+64)
			for id := 1; id <= p.Arena.Strings.Len(); id++ {
				st.Intern(p.Arena.Strings.Bytes(token.StringID(id)))
			}
			arenaCopy := *p.Arena
			arenaCopy.Strings = st
			b.StartTimer()
			prog := Lower(&arenaCopy, chk.Types, root)
			if prog.Root == NoInstr {
				b.Fatalf("empty root")
			}
		}
	})

	b.Run("RecordFieldAccessAndMatch", func(b *testing.B) {
		var sb strings.Builder
		sb.WriteString("type Pt = { X: int; Y: int; Z: int }\n")
		sb.WriteString("let sumPt (p: Pt) =\n")
		sb.WriteString("    match (p.X, p.Y) with\n")
		sb.WriteString("    | (0, y) -> y + p.Z\n")
		sb.WriteString("    | (x, 0) -> x + p.Z\n")
		sb.WriteString("    | (x, y) -> x + y + p.X + p.Y + p.Z\n")
		for i := 0; i < 40; i++ {
			fmt.Fprintf(&sb, "let r%d = { X = %d; Y = %d; Z = %d }\n", i, i, i+1, i+2)
			fmt.Fprintf(&sb, "let s%d = r%d.X + r%d.Y + r%d.Z + sumPt r%d\n", i, i, i, i, i)
		}
		sb.WriteString("s0")
		for i := 1; i < 40; i++ {
			fmt.Fprintf(&sb, " + s%d", i)
		}
		sb.WriteString("\n")
		src := []byte(sb.String())
		p, root, err := parser.ParseSource(src, nil)
		if err != nil {
			b.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatalf("infer failed: %v", err)
		}
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			b.StopTimer()
			st := token.NewStringTable(p.Arena.Strings.Len()*12+64, p.Arena.Strings.Len()+64)
			for id := 1; id <= p.Arena.Strings.Len(); id++ {
				st.Intern(p.Arena.Strings.Bytes(token.StringID(id)))
			}
			arenaCopy := *p.Arena
			arenaCopy.Strings = st
			b.StartTimer()
			prog := Lower(&arenaCopy, chk.Types, root)
			if prog.Root == NoInstr {
				b.Fatalf("empty root")
			}
		}
	})
}
