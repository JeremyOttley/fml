package ir

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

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
    let! v = piped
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
