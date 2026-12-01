package ir

import (
	"testing"

	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func TestLowerDesugar(t *testing.T) {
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
