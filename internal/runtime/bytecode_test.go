package runtime

import (
	"context"
	"errors"
	"fmt"
	"math"
	"strings"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func compileSourceToIR(t testing.TB, src string) *ir.Program {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v\nsrc:\n%s", err, src)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("typecheck failed: %v\nsrc:\n%s", err, src)
	}
	return ir.Lower(p.Arena, chk.Types, root)
}

func TestBytecodeVsTreeWalkParity(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "arithmetic_and_comparisons",
			src: `
let a = (10 + 5) * 3 - 4 / 2 + 7 % 4
let b = -a + 46
let f = 1.5 + 2.5 - 0.5 * 2.0 / 1.0
let cmp = (1 < 2) && (2 <= 2) && (3 > 2) && (3 >= 3) && (1 != 2) && (1 == 1) && not false
let orv = false || true
(b, f, cmp && orv)
`,
			want: "(0, 3, true)",
		},
		{
			name: "closures_captures_and_mutable_upvalue",
			src: `
let makeCounter start =
    let mutable n = start
    let inc delta =
        n <- n + delta
        n
    inc

let c = makeCounter 10
let r1 = c 5
let r2 = c 7
(r1, r2)
`,
			want: "(15, 22)",
		},
		{
			name: "tail_recursion_and_mutual_rec",
			src: `
let rec sum n acc =
    if n == 0 then acc else sum (n - 1) (acc + n)

let rec isEven n =
    if n == 0 then true else isOdd (n - 1)
and isOdd n =
    if n == 0 then false else isEven (n - 1)

(sum 1000 0, isEven 200, isOdd 201)
`,
			want: "(500500, true, true)",
		},
		{
			name: "loops_for_to_downto_for_in_while",
			src: `
let mutable s1 = 0
for i = 1 to 10 do
    s1 <- s1 + i
let mutable s2 = 0
for i = 5 downto 1 do
    s2 <- s2 + i
let mutable s3 = 0
for x in [2; 4; 6; 8] do
    s3 <- s3 + x
let arr = [| 10; 25; 30 |]
let mutable s4 = 0
for x in arr do
    s4 <- s4 + x
let mutable w = 0
let mutable k = 1
while k <= 4 do
    w <- w + k
    k <- k + 1
(s1, s2, s3, s4, w)
`,
			want: "(55, 15, 20, 65, 10)",
		},
		{
			name: "records_updates_and_mutable_fields",
			src: `
type Counter = { Name: string; mutable Count: int }
let c = { Name = "hits"; Count = 1 }
c.Count <- c.Count + 4
let r1 = { X = 10; Y = 20 }
let r2 = { r1 with Y = 99 }
(c.Name, c.Count, r2.X + r2.Y)
`,
			want: "(hits, 5, 109)",
		},
		{
			name: "adt_lists_tuples_and_pattern_matching",
			src: `
type Shape =
    | Circle of int
    | Rect of int * int
    | Point

let area s =
    match s with
    | Circle r -> r * r * 3
    | Rect (w, h) -> w * h
    | Point -> 0

let xs = 1 :: [2; 3] @ [4; 5]
let headTail =
    match xs with
    | h :: t -> (h, t)
    | [] -> (0, [])

let rng = 1..4
(area (Circle 3), area (Rect (4, 5)), area Point, fst headTail, rng)
`,
			want: "(27, 20, 0, 1, [1; 2; 3; 4])",
		},
		{
			name: "string_interpolation_and_formatting",
			src: `
let name = "fml"
let n = 42
let pi = 3.14159
$"lang={name} n={n} pi={pi:.2f}"
`,
			want: "lang=fml n=42 pi=3.14",
		},
		{
			name: "try_with_and_try_finally_and_nested_throw",
			src: `
let mutable log = ""
let inner x =
    if x < 0 then failwith "neg"
    else x * 2

let r1 =
    try
        try
            inner (-1)
        finally
            log <- log + "F1;"
    with
    | Failure msg ->
        log <- log + msg + ";"
        99

let r2 =
    try
        inner 5
    finally
        log <- log + "F2"

(r1, r2, log)
`,
			want: "(99, 10, F1;neg;F2)",
		},
		{
			name: "module_qualified_load",
			src: `
module Math =
    let dbl x = x * 2
    let k = 7

Math.dbl Math.k
`,
			want: "14",
		},
		{
			name: "string_and_float_comparisons_and_concat",
			src: `
let s = "ab" + "cd"
let f1 = 3.0 - 1.5
let f2 = 2.0 * 3.5
let f3 = 9.0 / 2.0
let negf = -f1
(s, f1, f2, f3, negf, "a" < "b", "b" <= "b", "c" > "b", "c" >= "c", s != "xy", s == "abcd")
`,
			want: "(abcd, 1.5, 7, 4.5, -1.5, true, true, true, true, true, true)",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			prog := compileSourceToIR(t, tc.src)

			vmBC := NewVM(prog)
			gotBC, errBC := vmBC.Run()
			if errBC != nil {
				t.Fatalf("bytecode VM error: %v\ndisasm:\n%s", errBC, DisassembleBytecode(vmBC.Bytecode()))
			}

			vmTW := NewVM(prog)
			gotTW, errTW := vmTW.RunTreeWalk()
			if errTW != nil {
				t.Fatalf("tree-walk VM error: %v", errTW)
			}

			if gotBC.String() != tc.want {
				t.Fatalf("bytecode got %q, want %q", gotBC.String(), tc.want)
			}
			if gotBC.String() != gotTW.String() {
				t.Fatalf("parity mismatch: bytecode=%q vs treewalk=%q", gotBC.String(), gotTW.String())
			}
		})
	}
}

func TestBytecodeErrorsGuardsAndEdgeCases(t *testing.T) {
	t.Parallel()

	// 1. Nil/empty bytecode disassembly and Run/RunTreeWalk on nil/NoInstr.
	if got := DisassembleBytecode(nil); got != "<nil bytecode>" {
		t.Fatalf("unexpected nil disassemble: %q", got)
	}
	emptyVM := NewVM(nil)
	if v, err := emptyVM.Run(); err != nil || v != Unit {
		t.Fatalf("nil prog Run: v=%v err=%v", v, err)
	}
	if v, err := emptyVM.RunTreeWalk(); err != nil || v != Unit {
		t.Fatalf("nil prog RunTreeWalk: v=%v err=%v", v, err)
	}

	// 2. DisassembleBytecode produces readable output for compiled program.
	prog := compileSourceToIR(t, `let f x = x + 1 in f 41`)
	vm := NewVM(prog)
	dis := DisassembleBytecode(vm.Bytecode())
	if !strings.Contains(dis, "proto #0") || !strings.Contains(dis, "proto #1") {
		t.Fatalf("expected proto #0 and #1 in disassembly, got:\n%s", dis)
	}
	if val, err := vm.Run(); err != nil || val.String() != "42" {
		t.Fatalf("expected 42, got %v err=%v", val, err)
	}

	// 3. Step limit & context cancellation cannot be caught by try...with, and still run `use` disposal.
	t.Run("step_limit_and_cancel_dispose", func(t *testing.T) {
		spinSrc := `
let rec loop n = loop (n + 1)
try
    loop 0
with
| _ -> 0
`
		spinProg := compileSourceToIR(t, spinSrc)
		v1 := NewVM(spinProg)
		v1.SetStepLimit(200)
		_, err := v1.Run()
		if !errors.Is(err, ErrStepLimitExceeded) {
			t.Fatalf("expected ErrStepLimitExceeded, got %v", err)
		}

		ctx, cancel := context.WithCancel(context.Background())
		cancel()
		v2 := NewVM(spinProg)
		v2.SetContext(ctx)
		_, err = v2.Run()
		if !errors.Is(err, ErrExecutionCancelled) {
			t.Fatalf("expected ErrExecutionCancelled, got %v", err)
		}
	})

	// 4. Direct IR edge-case tests exercising bytecode error paths and unclosed IRFn.
	t.Run("direct_ir_opcodes_and_errors", func(t *testing.T) {
		newProg := func() *ir.Program {
			return ir.NewProgram(64, token.NewStringTable(256, 64))
		}

		// Unclosed IRFn capturing enclosing local + nested closure + StoreVar global.
		{
			p := newProg()
			symX := p.Strings.InternString("x")
			symY := p.Strings.InternString("y")
			symG := p.Strings.InternString("gvar")
			c10 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 10})
			c5 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 5})
			vx := p.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(symX)})
			vy := p.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(symY)})
			add := p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimAdd, Arg0: uint32(vx), Arg1: uint32(vy)})
			// Unclosed IRFn (IRFlagClosed == 0, Aux == 0)
			fn := p.Emit(ir.IRInstr{Kind: ir.IRFn, Arg0: uint32(add), Data: uint64(symY)})
			call := p.Emit(ir.IRInstr{Kind: ir.IRApp, Arg0: uint32(fn), Arg1: uint32(c5)})
			stG := p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreVar, Arg1: uint32(call), Data: uint64(symG)})
			vG := p.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(symG)})
			seqStart, seqCount := p.AddExtra([]ir.InstrID{stG, vG})
			blk := p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqBlock, Arg0: seqStart, Arg1: seqCount})
			p.Root = p.Emit(ir.IRInstr{Kind: ir.IRLet, Arg0: uint32(c10), Arg1: uint32(blk), Data: uint64(symX)})

			vBC := NewVM(p)
			rBC, err := vBC.Run()
			if err != nil || rBC.String() != "15" {
				t.Fatalf("unclosed IRFn bytecode failed: val=%v err=%v", rBC, err)
			}
			vTW := NewVM(p)
			rTW, err := vTW.RunTreeWalk()
			if err != nil || rTW.String() != "15" {
				t.Fatalf("unclosed IRFn treewalk failed: val=%v err=%v", rTW, err)
			}
		}

		// Arithmetic/type/bounds/load/store runtime error paths in bytecode VM.
		errPrograms := []struct {
			name  string
			build func(*ir.Program)
		}{
			{"div_zero", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 10})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 0})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimDiv, Arg0: uint32(a), Arg1: uint32(b)})
			}},
			{"mod_zero", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 10})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 0})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimMod, Arg0: uint32(a), Arg1: uint32(b)})
			}},
			{"neg_non_num", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 1})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimNeg, Arg0: uint32(a)})
			}},
			{"not_non_bool", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimNot, Arg0: uint32(a)})
			}},
			{"and_non_bool", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 2})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimAnd, Arg0: uint32(a), Arg1: uint32(b)})
			}},
			{"or_non_bool", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 2})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimOr, Arg0: uint32(a), Arg1: uint32(b)})
			}},
			{"add_mismatch", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 1})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimAdd, Arg0: uint32(a), Arg1: uint32(b)})
			}},
			{"sub_mismatch", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 1})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSub, Arg0: uint32(a), Arg1: uint32(b)})
			}},
			{"mul_mismatch", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 1})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimMul, Arg0: uint32(a), Arg1: uint32(b)})
			}},
			{"range_non_int", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 1})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 2})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimRange, Arg0: uint32(a), Arg1: uint32(b)})
			}},
			{"for_to_non_int", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 1})
				b := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 2})
				r := p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimRange, Arg0: uint32(a), Arg1: uint32(b)})
				u := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstUnit})
				sym := p.Strings.InternString("i")
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimForTo, Arg0: uint32(r), Arg1: uint32(u), Data: uint64(sym)})
			}},
			{"tuple_oob", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadTupleElem, Arg0: uint32(a), Arg1: 0})
			}},
			{"record_field_non_record", func(p *ir.Program) {
				a := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				f := p.Strings.InternString("x")
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadRecordField, Arg0: uint32(a), Data: uint64(f)})
			}},
			{"record_field_missing", func(p *ir.Program) {
				rec := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocRecord})
				f := p.Strings.InternString("missing")
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadRecordField, Arg0: uint32(rec), Data: uint64(f)})
			}},
			{"head_empty_list", func(p *ir.Program) {
				lst := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocList})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadListHead, Arg0: uint32(lst)})
			}},
			{"array_store_oob", func(p *ir.Program) {
				c1 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				st, cnt := p.AddExtra([]ir.InstrID{c1})
				arr := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocArray, Arg0: st, Arg1: cnt})
				idx := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 99})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreArrayElem, Arg0: uint32(arr), Arg1: uint32(c1), Aux: uint32(idx)})
			}},
			{"array_store_non_array", func(p *ir.Program) {
				c1 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreArrayElem, Arg0: uint32(c1), Arg1: uint32(c1), Aux: uint32(c1)})
			}},
			{"record_store_non_record", func(p *ir.Program) {
				c1 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				f := p.Strings.InternString("x")
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreRecordField, Arg0: uint32(c1), Arg1: uint32(c1), Data: uint64(f)})
			}},
			{"record_store_missing_field", func(p *ir.Program) {
				rec := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocRecord})
				c1 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				f := p.Strings.InternString("missing")
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreRecordField, Arg0: uint32(rec), Arg1: uint32(c1), Data: uint64(f)})
			}},
			{"adt_payload_tag_mismatch", func(p *ir.Program) {
				tA := p.Strings.InternString("A")
				tB := p.Strings.InternString("B")
				a := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocADT, Arg0: uint32(ir.NoInstr), Data: uint64(tA)})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadADTPayload, Arg0: uint32(a), Data: uint64(tB)})
			}},
			{"unbound_global", func(p *ir.Program) {
				s := p.Strings.InternString("no_such_var")
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(s)})
			}},
			{"call_non_fn", func(p *ir.Program) {
				c1 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
				p.Root = p.Emit(ir.IRInstr{Kind: ir.IRApp, Arg0: uint32(c1), Arg1: uint32(c1)})
			}},
		}

		for _, ep := range errPrograms {
			p := newProg()
			ep.build(p)
			vBC := NewVM(p)
			if _, err := vBC.Run(); err == nil {
				t.Fatalf("%s: expected bytecode runtime error, got nil", ep.name)
			}
			vTW := NewVM(p)
			if _, err := vTW.RunTreeWalk(); err == nil {
				t.Fatalf("%s: expected tree-walk runtime error, got nil", ep.name)
			}
		}
	})

	// 5. Timeout guard triggers ErrExecutionCancelled cleanly.
	t.Run("timeout_guard", func(t *testing.T) {
		p := compileSourceToIR(t, `let rec spin n = spin (n + 1) in spin 0`)
		v := NewVM(p)
		cancel := v.SetTimeout(15 * time.Millisecond)
		defer cancel()
		_, err := v.Run()
		if !errors.Is(err, ErrExecutionCancelled) {
			t.Fatalf("expected ErrExecutionCancelled, got %v", err)
		}
	})

	// 6. Deep non-tail recursion exercises stack growth beyond stackBuf[256],
	// lazy recompile in runBytecode, and CustomEval fallback.
	t.Run("deep_stack_growth_and_lazy_recompile", func(t *testing.T) {
		p := compileSourceToIR(t, `
let rec deep n =
    if n == 0 then 0 else 1 + deep (n - 1)
deep 120
`)
		v := &VM{Prog: p, Globals: make(map[token.StringID]Value)}
		got, err := v.Run()
		if err != nil || got.String() != "120" {
			t.Fatalf("expected 120 from deep recursion + lazy compile, got %v err=%v", got, err)
		}
		called := false
		v.CustomEval = func(vm *VM, id ir.InstrID, env *Env) (Value, error) {
			called = true
			return vm.Eval(id, env)
		}
		if got, err := v.Run(); err != nil || got.String() != "120" || !called {
			t.Fatalf("CustomEval fallback failed: val=%v err=%v called=%v", got, err, called)
		}
	})
}

func BenchmarkBytecodeVsTreeWalk(b *testing.B) {
	benches := []struct {
		name string
		src  string
	}{
		{
			name: "TailRecSum1000",
			src: `
let rec sum n acc =
    if n == 0 then acc else sum (n - 1) (acc + n)
sum 1000 0
`,
		},
		{
			name: "ForLoopSum1000",
			src: `
let mutable acc = 0
for i = 1 to 1000 do
    acc <- acc + i
acc
`,
		},
		{
			name: "ADTMatchLoop500",
			src: `
type Op = Add of int | Sub of int | Zero
let eval op acc =
    match op with
    | Add k -> acc + k
    | Sub k -> acc - k
    | Zero -> 0
let mutable acc = 0
for i = 1 to 500 do
    acc <- eval (Add i) acc
acc
`,
		},
	}

	for _, bc := range benches {
		prog := compileSourceToIR(b, bc.src)
		b.Run("Bytecode/"+bc.name, func(b *testing.B) {
			vm := NewVM(prog)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				if _, err := vm.Run(); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run("TreeWalk/"+bc.name, func(b *testing.B) {
			vm := NewVM(prog)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				if _, err := vm.RunTreeWalk(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func TestM4F01HoistedErrHandlingAndSmallClosureStack(t *testing.T) {
	// Deep non-tail recursion exceeding initial [32]bcVal / [8]bcFrame buffers + try/finally unwinding.
	src := `
let rec deepSum n =
    if n <= 0 then 0
    else n + deepSum (n - 1)

let mutable finCount = 0
let caught =
    try
        try
            let _ = deepSum 25
            failwith "boom"
        finally
            finCount <- finCount + 1
    with
    | Failure msg -> if msg = "boom" then finCount * 1000 + deepSum 25 else -1

let cb x = x * 2 + 1
caught
`
	prog := compileSourceToIR(t, src)
	vm := NewVM(prog)
	val, err := vm.Run()
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}
	// 1*1000 + 25*26/2 = 1325
	if iv, ok := val.(IntVal); !ok || iv.V != 1325 {
		t.Fatalf("got %v, want 1325", val)
	}
	if vm.inExecProto != 0 {
		t.Fatalf("expected vm.inExecProto == 0 after Run, got %d", vm.inExecProto)
	}

	// Verify closure invocation via Apply (execClosure) including uncaught error leaves inExecProto == 0.
	cbVal := vm.Globals[prog.Strings.InternString("cb")]
	out, err := vm.Apply(cbVal, IntVal{V: 20})
	if err != nil || !ValuesEqual(out, IntVal{V: 41}) {
		t.Fatalf("Apply(cb, 20) = (%v, %v), want (41, nil)", out, err)
	}
	if vm.inExecProto != 0 {
		t.Fatalf("expected vm.inExecProto == 0 after Apply, got %d", vm.inExecProto)
	}
}

func TestM4F06GlobalSlotsSyncShadowingAndArgStack(t *testing.T) {
	// 1. Direct VM.Globals overwrite (same map len) must be observed by OpGetGlobal on Run and Apply.
	src := `
let runId x = id x
runId 10
`
	prog := compileSourceToIR(t, src)
	vm := NewVM(prog)
	v1, err := vm.Run()
	if err != nil || !ValuesEqual(v1, IntVal{V: 10}) {
		t.Fatalf("first Run = (%v, %v), want 10", v1, err)
	}
	// Direct map overwrite without calling DefineGlobal (preserves len(vm.Globals)).
	idSym := prog.Strings.InternString("id")
	vm.Globals[idSym] = &BuiltinVal{
		Name:  "id_custom",
		Arity: 1,
		Fn: func(_ *VM, args []Value) (Value, error) {
			return IntVal{V: args[0].(IntVal).V + 89}, nil
		},
	}
	v2, err := vm.Run()
	if err != nil || !ValuesEqual(v2, IntVal{V: 99}) {
		t.Fatalf("after direct vm.Globals overwrite, Run = (%v, %v), want 99", v2, err)
	}
	runId := vm.Globals[prog.Strings.InternString("runId")]
	vm.Globals[idSym] = &BuiltinVal{
		Name:  "id_custom2",
		Arity: 1,
		Fn: func(_ *VM, args []Value) (Value, error) {
			return IntVal{V: args[0].(IntVal).V + 113}, nil
		},
	}
	v3, err := vm.Apply(runId, IntVal{V: 10})
	if err != nil || !ValuesEqual(v3, IntVal{V: 123}) {
		t.Fatalf("after direct vm.Globals overwrite, Apply = (%v, %v), want 123", v3, err)
	}

	// 2. Re-entrant multi-arg BuiltinVal via argStack allocates 0 bytes in steady state.
	var add2 *BuiltinVal
	add2 = &BuiltinVal{
		Name:  "add2",
		Arity: 2,
		Fn: func(_ *VM, args []Value) (Value, error) {
			return IntVal{V: args[0].(IntVal).V + args[1].(IntVal).V}, nil
		},
	}
	var outer *BuiltinVal
	outer = &BuiltinVal{
		Name:  "outer",
		Arity: 2,
		Fn: func(v *VM, args []Value) (Value, error) {
			inner, err := v.Apply2(add2, args[0], args[1])
			if err != nil {
				return nil, err
			}
			return v.Apply2(add2, inner, IntVal{V: 1})
		},
	}
	res, err := vm.Apply2(outer, IntVal{V: 3}, IntVal{V: 4})
	if err != nil || !ValuesEqual(res, IntVal{V: 8}) {
		t.Fatalf("re-entrant Apply2 = (%v, %v), want 8", res, err)
	}
	if len(vm.argStack) != 0 {
		t.Fatalf("expected vm.argStack len 0 after return, got %d", len(vm.argStack))
	}
	// Steady-state saturated Apply2 must not heap-escape stackArgs.
	a0, a1 := Value(IntVal{V: 5}), Value(IntVal{V: 7})
	var sink Value
	noAllocBuiltin := &BuiltinVal{
		Name:  "first",
		Arity: 2,
		Fn: func(_ *VM, args []Value) (Value, error) {
			return args[0], nil
		},
	}
	allocs := testing.AllocsPerRun(100, func() {
		var err error
		sink, err = vm.Apply2(noAllocBuiltin, a0, a1)
		if err != nil {
			t.Fatal(err)
		}
	})
	_ = sink
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op on steady-state Apply2 builtin call, got %v", allocs)
	}
}

func BenchmarkM4F01ExecClosureCallback(b *testing.B) {
	prog := compileSourceToIR(b, `let f x = x + 1`)
	vm := NewVM(prog)
	if _, err := vm.Run(); err != nil {
		b.Fatal(err)
	}
	fn := vm.Globals[prog.Strings.InternString("f")]
	arg := Value(IntVal{V: 41})
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := vm.Apply(fn, arg); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM4F06GlobalLookupAndBuiltinCall(b *testing.B) {
	src := `
let mutable acc = 0
for i = 1 to 200 do
    acc <- acc + id i
acc
`
	prog := compileSourceToIR(b, src)
	vm := NewVM(prog)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := vm.Run(); err != nil {
			b.Fatal(err)
		}
	}
}

func TestM4F02DictTypedMapsAndMixedKeys(t *testing.T) {
	d := NewDictVal(16)
	d.Set(IntVal{V: 1}, StringVal{V: "one"})
	d.Set(IntVal{V: 2}, StringVal{V: "two"})
	d.Set(StringVal{V: "alpha"}, IntVal{V: 10})
	d.Set(StringVal{V: "beta"}, IntVal{V: 20})
	d.Set(FloatVal{V: -0.0}, StringVal{V: "negzero"})
	d.Set(FloatVal{V: 0.0}, StringVal{V: "poszero"})
	d.Set(FloatVal{V: math.NaN()}, StringVal{V: "nan"})
	d.Set(BoolVal{V: true}, IntVal{V: 1})
	d.Set(TupleVal{Elems: []Value{IntVal{V: 3}, StringVal{V: "k"}}}, IntVal{V: 33})

	if d.Count() != 8 {
		t.Fatalf("expected Count() == 8, got %d", d.Count())
	}
	if v, ok := d.Get(IntVal{V: 2}); !ok || !ValuesEqual(v, StringVal{V: "two"}) {
		t.Fatalf("int get failed: (%v, %v)", v, ok)
	}
	if v, ok := d.Get(StringVal{V: "alpha"}); !ok || !ValuesEqual(v, IntVal{V: 10}) {
		t.Fatalf("string get failed: (%v, %v)", v, ok)
	}
	if v, ok := d.Get(FloatVal{V: 0.0}); !ok || !ValuesEqual(v, StringVal{V: "poszero"}) {
		t.Fatalf("zero float normalization failed: (%v, %v)", v, ok)
	}
	if v, ok := d.Get(FloatVal{V: math.NaN()}); !ok || !ValuesEqual(v, StringVal{V: "nan"}) {
		t.Fatalf("NaN key get failed: (%v, %v)", v, ok)
	}
	if v, ok := d.Get(TupleVal{Elems: []Value{IntVal{V: 3}, StringVal{V: "k"}}}); !ok || !ValuesEqual(v, IntVal{V: 33}) {
		t.Fatalf("tuple key get failed: (%v, %v)", v, ok)
	}
	if len(d.Entries()) != 8 || len(d.Keys()) != 8 || len(d.Values()) != 8 {
		t.Fatalf("snapshot length mismatch: entries=%d keys=%d vals=%d", len(d.Entries()), len(d.Keys()), len(d.Values()))
	}
	if !d.Remove(IntVal{V: 1}) || d.Remove(IntVal{V: 1}) {
		t.Fatalf("int remove semantics broken")
	}
	if !d.Remove(StringVal{V: "beta"}) || d.Remove(StringVal{V: "beta"}) {
		t.Fatalf("string remove semantics broken")
	}
	if d.Count() != 6 {
		t.Fatalf("expected Count() == 6 after removals, got %d", d.Count())
	}
	d.Clear()
	if d.Count() != 0 {
		t.Fatalf("expected Count() == 0 after Clear, got %d", d.Count())
	}
}

func TestM4F03AppendTailSharingAndListToSlice(t *testing.T) {
	// Build a long RHS list.
	rhs := EmptyList
	for i := 500; i >= 1; i-- {
		rhs = &ListVal{Head: IntVal{V: int64(i)}, Tail: rhs}
	}
	// Empty LHS returns RHS directly with zero allocations.
	resEmpty := appendLists(EmptyList, rhs)
	if resEmpty != rhs {
		t.Fatalf("expected [] @ rhs to return rhs directly")
	}
	// Short LHS (<= 16) shares rhs tail directly.
	shortLHS := SliceToList([]Value{IntVal{V: -2}, IntVal{V: -1}})
	resShort := appendLists(shortLHS, rhs)
	if resShort.Head.(IntVal).V != -2 || resShort.Tail.Head.(IntVal).V != -1 || resShort.Tail.Tail != rhs {
		t.Fatalf("short append did not share rhs tail")
	}
	// Long LHS (> 16) also shares rhs tail directly.
	longItems := make([]Value, 25)
	for i := range longItems {
		longItems[i] = IntVal{V: int64(i)}
	}
	longLHS := SliceToList(longItems)
	resLong := appendLists(longLHS, rhs)
	curr := resLong
	for i := 0; i < 25; i++ {
		if curr.Head.(IntVal).V != int64(i) {
			t.Fatalf("long append mismatch at %d", i)
		}
		curr = curr.Tail
	}
	if curr != rhs {
		t.Fatalf("long append did not share rhs tail")
	}
	// Verify ListToSlice returns exact items.
	sl := ListToSlice(longLHS)
	if len(sl) != 25 || sl[24].(IntVal).V != 24 {
		t.Fatalf("ListToSlice mismatch: len=%d", len(sl))
	}
}

func TestM4F04FormatParityAndValueStringification(t *testing.T) {
	cases := []struct {
		val  Value
		spec string
		want string
	}{
		{IntVal{V: 42}, "", "42"},
		{IntVal{V: 42}, "0000", "0042"},
		{IntVal{V: -5}, "0000", "-005"},
		{IntVal{V: 255}, "x", "ff"},
		{IntVal{V: 255}, "x4", "00ff"},
		{IntVal{V: 255}, "X4", "00FF"},
		{IntVal{V: -15}, "X4", "-00F"},
		{IntVal{V: 7}, "D3", "007"},
		{IntVal{V: 7}, "d", "7"},
		{FloatVal{V: 3.14159}, "0.00", "3.14"},
		{FloatVal{V: 3.14159}, ".3f", "3.142"},
		{FloatVal{V: 3.14159}, "F2", "3.14"},
		{FloatVal{V: 0.256}, "P1", "25.6%"},
		{IntVal{V: 12}, "%+05d", "+0012"},
		{TupleVal{Elems: []Value{IntVal{V: 1}, StringVal{V: "a"}}}, "", "(1, a)"},
		{SliceToList([]Value{IntVal{V: 1}, IntVal{V: 2}}), "", "[1; 2]"},
		{&ArrayVal{Elems: []Value{IntVal{V: 3}, IntVal{V: 4}}}, "", "[|3; 4|]"},
		{ADTVal{TagName: "Some", Payload: IntVal{V: 9}}, "", "Some(9)"},
	}
	for _, tc := range cases {
		if got := FormatInterpolatedValue(tc.val, tc.spec); got != tc.want {
			t.Errorf("FormatInterpolatedValue(%v, %q) = %q, want %q", tc.val, tc.spec, got, tc.want)
		}
	}

	// Verify Bytecode OpSprintf vs TreeWalk PrimSprintf parity.
	src := `
let n = 42
let f = 3.14159
let b = true
$"n={n:0000}, hex={n:X4}, f={f:0.00}, pct={0.5:P1}, b={b}"
`
	prog := compileSourceToIR(t, src)
	vmBC := NewVM(prog)
	gotBC, err := vmBC.Run()
	if err != nil {
		t.Fatalf("BC Run failed: %v", err)
	}
	vmTW := NewVM(prog)
	gotTW, err := vmTW.RunTreeWalk()
	if err != nil {
		t.Fatalf("TW Run failed: %v", err)
	}
	wantStr := "n=0042, hex=002A, f=3.14, pct=50.0%, b=true"
	if gotBC.String() != wantStr || gotTW.String() != wantStr {
		t.Fatalf("interp mismatch: BC=%q TW=%q want=%q", gotBC.String(), gotTW.String(), wantStr)
	}
}

func BenchmarkM4F02DictIntAndString(b *testing.B) {
	b.Run("IntKeys", func(b *testing.B) {
		d := NewDictVal(256)
		for i := int64(0); i < 200; i++ {
			d.Set(IntVal{V: i}, IntVal{V: i * 2})
		}
		k := Value(IntVal{V: 123})
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			_, _ = d.Get(k)
		}
	})
	b.Run("StringKeys", func(b *testing.B) {
		d := NewDictVal(256)
		keys := make([]Value, 200)
		for i := 0; i < 200; i++ {
			keys[i] = StringVal{V: fmt.Sprintf("key_%03d", i)}
			d.Set(keys[i], IntVal{V: int64(i)})
		}
		k := keys[123]
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			_, _ = d.Get(k)
		}
	})
}

func BenchmarkM4F03AppendTailSharing(b *testing.B) {
	rhs := EmptyList
	for i := 1000; i >= 1; i-- {
		rhs = &ListVal{Head: IntVal{V: int64(i)}, Tail: rhs}
	}
	lhs := SliceToList([]Value{IntVal{V: 0}})
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = appendLists(lhs, rhs)
	}
}

func BenchmarkM4F04OpSprintfInterpolation(b *testing.B) {
	src := `
let mutable last = ""
for i = 1 to 100 do
    last <- $"item={i:0000} hex={i:X4} val={3.14159:0.00}"
last
`
	prog := compileSourceToIR(b, src)
	vm := NewVM(prog)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := vm.Run(); err != nil {
			b.Fatal(err)
		}
	}
}

func TestM4F05UnclosedLambdaEscapesAndSingletonClosures(t *testing.T) {
	// 1. Hand-constructed IR with nested unclosed IRFn capturing `capMut` while
	// leaving unrelated `localMut` uncaptured and unboxed on the stack.
	st := token.NewStringTable(512, 64)
	prog := ir.NewProgram(64, st)
	capMutSym := st.InternString("capMut")
	localMutSym := st.InternString("localMut")
	unusedSym := st.InternString("unused")
	pOuter := st.InternString("pOuter")
	pInner := st.InternString("pInner")
	fnSym := st.InternString("fn")

	// Inner unclosed fn: fun pInner -> (capMut <- capMut + pInner; capMut)
	getCap := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(capMutSym)})
	getPInner := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(pInner)})
	addCap := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimAdd, Arg0: uint32(getCap), Arg1: uint32(getPInner)})
	storeCap := prog.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreVar, Data: uint64(capMutSym), Arg1: uint32(addCap)})
	getCapAfter := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(capMutSym)})
	innerBody := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Arg0: uint32(storeCap), Arg1: uint32(getCapAfter)})
	innerFn := prog.Emit(ir.IRInstr{Kind: ir.IRFn, Flags: 0, Data: uint64(pInner), Arg0: uint32(innerBody)}) // unclosed!

	// Outer unclosed fn: fun pOuter -> innerFn
	outerFn := prog.Emit(ir.IRInstr{Kind: ir.IRFn, Flags: 0, Data: uint64(pOuter), Arg0: uint32(innerFn)}) // unclosed!

	// Body: localMut <- localMut + 5; let r = (fn 0) 7 in r + localMut
	c0 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 0})
	c5 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 5})
	c7 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 7})
	c10 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 10})
	c99 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 99})

	getLocal := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(localMutSym)})
	addLocal := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimAdd, Arg0: uint32(getLocal), Arg1: uint32(c5)})
	storeLocal := prog.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreVar, Data: uint64(localMutSym), Arg1: uint32(addLocal)})
	getFn := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(fnSym)})
	app1 := prog.Emit(ir.IRInstr{Kind: ir.IRApp, Arg0: uint32(getFn), Arg1: uint32(c0)})
	app2 := prog.Emit(ir.IRInstr{Kind: ir.IRApp, Arg0: uint32(app1), Arg1: uint32(c7)})
	getLocal2 := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(localMutSym)})
	finalAdd := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimAdd, Arg0: uint32(app2), Arg1: uint32(getLocal2)})
	afterStore := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Arg0: uint32(storeLocal), Arg1: uint32(finalAdd)})

	letFn := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Data: uint64(fnSym), Arg0: uint32(outerFn), Arg1: uint32(afterStore)})
	letUnused := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Data: uint64(unusedSym), Arg0: uint32(c99), Arg1: uint32(letFn)})
	letLocal := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Flags: ir.IRFlagMutable, Data: uint64(localMutSym), Arg0: uint32(c10), Arg1: uint32(letUnused)})
	prog.Root = prog.Emit(ir.IRInstr{Kind: ir.IRLet, Flags: ir.IRFlagMutable, Data: uint64(capMutSym), Arg0: uint32(c10), Arg1: uint32(letLocal)})

	vm := NewVM(prog)
	// Verify only 1 OpSetMutLocal (for capMut) was emitted; localMut stayed unboxed!
	mutLocalCount := 0
	for _, ins := range vm.bc.Protos[0].Code {
		if ins.Op == OpSetMutLocal {
			mutLocalCount++
		}
	}
	if mutLocalCount != 1 {
		t.Fatalf("expected exactly 1 OpSetMutLocal (capMut only, localMut unboxed), got %d", mutLocalCount)
	}
	// Verify outer unclosed proto captured ONLY capMut (not localMut or unused).
	if len(vm.bc.Protos) < 2 || len(vm.bc.Protos[1].Captures) != 1 || vm.bc.Protos[1].Captures[0].Sym != capMutSym {
		t.Fatalf("expected outer unclosed proto to capture only capMut, got %+v", vm.bc.Protos[1].Captures)
	}
	val, err := vm.Run()
	if err != nil {
		t.Fatalf("nested unclosed IRFn Run failed: %v", err)
	}
	// capMut: 10 + 7 = 17, localMut: 10 + 5 = 15 -> 32
	if !ValuesEqual(val, IntVal{V: 32}) {
		t.Fatalf("got %v, want 32", val)
	}

	// 2. Closed zero-capture non-recursive lambda uses Singleton with zero per-iteration OpClosure allocs.
	src := `
let mutable sum = 0
for i = 1 to 50 do
    let f = fn x -> x + 1
    sum <- sum + f i
sum
`
	prog2 := compileSourceToIR(t, src)
	vm2 := NewVM(prog2)
	hasSingleton := false
	for _, p := range vm2.bc.Protos {
		if p.Singleton != nil {
			hasSingleton = true
		}
	}
	if !hasSingleton {
		t.Fatalf("expected closed zero-capture lambda to have pre-allocated Singleton")
	}
	v2, err := vm2.Run()
	if err != nil || !ValuesEqual(v2, IntVal{V: 1325}) {
		t.Fatalf("singleton closure loop = (%v, %v), want 1325", v2, err)
	}
	if vm2.Allocs != 0 {
		t.Fatalf("expected 0 VM Allocs for singleton closure loop, got %d", vm2.Allocs)
	}
}

func TestM4F09SwitchJumpTableBinarySearchAndWideRecord(t *testing.T) {
	// 1. Dense switch (>4 consecutive int arms) -> O(1) JumpTable.
	denseSrc := `
let classify n =
    match n with
    | 0 -> 100
    | 1 -> 101
    | 2 -> 102
    | 3 -> 103
    | 4 -> 104
    | 5 -> 105
    | 6 -> 106
    | 7 -> 107
    | _ -> -1
let mutable acc = 0
for i = -1 to 9 do
    acc <- acc + classify i
acc
`
	denseProg := compileSourceToIR(t, denseSrc)
	vmDense := NewVM(denseProg)
	foundJumpTable := false
	for _, p := range vmDense.bc.Protos {
		for _, sw := range p.Switches {
			if len(sw.JumpTable) > 0 {
				foundJumpTable = true
			}
		}
	}
	if !foundJumpTable {
		t.Fatalf("expected dense switch to compile to JumpTable")
	}
	gotBC, err := vmDense.Run()
	if err != nil {
		t.Fatalf("dense BC failed: %v", err)
	}
	gotTW, err := NewVM(denseProg).RunTreeWalk()
	if err != nil || !ValuesEqual(gotBC, gotTW) {
		t.Fatalf("dense parity mismatch: BC=%v TW=%v err=%v", gotBC, gotTW, err)
	}

	// 2. Sparse switch (>4 widely spaced int arms) -> Sorted binary search (no JumpTable).
	sparseSrc := `
let sparse n =
    match n with
    | 10 -> 1
    | 1000 -> 2
    | 50000 -> 3
    | 900000 -> 4
    | 1000000 -> 5
    | 5000000 -> 6
    | _ -> 0
sparse 10 + sparse 50000 + sparse 5000000 + sparse 42
`
	sparseProg := compileSourceToIR(t, sparseSrc)
	vmSparse := NewVM(sparseProg)
	foundSorted := false
	for _, p := range vmSparse.bc.Protos {
		for _, sw := range p.Switches {
			if sw.Sorted && len(sw.JumpTable) == 0 {
				foundSorted = true
			}
		}
	}
	if !foundSorted {
		t.Fatalf("expected sparse switch to compile to sorted binary search table")
	}
	sBC, err := vmSparse.Run()
	if err != nil {
		t.Fatalf("sparse BC failed: %v", err)
	}
	sTW, err := NewVM(sparseProg).RunTreeWalk()
	if err != nil || !ValuesEqual(sBC, sTW) || !ValuesEqual(sBC, IntVal{V: 10}) {
		t.Fatalf("sparse mismatch: BC=%v TW=%v want=10 err=%v", sBC, sTW, err)
	}

	// 3. Wide record (>8 fields) builds shared O(1) fieldIdx and supports record update.
	wideSrc := `
type Wide = { f0: int; f1: int; f2: int; f3: int; f4: int; f5: int; f6: int; f7: int; f8: int; f9: int; f10: int }
let r = { f0 = 0; f1 = 1; f2 = 2; f3 = 3; f4 = 4; f5 = 5; f6 = 6; f7 = 7; f8 = 8; f9 = 9; f10 = 10 }
let r2 = { r with f10 = 100 }
r.f0 + r.f5 + r.f10 + r2.f10
`
	wideProg := compileSourceToIR(t, wideSrc)
	vmWide := NewVM(wideProg)
	foundFieldIdx := false
	for _, p := range vmWide.bc.Protos {
		for _, rec := range p.Records {
			if len(rec.FieldIdx) > 8 {
				foundFieldIdx = true
			}
		}
	}
	if !foundFieldIdx {
		t.Fatalf("expected wide record BCRecordSpec to pre-build FieldIdx")
	}
	wBC, err := vmWide.Run()
	if err != nil || !ValuesEqual(wBC, IntVal{V: 115}) {
		t.Fatalf("wide record = (%v, %v), want 115", wBC, err)
	}
}

func BenchmarkM4F05SingletonClosureInLoop(b *testing.B) {
	src := `
let mutable acc = 0
for i = 1 to 200 do
    let f = fn x -> x + 1
    acc <- acc + f i
acc
`
	prog := compileSourceToIR(b, src)
	vm := NewVM(prog)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := vm.Run(); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM4F09SwitchAndWideRecord(b *testing.B) {
	src := `
type Wide = { f0: int; f1: int; f2: int; f3: int; f4: int; f5: int; f6: int; f7: int; f8: int; f9: int; f10: int }
let r = { f0 = 0; f1 = 1; f2 = 2; f3 = 3; f4 = 4; f5 = 5; f6 = 6; f7 = 7; f8 = 8; f9 = 9; f10 = 10 }
let classify n =
    match n with
    | 0 -> r.f0
    | 1 -> r.f1
    | 2 -> r.f2
    | 3 -> r.f3
    | 4 -> r.f4
    | 5 -> r.f5
    | 6 -> r.f6
    | 7 -> r.f7
    | 8 -> r.f8
    | 9 -> r.f9
    | _ -> r.f10
let mutable acc = 0
for i = 0 to 100 do
    acc <- acc + classify (i % 11)
acc
`
	prog := compileSourceToIR(b, src)
	vm := NewVM(prog)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := vm.Run(); err != nil {
			b.Fatal(err)
		}
	}
}

func TestM4F07RecordCompareAndEqualFastPaths(t *testing.T) {
	// Sorted immutable records compare with 0 allocs.
	r1 := NewRecordVal(4, true)
	r1.PutFieldInit(1, "A", IntVal{V: 1})
	r1.PutFieldInit(2, "B", IntVal{V: 2})
	r1.PutFieldInit(3, "C", IntVal{V: 3})

	r2 := NewRecordVal(4, true)
	r2.PutFieldInit(1, "A", IntVal{V: 1})
	r2.PutFieldInit(2, "B", IntVal{V: 2})
	r2.PutFieldInit(3, "C", IntVal{V: 4})

	// Unsorted <=8 field records also sort on stack with 0 allocs and without mutating immutable Fields.
	u1 := NewRecordVal(4, true)
	u1.PutFieldInit(3, "C", IntVal{V: 3})
	u1.PutFieldInit(1, "A", IntVal{V: 1})
	u1.PutFieldInit(2, "B", IntVal{V: 2})

	u2 := NewRecordVal(4, true)
	u2.PutFieldInit(2, "B", IntVal{V: 2})
	u2.PutFieldInit(3, "C", IntVal{V: 4})
	u2.PutFieldInit(1, "A", IntVal{V: 1})

	if c, ok := CompareValuesOrdered(r1, r2); !ok || c >= 0 {
		t.Fatalf("expected r1 < r2, got (%d, %v)", c, ok)
	}
	if c, ok := CompareValuesOrdered(u1, u2); !ok || c >= 0 {
		t.Fatalf("expected u1 < u2, got (%d, %v)", c, ok)
	}
	// Immutable u1 must preserve its original field order.
	if u1.Fields[0].Name != "C" || u1.Fields[1].Name != "A" {
		t.Fatalf("compareValuesImpl mutated immutable RecordVal fields order: %+v", u1.Fields)
	}
	if !ValuesEqual(r1, u1) || ValuesEqual(r1, r2) {
		t.Fatalf("ValuesEqual record parity failed")
	}
	if !dictKeysEqual(r1, u1) || dictKeysEqual(r1, r2) {
		t.Fatalf("dictKeysEqual record parity failed")
	}

	// Zero heap allocations for sorted and small unsorted record comparisons.
	allocsSorted := testing.AllocsPerRun(100, func() {
		_, _ = CompareValuesOrdered(r1, r2)
	})
	if allocsSorted != 0 {
		t.Fatalf("expected 0 allocs/op on sorted record comparison, got %v", allocsSorted)
	}
	allocsUnsorted := testing.AllocsPerRun(100, func() {
		_, _ = CompareValuesOrdered(u1, u2)
	})
	if allocsUnsorted != 0 {
		t.Fatalf("expected 0 allocs/op on small unsorted record comparison, got %v", allocsUnsorted)
	}
}

func TestM4F08LazyStringBuilderRuneLen(t *testing.T) {
	sb := NewStringBuilderVal(64)
	sb.Append("hello ")
	sb.Append("世界")
	if sb.Len() != len("hello 世界") {
		t.Fatalf("Len() = %d, want %d", sb.Len(), len("hello 世界"))
	}
	if sb.RuneLen() != 8 {
		t.Fatalf("RuneLen() = %d, want 8", sb.RuneLen())
	}
	sb.AppendLine("🚀")
	if sb.RuneLen() != 10 {
		t.Fatalf("after AppendLine, RuneLen() = %d, want 10", sb.RuneLen())
	}
	if sb.ToString() != "hello 世界🚀\n" {
		t.Fatalf("ToString() = %q", sb.ToString())
	}
	sb.Clear()
	if sb.Len() != 0 || sb.RuneLen() != 0 {
		t.Fatalf("after Clear, Len=%d RuneLen=%d", sb.Len(), sb.RuneLen())
	}
	sb.Append("αβγ")
	if sb.RuneLen() != 3 {
		t.Fatalf("after Clear+Append, RuneLen=%d, want 3", sb.RuneLen())
	}
}

func BenchmarkM4F07RecordCompareAndEqual(b *testing.B) {
	r1 := NewRecordVal(4, true)
	r1.PutFieldInit(1, "A", IntVal{V: 1})
	r1.PutFieldInit(2, "B", IntVal{V: 2})
	r1.PutFieldInit(3, "C", IntVal{V: 3})
	r1.PutFieldInit(4, "D", IntVal{V: 4})
	r2 := NewRecordVal(4, true)
	r2.PutFieldInit(1, "A", IntVal{V: 1})
	r2.PutFieldInit(2, "B", IntVal{V: 2})
	r2.PutFieldInit(3, "C", IntVal{V: 3})
	r2.PutFieldInit(4, "D", IntVal{V: 5})

	b.Run("CompareOrdered", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			_, _ = CompareValuesOrdered(r1, r2)
		}
	})
	b.Run("ValuesEqual", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			_ = ValuesEqual(r1, r2)
		}
	})
}

func BenchmarkM4F08StringBuilderAppend(b *testing.B) {
	sb := NewStringBuilderVal(4096)
	chunk := "telemetry_packet_αβγ_0123456789"
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		sb.Clear()
		for j := 0; j < 100; j++ {
			sb.Append(chunk)
		}
		_ = sb.ToString()
	}
}

func TestM4F10TreeWalkEnvReuseAndShadowing(t *testing.T) {
	// Nested let-chains, shadowing in non-tail operands, and escaped closure capture
	// must all preserve exact lexical scoping in TreeWalk Eval.
	src := `
let f x =
    let a = x + 1
    let b = a + 2
    let c = (let a = 100 in a + b) + a
    let clos = fn y -> a + b + y
    let a = 999
    c + clos 5 + a
f 10
`
	prog := compileSourceToIR(t, src)
	gotBC, err := NewVM(prog).Run()
	if err != nil {
		t.Fatalf("BC Run failed: %v", err)
	}
	gotTW, err := NewVM(prog).RunTreeWalk()
	if err != nil {
		t.Fatalf("TW Run failed: %v", err)
	}
	// a=11, b=13, c=(100+13)+11=124, clos 5 = 11+13+5=29, shadow a=999 -> 124+29+999=1152
	if !ValuesEqual(gotBC, IntVal{V: 1152}) || !ValuesEqual(gotTW, gotBC) {
		t.Fatalf("parity mismatch: BC=%v TW=%v want=1152", gotBC, gotTW)
	}
}

func TestM4F11SinglePassMetaAndRefreshProgramParity(t *testing.T) {
	src := `
type Pair = { mutable X: int; Y: int }
let p = { X = 10; Y = 20 }
p.X <- p.X + p.Y
p.X
`
	prog := compileSourceToIR(t, src)
	vm := NewVM(prog)
	xSym := prog.Strings.InternString("X")
	ySym := prog.Strings.InternString("Y")
	if !vm.mutatedFields[xSym] || vm.mutatedFields[ySym] {
		t.Fatalf("unexpected mutatedFields: X=%v Y=%v", vm.mutatedFields[xSym], vm.mutatedFields[ySym])
	}
	if int(xSym) >= len(vm.symNames) || vm.symNames[xSym] != "X" || vm.symNames[ySym] != "Y" {
		t.Fatalf("symNames cache missing record fields")
	}
	got, err := vm.Run()
	if err != nil || !ValuesEqual(got, IntVal{V: 30}) {
		t.Fatalf("Run = (%v, %v), want 30", got, err)
	}
	// RefreshProgram re-runs single-pass metadata & compileBytecodeWithMeta cleanly.
	vm.RefreshProgram()
	got2, err := vm.Run()
	if err != nil || !ValuesEqual(got2, IntVal{V: 30}) {
		t.Fatalf("post-RefreshProgram Run = (%v, %v), want 30", got2, err)
	}
}

func BenchmarkM4F10TreeWalkLetChain(b *testing.B) {
	src := `
let f n =
    let a = n + 1
    let b = a + 2
    let c = b + 3
    let d = c + 4
    let e = d + 5
    e
let rec loop i acc =
    if i <= 0 then acc
    else loop (i - 1) (acc + f i)
loop 100 0
`
	prog := compileSourceToIR(b, src)
	vm := NewVM(prog)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := vm.RunTreeWalk(); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM4F11RefreshProgram(b *testing.B) {
	src := `
type Telemetry = { mutable Alt: int; Vel: int; Pitch: int; Yaw: int }
let t = { Alt = 100; Vel = 20; Pitch = 5; Yaw = 1 }
t.Alt <- t.Alt + t.Vel
t.Alt + t.Pitch + t.Yaw
`
	prog := compileSourceToIR(b, src)
	vm := NewVM(prog)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		vm.RefreshProgram()
	}
}

func TestW3F01SetGlobalSlotCapReuse(t *testing.T) {
	prog := compileSourceToIR(t, `let x = 1; x`)
	vm := NewVM(prog)
	initCap := cap(vm.globalSlots)
	if initCap < 256 {
		t.Fatalf("expected NewVM globalSlots cap >= 256, got %d", initCap)
	}
	ids := make([]token.StringID, 300)
	for i := range ids {
		name := fmt.Sprintf("w3_global_%d", i)
		ids[i] = prog.Strings.InternString(name)
	}
	// Pre-grow once then verify defining within capacity performs zero slice reallocations.
	vm.setGlobalSlot(ids[len(ids)-1], IntVal{V: 999})
	vm.syncGlobalSlots()
	capBefore := cap(vm.globalSlots)
	ptrBefore := &vm.globalSlots[0]
	for i, id := range ids {
		vm.setGlobalSlot(id, IntVal{V: int64(i)})
	}
	if cap(vm.globalSlots) != capBefore || &vm.globalSlots[0] != ptrBefore {
		t.Fatalf("setGlobalSlot reallocated backing array despite sufficient capacity (cap %d -> %d)", capBefore, cap(vm.globalSlots))
	}
	for i, id := range ids {
		if got, ok := vm.globalSlots[id].(IntVal); !ok || got.V != int64(i) {
			t.Fatalf("slot[%d]=%v, want %d", id, vm.globalSlots[id], i)
		}
	}
}

func TestW3F03ExecProtoStepAccountingAndDeref(t *testing.T) {
	// 1. Builtin reading vm.Steps mid-execution must see up-to-date steps and mutations propagate back.
	src := `
let mutable acc = 0
for i = 1 to 10 do
    acc <- acc + id i
acc
`
	prog := compileSourceToIR(t, src)
	vm := NewVM(prog)
	var seen []int64
	vm.DefineBuiltin("id", 1, func(curVM *VM, args []Value) (Value, error) {
		if curVM.Steps <= 0 {
			return nil, fmt.Errorf("expected positive vm.Steps inside builtin, got %d", curVM.Steps)
		}
		seen = append(seen, curVM.Steps)
		curVM.Steps += 5 // mutate vm.Steps inside builtin; execProto must reload it
		return args[0], nil
	})
	val, err := vm.Run()
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}
	if iv, ok := val.(IntVal); !ok || iv.V != 55 {
		t.Fatalf("got %v, want 55", val)
	}
	if len(seen) != 10 {
		t.Fatalf("expected 10 builtin step observations, got %d", len(seen))
	}
	for i := 1; i < len(seen); i++ {
		if seen[i] <= seen[i-1]+5 {
			t.Fatalf("vm.Steps did not strictly advance with builtin delta: %v", seen)
		}
	}
	if vm.Steps <= seen[len(seen)-1] {
		t.Fatalf("final vm.Steps=%d not updated past last builtin step %d", vm.Steps, seen[len(seen)-1])
	}

	// 2. Exact MaxSteps enforcement and cancellation check under stepCheckAt.
	loopProg := compileSourceToIR(t, `let rec spin n = if n <= 0 then 0 else spin (n - 1); spin 10000`)
	vmLim := NewVM(loopProg)
	vmLim.MaxSteps = 50
	if _, err := vmLim.Run(); !errors.Is(err, ErrStepLimitExceeded) {
		t.Fatalf("expected ErrStepLimitExceeded, got %v", err)
	}
	if vmLim.Steps != 51 {
		t.Fatalf("expected exact vm.Steps=51 at MaxSteps=50 limit, got %d", vmLim.Steps)
	}

	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	vmCtx := NewVM(loopProg)
	vmCtx.Ctx = ctx
	if _, err := vmCtx.Run(); !errors.Is(err, ErrExecutionCancelled) {
		t.Fatalf("expected ErrExecutionCancelled, got %v", err)
	}

	// 3. try/with caught exception keeps vm.Steps intact.
	tryProg := compileSourceToIR(t, `try failwith "boom" with _ -> 42`)
	vmTry := NewVM(tryProg)
	valTry, err := vmTry.Run()
	if err != nil {
		t.Fatalf("try/with failed: %v", err)
	}
	if iv, ok := valTry.(IntVal); !ok || iv.V != 42 {
		t.Fatalf("try/with got %v, want 42", valTry)
	}
	if vmTry.Steps == 0 {
		t.Fatalf("expected non-zero vm.Steps after caught try/with")
	}
}

func BenchmarkW3F01DefineGlobals300(b *testing.B) {
	prog := compileSourceToIR(b, `let x = 1; x`)
	names := make([]string, 300)
	for i := range names {
		names[i] = fmt.Sprintf("Std.fn_%d", i)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		vm := NewVM(prog)
		for j, name := range names {
			vm.DefineGlobal(name, IntVal{V: int64(j)})
		}
	}
}

func TestW3F08TreeWalkCurriedTCOAndShadowingParity(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want int64
	}{
		{
			name: "tail_rec_3arg",
			src: `
let rec loop n a b =
    if n <= 0 then a + b
    else loop (n - 1) (a + n) (b + 1)
loop 200 0 0
`,
			want: 20100 + 200,
		},
		{
			name: "param_shadowing_curried",
			src: `
let f x = fn x -> x * 10
let g = fn x -> fn x -> fn y -> x + y
f 1 7 + g 1 2 3
`,
			want: 75,
		},
		{
			name: "non_tail_curried_and_capture",
			src: `
let makeAdder k = fn a b -> k + a + b
let add10 = makeAdder 10
let rec sumNonTail n =
    if n <= 0 then 0
    else add10 n (sumNonTail (n - 1))
sumNonTail 5
`,
			want: 65,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := compileSourceToIR(t, tc.src)
			vmBC := NewVM(prog)
			bcVal, err := vmBC.Run()
			if err != nil {
				t.Fatalf("bytecode Run failed: %v", err)
			}
			vmTW := NewVM(prog)
			twVal, err := vmTW.RunTreeWalk()
			if err != nil {
				t.Fatalf("RunTreeWalk failed: %v", err)
			}
			if bcVal.String() != twVal.String() {
				t.Fatalf("bytecode=%v != treewalk=%v", bcVal, twVal)
			}
			if iv, ok := twVal.(IntVal); !ok || iv.V != tc.want {
				t.Fatalf("got %v, want %d", twVal, tc.want)
			}
		})
	}
}

func TestW6F01SuperinstructionsAndUnboxedADT(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "unboxed_adt_all_payloads_and_nesting",
			src: `
type Val = Zero | I of int | F of float | B of bool | U of unit | S of string | Wrap of Val
let unwrap v =
    match v with
    | Zero -> 0
    | I n -> n
    | F x -> if x > 3.0 then 3 else 0
    | B b -> if b then 1 else 0
    | U () -> 7
    | S s -> if s == "hello" then 5 else 0
    | Wrap (I k) -> k * 10
    | Wrap _ -> -1
let a = unwrap Zero + unwrap (I 10) + unwrap (F 3.5) + unwrap (B true) + unwrap (U ()) + unwrap (S "hello") + unwrap (Wrap (I 4))
a
`,
			want: "66",
		},
		{
			name: "unboxed_adt_escape_collections_sprintf_eq_capture_mut",
			src: `
type Op = Add of int | Sub of int | Zero
let x = Add 5
let y = Add 5
let z = Sub 5
let eq1 = if x == y && x != z && Zero == Zero && Add 1 != Add 2 then 1 else 0
let f () = match x with Add k -> k | _ -> 0
let mutable m = Add 10
m <- Sub 3
let mVal = match m with Sub k -> k | _ -> 0
let recVal = { op = Add 8 }
let rVal = match recVal.op with Add k -> k | _ -> 0
let s = $"{x}:{Zero}"
let okS = if s == "Add(5):Zero" then 100 else 0
eq1 + f () + mVal + rVal + okS
`,
			want: "117",
		},
		{
			name: "unboxed_adt_top_level_return_tagname",
			src: `
type Res = OkVal of int | ErrVal of string
OkVal 42
`,
			want: "OkVal(42)",
		},
		{
			name: "superinstr_arith_cmp_nan_and_string_fallback",
			src: `
let mutable sum = 0
for i = 1 to 10 do
    sum <- sum + i
let mutable fsum = 0.0
for i = 1 to 4 do
    fsum <- fsum + 0.5
let mutable acc = ""
let step = "a"
for i = 1 to 3 do
    acc <- acc + step
let nan = 0.0 / 0.0
let nanLt = if nan < 1.0 then 1000 else 0
let nanLe = if nan <= 1.0 then 1000 else 0
let nanGt = if nan > 1.0 then 1000 else 0
let nanGe = if nan >= 1.0 then 1000 else 0
let nanEq = if nan == nan then 1000 else 0
let nanNeq = if nan != nan then 1 else 0
let fOk = if fsum == 2.0 then 10 else 0
let sOk = if acc == "aaa" then 100 else 0
sum + fOk + sOk + nanLt + nanLe + nanGt + nanGe + nanEq + nanNeq
`,
			want: "166",
		},
		{
			name: "superinstr_boxed_refcell_in_loop",
			src: `
let mutable acc = 0
let peek () = acc
for i = 1 to 10 do
    acc <- acc + i
peek ()
`,
			want: "55",
		},
		{
			name: "fast_arity_6_tail_rec_and_partial",
			src: `
let rec step6 n a b c d e =
    if n <= 0 then a + b + c + d + e
    else step6 (n - 1) (a + 1) (b + 2) (c + 3) (d + 4) (e + 5)
let part = step6 10 1 2
part 3 4 5
`,
			want: "165",
		},
		{
			name: "large_adt_switch_local",
			src: `
type K = K0 | K1 of int | K2 of int | K3 of int | K4 of int | K5 of int | K6 of int
let eval k =
    match k with
    | K0 -> 0
    | K1 x -> x + 1
    | K2 x -> x + 2
    | K3 x -> x + 3
    | K4 x -> x + 4
    | K5 x -> x + 5
    | K6 x -> x + 6
eval K0 + eval (K1 10) + eval (K3 20) + eval (K6 30)
`,
			want: "70",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := compileSourceToIR(t, tc.src)
			vmBC := NewVM(prog)
			bcVal, err := vmBC.Run()
			if err != nil {
				t.Fatalf("bytecode Run failed: %v", err)
			}
			vmTW := NewVM(prog)
			twVal, err := vmTW.RunTreeWalk()
			if err != nil {
				t.Fatalf("RunTreeWalk failed: %v", err)
			}
			if bcVal.String() != twVal.String() {
				t.Fatalf("bytecode=%v != treewalk=%v", bcVal, twVal)
			}
			if bcVal.String() != tc.want {
				t.Fatalf("got %q, want %q", bcVal.String(), tc.want)
			}
		})
	}

	// Verify peephole superinstructions actually fire and ADTMatchLoop500 stays low-alloc.
	adtSrc := `
type Op = Add of int | Sub of int | Zero
let eval op acc =
    match op with
    | Add k -> acc + k
    | Sub k -> acc - k
    | Zero -> 0
let mutable acc = 0
for i = 1 to 500 do
    acc <- eval (Add i) acc
acc
`
	prog := compileSourceToIR(t, adtSrc)
	vm := NewVM(prog)
	if v, err := vm.Run(); err != nil || v.String() != "125250" {
		t.Fatalf("ADTMatchLoop500 got (%v, %v), want 125250", v, err)
	}
	foundSuper := false
	for _, p := range vm.Bytecode().Protos {
		for _, ins := range p.Code {
			if ins.Op == OpSwitchLocal || ins.Op == OpLoadADTPayloadToLocal || ins.Op == OpStoreLocalDirectPop || ins.Op == OpBinOpLocals {
				foundSuper = true
				break
			}
		}
	}
	if !foundSuper {
		t.Fatalf("expected peephole superinstructions to be emitted for ADTMatchLoop500")
	}
	allocs := testing.AllocsPerRun(50, func() {
		if _, err := vm.Run(); err != nil {
			t.Fatal(err)
		}
	})
	if allocs > 12 {
		t.Fatalf("ADTMatchLoop500 allocs/run = %.1f, want <= 12 (unboxed bcADT regression)", allocs)
	}
}
