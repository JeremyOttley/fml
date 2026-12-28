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
