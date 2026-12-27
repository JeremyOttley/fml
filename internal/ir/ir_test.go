package ir

import (
	"testing"
	"unsafe"

	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func TestIRSpec(t *testing.T) {
	t.Parallel()
	if irKindCount > 10 {
		t.Fatalf("IR instruction count %d exceeds architectural ceiling of 10", irKindCount)
	}
	if sz := unsafe.Sizeof(IRInstr{}); sz > 32 {
		t.Fatalf("IRInstr size %d exceeds 32-byte cache-line packing requirement", sz)
	}

	prog := NewProgram(64, nil)
	c1 := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 10})
	c2 := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 20})
	sum := prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: uint32(c1), Arg1: uint32(c2)})
	prog.Root = sum

	if len(prog.Instrs) != 3 || prog.Instrs[sum].Kind != IRPrim {
		t.Fatalf("unexpected emitted instructions: %+v", prog.Instrs)
	}
}

func TestAppendProgramLowerFromAndComputeMutatedFields(t *testing.T) {
	t.Parallel()
	st := token.NewStringTable(2048, 256)
	baseSrc := `
type Box = { mutable Count: int; Label: string }
type Shape = | Circle of float | Point
let mutable acc = 0
let b = { Count = 1; Label = "a" }
let f x = x + acc
`
	a1 := ast.NewArena(256, 256, st)
	p1, r1, err := parser.ParseSource([]byte(baseSrc), a1)
	if err != nil {
		t.Fatalf("parse base failed: %v", err)
	}
	c1 := types.NewChecker(p1.Arena, nil)
	if _, err := c1.Infer(r1); err != nil {
		t.Fatalf("infer base failed: %v", err)
	}
	dst := Lower(p1.Arena, c1.Types, r1)
	baseStmtCount := len(p1.Arena.ExtraSlice(p1.Arena.Get(r1).Left, p1.Arena.Get(r1).Right))

	deltaSrc := baseSrc + `
b.Count <- b.Count + 1
acc <- 5
let arr = [| 1; 2 |]
Array.set arr 0 9
let msg = $"cnt={b.Count:d}"
let b2 = { b with Label = msg }
let neg = -b.Count
let t = (b2.Count, [1; 2], Circle 3.0)
let m =
    match Circle 1.0 with
    | Circle r -> r
    | Point -> 0.0
for i = 1 to 2 do acc <- acc + i
let clo = fn z -> z + b.Count + acc
(t, m, clo 1, arr)
`
	a2 := ast.NewArena(512, 512, st)
	p2, r2, err := parser.ParseSource([]byte(deltaSrc), a2)
	if err != nil {
		t.Fatalf("parse delta failed: %v", err)
	}
	c2 := types.NewChecker(p2.Arena, nil)
	if _, err := c2.Infer(r2); err != nil {
		t.Fatalf("infer delta failed: %v", err)
	}
	delta := LowerFrom(p2.Arena, c2.Types, r2, "", baseStmtCount)
	mutated := delta.ComputeMutatedFields()
	if !mutated[st.InternString("Count")] {
		t.Fatalf("expected Count in ComputeMutatedFields, got %v", mutated)
	}
	beforeLen := len(dst.Instrs)
	newRoot := AppendProgram(dst, delta)
	if newRoot == NoInstr || int(newRoot) < beforeLen || int(newRoot) >= len(dst.Instrs) {
		t.Fatalf("unexpected relocated root %d (before=%d after=%d)", newRoot, beforeLen, len(dst.Instrs))
	}
	if AppendProgram(dst, nil) != NoInstr {
		t.Fatalf("expected NoInstr when appending nil program")
	}
	var nilProg *Program
	if got := nilProg.ComputeMutatedFields(); got != nil {
		t.Fatalf("expected nil mutated fields for nil program, got %v", got)
	}
	// Cover AppendProgram relocation for AllocArray, LoadADTPayload.Arg1, and StoreArrayElem
	srcRef := NewProgram(16, st)
	c0 := srcRef.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
	c9 := srcRef.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 9})
	arrVal := srcRef.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocArray, Arg0: 0, Arg1: 0})
	stArr := srcRef.Emit(IRInstr{Kind: IRStore, SubOp: StoreArrayElem, Arg0: uint32(arrVal), Arg1: uint32(c0), Aux: uint32(c9)})
	sIdx, sCnt := srcRef.AddExtra([]InstrID{arrVal, stArr})
	srcRef.Root = srcRef.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: sIdx, Arg1: sCnt})
	if AppendProgram(dst, srcRef) == NoInstr {
		t.Fatalf("expected valid relocated root for AllocArray/StoreArrayElem")
	}
}

func TestClosureConversionEdgeCases(t *testing.T) {
	t.Parallel()
	// Empty program is a no-op
	empty := NewProgram(0, nil)
	ConvertClosures(empty)

	// Program with NoInstr root falls back to scanning all IRFn instructions
	st := token.NewStringTable(64, 16)
	xSym := st.InternString("x")
	ySym := st.InternString("y")
	p := NewProgram(16, st)
	c1 := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
	p.Emit(IRInstr{Kind: IRLet, Arg0: uint32(c1), Arg1: uint32(NoInstr), Data: uint64(xSym)})
	vx := p.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
	fnID := p.Emit(IRInstr{Kind: IRFn, Arg0: uint32(vx), Arg1: uint32(NoInstr), Data: uint64(ySym)})
	p.Root = NoInstr
	ConvertClosures(p)
	if p.Instrs[fnID].Flags&IRFlagClosed == 0 || p.Instrs[fnID].Aux != 1 {
		t.Fatalf("expected fallback ConvertClosures to capture x, got %+v", p.Instrs[fnID])
	}

	// Unreachable dead IRFn is closed with 0 captures; closure capturing across sprintf, for-in, for-to, try-with, record update, store
	src := `
type Rec = { A: int; B: int }
let outer baseVal =
    let mutable acc = baseVal
    let r = { A = baseVal; B = 1 }
    fn k ->
        let msg = $"k={k} acc={acc}"
        for i = 1 to 2 do acc <- acc + i
        for x in [1; 2] do acc <- acc + x
        let r2 = { r with B = k }
        let v = try acc + r2.A with | e -> 0
        (msg, v)
outer 5
`
	pr, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(pr.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(pr.Arena, chk.Types, root)
	// Emit an unreachable dead IRFn and re-run ConvertClosures
	deadBody := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
	deadFn := prog.Emit(IRInstr{Kind: IRFn, Arg0: uint32(deadBody), Arg1: uint32(NoInstr), Data: uint64(prog.Strings.InternString("dead"))})
	ConvertClosures(prog)
	if prog.Instrs[deadFn].Flags&IRFlagClosed == 0 || prog.Instrs[deadFn].Aux != 0 {
		t.Fatalf("expected unreachable IRFn to be closed with 0 captures, got %+v", prog.Instrs[deadFn])
	}
}

func TestLowerOOPQuoteExtAndPatternsUnit(t *testing.T) {
	t.Parallel()
	src := `
type Base(x: int) =
    member this.X () = x

type Sub(x: int) =
    inherit Base(x)
    val mutable v : int
    member this.Bump () = v <- v + 1

type System.Int32 with
    member this.Double () = this * 2

let q = <@ let a = 1 + 2 in (fn z -> z * a) 3 @>
let (|DivBy|_|) d n = if n % d == 0 then Some (n / d) else None
let check n arr =
    let r1 = match n with | DivBy 2 q -> q | _ -> 0
    let r2 = match arr with | [| a; b |] -> a + b | _ -> 0
    r1 + r2 + (5).Double ()
let s = Sub(1)
let useRes =
    let use r = "res"
    s.Bump ()
    (q, check 6 [| 1; 2 |], r)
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
	Optimize(prog)
	if prog.Root == NoInstr || len(prog.Instrs) == 0 {
		t.Fatalf("expected non-empty lowered IR")
	}

	// Cover fusion, algebraic simplification, constant folding, quote forms, and parameterized active patterns
	optSrc := `
let xs = [1; 2; 3; 4; 5; 6]
let f1 = xs |> List.map (fn x -> x + 1) |> List.map (fn x -> x * 2)
let f2 = xs |> List.filter (fn x -> x > 1) |> List.filter (fn x -> x < 6)
let f3 = xs |> List.map (fn x -> x * 2) |> List.filter (fn x -> x > 4)
let f4 = xs |> List.filter (fn x -> x > 2) |> List.map (fn x -> x + 10)
let f5 = xs |> List.map (fn x -> x + 1) |> List.fold (fn a b -> a + b) 0
let f6 = xs |> List.filter (fn x -> x > 2) |> List.fold (fn a b -> a + b) 0
let f7 = xs |> List.map (fn x -> x * 2) |> List.exists (fn x -> x > 8)
let f8 = xs |> List.map (fn x -> x * 2) |> List.forall (fn x -> x > 0)
let f9 = xs |> List.map (fn x -> x + 1) |> List.sum
let alg x y fx b =
    let a1 = (x + 0) + (0 + x) + (x - 0) + (x - x) + (x * 1) + (1 * x) + (x * 0) + (0 * x) + (x / 1)
    let a2 = ((x - y) + y) + ((x + 2) + 3) + ((x + 2) + (-2)) + ((x - 2) + 2)
    let a3 = ((x + y) - y) + ((y + x) - y) + ((x + 5) - 2) + ((x + 2) - 2) + ((x - 2) - 3)
    let f1 = (fx + 0.0) + (0.0 + fx) + (fx - 0.0) + (fx * 1.0) + (1.0 * fx) + (fx / 1.0)
    let b1 = (b && true) && (true && b) && (false && b) && (b && false) && (b && b) && (b && (not b)) && ((not b) && b)
    let b2 = (b || false) || (false || b) || (true || b) || (b || true) || (b || b) || (b || (not b)) || ((not b) || b)
    let c = not (not b)
    let d = if true then 1 + 2 else 3 * 4
    let e = if false then 1 else 5 - 2
    let f = 1.5 + 2.5 - 1.0 * 2.0 / 1.0
    let s = "a" ^ "b"
    (a1 + a2 + a3, f1, b1 || b2 || c, d, e, f, s)
let qAll = <@ (1, 2.5, true, "s", (), [1; 2], if true then 1 else 2, let y = 3 in y + 1, fn z -> z) @>
let qPipeR = <@ 2 |> (fn k -> k * 3) @>
let qPipeL = <@ (fn k -> k + 1) <| 4 @>
module type SIG = sig
    val keep : int
end
module type BASE = sig
    val x : int
end
module MakeMod (B: BASE) = struct
    let keep = B.x + 1
    let secret = B.x + 99
end
module Input = struct
    let x = 10
end
module Sealed : SIG = MakeMod(Input)
type PairCtor(a, b) =
    member this.Sum () = a + b
let pc = PairCtor (3, 4)
let (|EqPair|_|) p n = if fst p + snd p == n then Some n else None
let (|EqList|_|) ls n = if List.length ls == n then Some n else None
let (|EqArr|_|) ar n = if Array.length ar == n then Some n else None
let (|TotalDiv|TotalOther|) d n = if n % d == 0 then TotalDiv else TotalOther
let testActive k n =
    let a =
        match n with
        | EqPair (1, 2) v -> v
        | EqList [1; 2] v -> v
        | EqArr [| 1; 2 |] v -> v
        | EqPair (k, 1) v -> v
        | _ -> 0
    let b =
        match n with
        | TotalDiv 2 -> 1
        | TotalOther 2 -> 0
        | _ -> 0
    a + b
(f1, f2, f3, f4, f5, f6, f7, f8, f9, alg 5 2 1.5 true, qAll, qPipeR, qPipeL, Sealed.keep, pc.Sum (), testActive 2 3)
`
	p2, r2, err := parser.ParseSource([]byte(optSrc), nil)
	if err != nil {
		t.Fatalf("parse optSrc failed: %v", err)
	}
	chk2 := types.NewChecker(p2.Arena, nil)
	if _, err := chk2.Infer(r2); err != nil {
		t.Fatalf("infer optSrc failed: %v", err)
	}
	prog2 := Lower(p2.Arena, chk2.Types, r2)
	Optimize(prog2)
	if prog2.Root == NoInstr {
		t.Fatalf("expected valid optimized program")
	}
}

func TestComputeMutatedFieldsPreservesPriorTurnsAfterAppendProgram(t *testing.T) {
	t.Parallel()
	st := token.NewStringTable(2048, 256)
	turn1Src := "type Box(v: int) =\n    member this.Get () = v\n"
	a1 := ast.NewArena(256, 256, st)
	p1, r1, err := parser.ParseSource([]byte(turn1Src), a1)
	if err != nil {
		t.Fatalf("parse turn1 failed: %v", err)
	}
	c1 := types.NewChecker(p1.Arena, nil)
	if _, err := c1.Infer(r1); err != nil {
		t.Fatalf("infer turn1 failed: %v", err)
	}
	prog := Lower(p1.Arena, c1.Types, r1)
	turn1Stmts := len(p1.Arena.ExtraSlice(p1.Arena.Get(r1).Left, p1.Arena.Get(r1).Right))

	mut1 := prog.ComputeMutatedFields()
	if !mut1[st.InternString("Get")] {
		t.Fatalf("expected turn1 class method record store \"Get\" in ComputeMutatedFields, got %v", mut1)
	}

	// 1. LowerFrom keeps prior-turn statements in Instrs while pointing Root only at
	// statements from execFrom onward; ComputeMutatedFields must still retain "Get".
	turn2Src := turn1Src + "let b = Box 7\nb.Get ()\n"
	a2 := ast.NewArena(256, 256, st)
	p2, r2, err := parser.ParseSource([]byte(turn2Src), a2)
	if err != nil {
		t.Fatalf("parse turn2 failed: %v", err)
	}
	c2 := types.NewChecker(p2.Arena, nil)
	if _, err := c2.Infer(r2); err != nil {
		t.Fatalf("infer turn2 failed: %v", err)
	}
	lowerFromDelta := LowerFrom(p2.Arena, c2.Types, r2, "", turn1Stmts)
	if !lowerFromDelta.ComputeMutatedFields()[st.InternString("Get")] {
		t.Fatalf("LowerFrom ComputeMutatedFields dropped prior-turn field \"Get\"")
	}

	// 2. AppendProgram appends a turn with zero record stores and moves prog.Root to
	// the new delta root while turn 1's closures remain live in VM globals;
	// ComputeMutatedFields must still retain turn 1's mutated fields.
	a3 := ast.NewArena(64, 64, st)
	p3, r3, err := parser.ParseSource([]byte("let z = 1 + 2\nz\n"), a3)
	if err != nil {
		t.Fatalf("parse turn3 failed: %v", err)
	}
	c3 := types.NewChecker(p3.Arena, nil)
	if _, err := c3.Infer(r3); err != nil {
		t.Fatalf("infer turn3 failed: %v", err)
	}
	pureDelta := Lower(p3.Arena, c3.Types, r3)
	if len(pureDelta.ComputeMutatedFields()) != 0 {
		t.Fatalf("expected pure delta to have no record stores, got %v", pureDelta.ComputeMutatedFields())
	}
	prog.Root = AppendProgram(prog, pureDelta)

	mut2 := prog.ComputeMutatedFields()
	if !mut2[st.InternString("Get")] {
		t.Fatalf("ComputeMutatedFields dropped prior-turn mutated field \"Get\" after AppendProgram: %v", mut2)
	}
}

func BenchmarkLowerAndOptimize(b *testing.B) {
	src := []byte(`
let xs = [1; 2; 3; 4; 5; 6; 7; 8]
let total =
    xs
    |> List.filter (fn x -> x % 2 == 0)
    |> List.map (fn x -> x * 3)
    |> List.fold (fn acc x -> acc + x) 0
let rec fib n = if n <= 1 then n else fib (n - 1) + fib (n - 2)
total + fib 10
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		b.Fatal(err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		b.Fatal(err)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		prog := Lower(p.Arena, chk.Types, root)
		Optimize(prog)
	}
}
