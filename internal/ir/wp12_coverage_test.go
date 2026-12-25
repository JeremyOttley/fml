package ir

import (
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func wp12LowerAndOpt(t *testing.T, src string, opt bool) *Program {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v\nsource:\n%s", err, src)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v\nsource:\n%s", err, src)
	}
	prog := Lower(p.Arena, chk.Types, root)
	if err := Verify(prog); err != nil {
		t.Fatalf("Verify(lowered) failed: %v", err)
	}
	if opt {
		Optimize(prog)
		if err := Verify(prog); err != nil {
			t.Fatalf("Verify(optimized) failed: %v", err)
		}
	}
	return prog
}

func TestWP12VerifyAndHelpers(t *testing.T) {
	t.Parallel()

	t.Run("Verify_errors", func(t *testing.T) {
		t.Parallel()
		if err := Verify(nil); err == nil {
			t.Fatalf("expected error for nil program")
		}

		// Helper to make minimal program with 1 valid const at 0
		mk := func(ins IRInstr, extra ...uint32) *Program {
			st := token.NewStringTable(256, 32)
			p := &Program{
				Strings: st,
				Instrs: []IRInstr{
					{Kind: IRConst, SubOp: ConstInt, Data: 1},
					ins,
				},
				Extra: extra,
				Root:  1,
			}
			return p
		}

		cases := []struct {
			name string
			prog *Program
		}{
			{"bad_root", &Program{Instrs: []IRInstr{{Kind: IRConst, SubOp: ConstInt}}, Root: 5}},
			{"invalid_kind", mk(IRInstr{Kind: irKindCount})},
			{"invalid_const_subop", mk(IRInstr{Kind: IRConst, SubOp: ConstString + 1})},
			{"let_no_arg0", mk(IRInstr{Kind: IRLet, Arg0: uint32(NoInstr), Arg1: uint32(NoInstr)})},
			{"let_oob_arg0", mk(IRInstr{Kind: IRLet, Arg0: 99, Arg1: uint32(NoInstr)})},
			{"let_oob_arg1", mk(IRInstr{Kind: IRLet, Arg0: 0, Arg1: 99})},
			{"fn_no_arg0", mk(IRInstr{Kind: IRFn, Arg0: uint32(NoInstr)})},
			{"fn_oob_extra", mk(IRInstr{Kind: IRFn, Arg0: 0, Arg1: 0, Aux: 3})},
			{"app_bad_arg0", mk(IRInstr{Kind: IRApp, Arg0: 99, Arg1: 0})},
			{"app_bad_arg1", mk(IRInstr{Kind: IRApp, Arg0: 0, Arg1: 99})},
			{"switch_bad_arg0", mk(IRInstr{Kind: IRSwitch, Arg0: 99, Aux: uint32(NoInstr)})},
			{"switch_bad_aux", mk(IRInstr{Kind: IRSwitch, Arg0: 0, Aux: 99})},
			{"switch_oob_extra", mk(IRInstr{Kind: IRSwitch, Arg0: 0, Arg1: 0, Aux: uint32(NoInstr), Data: 2})},
			{"switch_bad_case_target", mk(IRInstr{Kind: IRSwitch, Arg0: 0, Arg1: 0, Aux: uint32(NoInstr), Data: 1}, 1, 99)},
			{"prim_invalid_subop", mk(IRInstr{Kind: IRPrim, SubOp: PrimSprintf + 1})},
			{"prim_seq_oob_extra", mk(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: 0, Arg1: 3})},
			{"prim_seq_bad_elem", mk(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: 0, Arg1: 1}, 99)},
			{"prim_sprintf_odd", mk(IRInstr{Kind: IRPrim, SubOp: PrimSprintf, Arg0: 0, Arg1: 1}, 0)},
			{"prim_sprintf_oob", mk(IRInstr{Kind: IRPrim, SubOp: PrimSprintf, Arg0: 0, Arg1: 2})},
			{"prim_sprintf_bad_expr", mk(IRInstr{Kind: IRPrim, SubOp: PrimSprintf, Arg0: 0, Arg1: 2}, 99, 0)},
			{"prim_unary_bad_arg0", mk(IRInstr{Kind: IRPrim, SubOp: PrimNeg, Arg0: 99})},
			{"prim_binary_bad_arg0", mk(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: 99, Arg1: 0})},
			{"prim_binary_bad_arg1", mk(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Arg0: 0, Arg1: 99})},
			{"alloc_invalid_subop", mk(IRInstr{Kind: IRAlloc, SubOp: AllocADT + 1})},
			{"alloc_adt_bad_arg0", mk(IRInstr{Kind: IRAlloc, SubOp: AllocADT, Arg0: 99})},
			{"alloc_rec_odd", mk(IRInstr{Kind: IRAlloc, SubOp: AllocRecord, Arg0: 0, Arg1: 1}, 0)},
			{"alloc_rec_oob", mk(IRInstr{Kind: IRAlloc, SubOp: AllocRecord, Arg0: 0, Arg1: 2})},
			{"alloc_rec_bad_aux", mk(IRInstr{Kind: IRAlloc, SubOp: AllocRecord, Flags: 1, Arg0: 0, Arg1: 0, Aux: 99})},
			{"alloc_rec_bad_val", mk(IRInstr{Kind: IRAlloc, SubOp: AllocRecord, Arg0: 0, Arg1: 2}, 1, 99)},
			{"alloc_tuple_oob", mk(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: 0, Arg1: 2})},
			{"alloc_tuple_bad_elem", mk(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: 0, Arg1: 1}, 99)},
			{"load_invalid_subop", mk(IRInstr{Kind: IRLoad, SubOp: LoadListIsEmpty + 1, Arg0: 0})},
			{"load_bad_arg0", mk(IRInstr{Kind: IRLoad, SubOp: LoadTupleElem, Arg0: 99})},
			{"load_adt_bad_arg1", mk(IRInstr{Kind: IRLoad, SubOp: LoadADTPayload, Arg0: 0, Arg1: 99})},
			{"store_invalid_subop", mk(IRInstr{Kind: IRStore, SubOp: StoreRecordField + 1})},
			{"store_var_bad_arg1", mk(IRInstr{Kind: IRStore, SubOp: StoreVar, Arg1: 99})},
			{"store_arr_bad_arg0", mk(IRInstr{Kind: IRStore, SubOp: StoreArrayElem, Arg0: 99, Arg1: 0, Aux: 0})},
			{"store_arr_bad_arg1", mk(IRInstr{Kind: IRStore, SubOp: StoreArrayElem, Arg0: 0, Arg1: 99, Aux: 0})},
			{"store_arr_bad_aux", mk(IRInstr{Kind: IRStore, SubOp: StoreArrayElem, Arg0: 0, Arg1: 0, Aux: 99})},
			{"store_rec_bad_arg0", mk(IRInstr{Kind: IRStore, SubOp: StoreRecordField, Arg0: 99, Arg1: 0})},
			{"store_rec_bad_arg1", mk(IRInstr{Kind: IRStore, SubOp: StoreRecordField, Arg0: 0, Arg1: 99})},
		}

		for _, tc := range cases {
			if err := Verify(tc.prog); err == nil {
				t.Errorf("%s: expected Verify error, got nil", tc.name)
			}
		}

		// Valid cases for all special kinds in Verify + VisitChildren
		valid := &Program{
			Strings: token.NewStringTable(256, 32),
			Instrs: []IRInstr{
				{Kind: IRConst, SubOp: ConstInt, Data: 1},                                // 0
				{Kind: IRVar, Data: 1},                                                   // 1
				{Kind: IRFn, Arg0: 0, Arg1: 0, Aux: 1, Data: 1},                          // 2 (extra[0])
				{Kind: IRPrim, SubOp: PrimSprintf, Arg0: 1, Arg1: 2},                     // 3 (extra[1:3])
				{Kind: IRAlloc, SubOp: AllocRecord, Flags: 1, Arg0: 3, Arg1: 2, Aux: 0},  // 4 (extra[3:5])
				{Kind: IRLoad, SubOp: LoadADTPayload, Arg0: 0, Arg1: 1},                  // 5
				{Kind: IRStore, SubOp: StoreVar, Arg1: 0, Data: 1},                       // 6
				{Kind: IRStore, SubOp: StoreArrayElem, Arg0: 0, Arg1: 0, Aux: 0},         // 7
				{Kind: IRStore, SubOp: StoreRecordField, Arg0: 0, Arg1: 0, Data: 1},      // 8
			},
			Extra: []uint32{1, 0, 0, 1, 0},
			Root:  8,
		}
		if err := Verify(valid); err != nil {
			t.Fatalf("expected valid program, got %v", err)
		}
		var visited int
		for i := range valid.Instrs {
			valid.VisitChildren(InstrID(i), func(InstrID) { visited++ })
		}
		if visited == 0 {
			t.Fatalf("expected VisitChildren to visit children")
		}
	})

	t.Run("LetExportsBinding_and_SeqBlockExportsLets", func(t *testing.T) {
		t.Parallel()
		prog := &Program{
			Instrs: []IRInstr{
				{Kind: IRConst, SubOp: ConstInt, Data: 1},                           // 0
				{Kind: IRLet, Flags: IRFlagRec, Arg0: 0, Arg1: 2},                   // 1 -> chains to 2
				{Kind: IRLet, Flags: IRFlagRec, Arg0: 0, Arg1: uint32(NoInstr)},     // 2 -> exports
				{Kind: IRLet, Flags: IRFlagRec, Arg0: 0, Arg1: 0},                   // 3 -> body is Const (not rec let)
				{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: 0, Arg1: 1},               // 4 -> ends in 1 (exports)
				{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: 1, Arg1: 1},               // 5 -> nested seqblock 4 (exports)
				{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: 99, Arg1: 1},              // 6 -> oob extra
				{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: 2, Arg1: 1},               // 7 -> oob instr
			},
			Extra: []uint32{1, 4, 99},
		}
		if LetExportsBinding(prog, prog.Instrs[0]) {
			t.Fatalf("non-let should not export")
		}
		if !LetExportsBinding(prog, prog.Instrs[1]) {
			t.Fatalf("mutual rec chain ending in NoInstr should export")
		}
		if LetExportsBinding(prog, prog.Instrs[3]) {
			t.Fatalf("rec let with non-rec body should not export")
		}
		if SeqBlockExportsLets(prog, prog.Instrs[0]) {
			t.Fatalf("non-seqblock should not export")
		}
		if !SeqBlockExportsLets(prog, prog.Instrs[5]) {
			t.Fatalf("nested exporting seqblock should export")
		}
		if SeqBlockExportsLets(prog, prog.Instrs[6]) || SeqBlockExportsLets(prog, prog.Instrs[7]) {
			t.Fatalf("oob seqblock should return false")
		}
	})
}

func TestWP12LowerCompExprBranchesAndSequences(t *testing.T) {
	t.Parallel()
	src := `
let maybeInt = {
    Bind = fn m f -> match m with | Some v -> f v | None -> None
    Return = fn x -> Some x
    ReturnFrom = fn m -> m
    Zero = fn () -> None
    Combine = fn a b -> match a with | Some _ -> b | None -> None
    Yield = fn x -> Some x
    YieldFrom = fn m -> m
}

let ce1 x = maybeInt {
    if x > 0 then
        return 1
    else
        return 2
    return 3
}

let ce2 x = async {
    if x > 0 then
        ()
    return 4
}

let ce3 x = maybeInt {
    match x with
    | 0 -> return 10
    | _ -> return 20
    return 30
}

let ce4 x = maybeInt {
    try
        return x
    with
    | _ -> return 0
    return 5
}

let ce5 x = maybeInt {
    try
        return x
    finally
        ()
    return 6
}

let ce6 () = maybeInt {
    let a = 1
    ()
    yield 1
    yield! Some 2
    return! Some a
}

let ce7 () = option {
    use! r = Some { Dispose = fn () -> () }
    use d = { Dispose = fn () -> () }
    return 42
}

let ce8 () = async {
    ()
}

let a1 = async {
    let! x = Async.Return 1
    if x > 0 then
        return x + 1
    else
        return 0
}

(ce1 1, ce2 1, ce3 0, ce4 1, ce5 1, ce6 (), ce7 (), ce8 (), a1)
`
	wp12LowerAndOpt(t, src, true)
}

func TestWP12LowerOOPExtensionsModulesAndPatterns(t *testing.T) {
	t.Parallel()
	src := `
type Base(x: int) =
    val a : int
    val b : float
    val c : bool
    val d : string
    val e : unit
    member this.GetX () = x
    member this.SelfCall () = this.GetX ()
    static member Base.Make v = v + 1

type PairClass(a, b) =
    inherit Base(a)
    member this.Total () = a + b + this.GetX ()
    static member PairClass.Zero () = 0

type SimpleObj =
    abstract Ping : unit -> int

let obj1 = { new SimpleObj with member _.Ping () = 1 }
let obj2 = { new SimpleObj with member this.Ping () = 2 }

type System.Int32 with
    member x.Inc () = x + 1
    member x.Dec () = x - 1

type System.Double with
    member x.Half () = x / 2.0

type System.String with
    member s.Self () = s

type System.Boolean with
    member b.Flip () = not b

let (|Even|Odd|) n = if n % 2 == 0 then Even n else Odd n
let (|Pos|_|) n = if n > 0 then Some n else None

module RichMod = struct
    let (p1, p2) = (10, 20)
    let [l1; l2] = [1; 2]
    let h :: tl = [3; 4]
    let (a1 as a2) = 5
    let (b1 & b2) = 6
    let { fx = fv } = { fx = 7 }
    let Some sv = Some 8
    let (Even ev) = 4
    let (Pos pv) = 9
    let rec even n = if n == 0 then true else odd (n - 1)
    and odd n = if n == 0 then false else even (n - 1)
    module Inner = struct
        let k = 100
    end
    type NestedClass(v: int) =
        member _.Val () = v
end

let disp () =
    use (r1, r2) = ({ Dispose = fn () -> () }, { Dispose = fn () -> () })
    let s1 = $"plain literal"
    let s2 = $"num={RichMod.p1:d} flt={1.5:f2}"
    (s1, s2, Base.Make 1, PairClass.Zero (), obj1.Ping (), obj2.Ping (), (1).Inc (), (2.0).Half (), "hi".Self (), true.Flip ())

disp ()
`
	wp12LowerAndOpt(t, src, true)
}

func TestWP12LowerSeqYieldsAndInterpEdge(t *testing.T) {
	t.Parallel()
	src := `
let s = seq {
    let mutable i = 0
    while i < 3 do
        yield i
        i <- i + 1
    for j = 0 to 2 do
        yield j
    for k in [1; 2] do
        yield! seq { yield k }
    match i with
    | 3 -> yield 99
    | _ -> yield 0
    try
        yield 7
    with
    | _ -> yield 8
    try
        yield 9
    finally
        ()
}
s
`
	wp12LowerAndOpt(t, src, true)

	// Test lowerInterpolatedString with empty and multi-literal AST directly
	st := token.NewStringTable(256, 32)
	arena := ast.NewArena(32, 32, st)
	emptyInterp := arena.Add(ast.Node{Kind: ast.KindInterpolatedString, Left: 0, Right: 0})
	progEmpty := Lower(arena, types.NewTypeArena(32, st), emptyInterp)
	if progEmpty.Instrs[progEmpty.Root].Kind != IRConst || progEmpty.Instrs[progEmpty.Root].SubOp != ConstString {
		t.Fatalf("expected ConstString for empty interpolated string")
	}

	sA := arena.Strings.InternString("hello ")
	sB := arena.Strings.InternString("world")
	nA := arena.Add(ast.Node{Kind: ast.KindString, Data: uint64(sA)})
	nB := arena.Add(ast.Node{Kind: ast.KindString, Data: uint64(sB)})
	start, count := arena.AddExtra([]ast.NodeID{nA, nB})
	multiLit := arena.Add(ast.Node{Kind: ast.KindInterpolatedString, Left: start, Right: count})
	progMulti := Lower(arena, types.NewTypeArena(32, st), multiLit)
	rootIns := progMulti.Instrs[progMulti.Root]
	if rootIns.Kind != IRConst || rootIns.SubOp != ConstString || arena.Strings.String(token.StringID(rootIns.Data)) != "hello world" {
		t.Fatalf("expected folded 'hello world', got %+v", rootIns)
	}
}

func TestWP12OptimizeAlgebraicSimplifications(t *testing.T) {
	t.Parallel()
	src := `
fn (x: int) (y: int) (f: float) (b: bool) ->
    let a1 = x + 0 in
    let a2 = 0 + x in
    let a3 = (x - y) + y in
    let a4 = (x + 2) + 3 in
    let a5 = (x - 3) + 3 in
    let a6 = (x - 2) + 5 in
    let s1 = x - 0 in
    let s2 = x - x in
    let s3 = (x + y) - y in
    let s4 = (y + x) - y in
    let s5 = (x + 5) - 2 in
    let s6 = (x + 5) - 5 in
    let s7 = (x - 2) - 3 in
    let m1 = x * 1 in
    let m2 = 1 * x in
    let m3 = x * 0 in
    let m4 = 0 * x in
    let d1 = x / 1 in
    let fl1 = f + 0.0 in
    let fl2 = 0.0 + f in
    let fl3 = f - 0.0 in
    let fl4 = f * 1.0 in
    let fl5 = 1.0 * f in
    let fl6 = f / 1.0 in
    let b1 = (b && true) || (true && b) in
    let b2 = (false && b) || (b && false) in
    let b3 = (b && b) || (b && not b) || (not b && b) in
    let b4 = (b || false) && (false || b) in
    let b5 = (true || b) && (b || true) in
    let b6 = (b || b) && (b || not b) && (not b || b) in
    let c1 = (x == x) && (x <= x) && (x >= x) in
    let c2 = (x <> x) || (x < x) || (x > x) in
    let cmp = x < y in
    let c3 = (cmp == true) && (cmp == false) && (true == cmp) && (false == cmp) in
    let c4 = (cmp <> false) && (cmp <> true) && (false <> cmp) && (true <> cmp) in
    (a1 + a2 + a3 + a4 + a5 + a6 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + m1 + m2 + m3 + m4 + d1,
     fl1 + fl2 + fl3 + fl4 + fl5 + fl6,
     b1 && b2 && b3 && b4 && b5 && b6 && c1 && c2 && c3 && c4)
`
	wp12LowerAndOpt(t, src, true)
}

func TestWP12OptimizeStdlibFusionAndInlining(t *testing.T) {
	t.Parallel()
	src := `
let f1 (xs: int list) (arr: int array) (o: int option) (r: Result<int, string>) =
    let k1 = List.isEmpty (1 :: xs) in
    let k2 = List.head (1 :: xs) in
    let k3 = List.tail (1 :: xs) in
    let k4 = Option.isSome (Some 1) in
    let k5 = Option.isNone None in
    let k6 = Result.isOk (Ok 1) in
    let k7 = Result.isError (Error "e") in
    let k8 = List.isEmpty [1; 2] in
    let k9 = List.length [1; 2; 3] in
    let k10 = Array.length [|1; 2|] in
    let k11 = List.head [10; 20] in
    let k12 = List.tail [10; 20] in
    let k13 = List.length (List.rev xs) in
    let k14 = List.isEmpty (List.map (fn x -> x + 1) xs) in
    let k15 = Array.length (Array.rev arr) in
    let k16 = Array.length (Array.map (fn x -> x + 1) arr) in
    let k17 = List.rev (List.rev xs) in
    let k18 = List.map (fn x -> x * 2) (List.map (fn x -> x + 1) xs) in
    let k19 = Array.map (fn x -> x * 2) (Array.map (fn x -> x + 1) arr) in
    let k20 = Option.map (fn x -> x * 2) (Option.map (fn x -> x + 1) o) in
    let k21 = Result.map (fn x -> x * 2) (Result.map (fn x -> x + 1) r) in
    let k22 = List.filter (fn x -> x > 2) (List.filter (fn x -> x > 0) xs) in
    let k23 = Array.filter (fn x -> x > 2) (Array.filter (fn x -> x > 0) arr) in
    let k24 = List.exists (fn x -> x > 5) (List.map (fn x -> x + 1) xs) in
    let k25 = List.forall (fn x -> x > 0) (List.map (fn x -> x + 1) xs) in
    let k26 = Array.exists (fn x -> x > 5) (Array.map (fn x -> x + 1) arr) in
    let k27 = Array.forall (fn x -> x > 0) (Array.map (fn x -> x + 1) arr) in
    let k28 = List.map (fn x -> x + 1) [] in
    let k29 = Option.defaultValue 0 (Some 42) in
    let k30 = Option.defaultValue 99 None in
    let k31 = Result.defaultValue 0 (Ok 42) in
    let k32 = Result.defaultValue 99 (Error "bad") in
    let k33 = Option.orElse (Some 0) (Some 42) in
    let k34 = Option.orElse (Some 99) None in
    let k35 = Result.orElse (Ok 0) (Ok 42) in
    let k36 = Result.orElse (Ok 99) (Error "bad") in
    let k37 = Option.bind (fn x -> Some (x + 1)) (Some 41) in
    let k38 = Option.bind (fn x -> Some (x + 1)) None in
    let k39 = Result.bind (fn x -> Ok (x + 1)) (Ok 41) in
    let k40 = Result.bind (fn x -> Ok (x + 1)) (Error "bad") in
    let k41 = Option.map (fn x -> x + 1) (Some 41) in
    let k42 = Option.map (fn x -> x + 1) None in
    let k43 = Result.map (fn x -> x + 1) (Ok 41) in
    let k44 = Result.map (fn x -> x + 1) (Error "bad") in
    let k45 = List.fold (fn a x -> a + x) 0 (List.map (fn x -> x + 1) xs) in
    let k46 = List.fold (fn a x -> a + x) 0 (List.filter (fn x -> x > 0) xs) in
    let k47 = Array.fold (fn a x -> a + x) 0 (Array.map (fn x -> x + 1) arr) in
    let k48 = Array.fold (fn a x -> a + x) 0 (Array.filter (fn x -> x > 0) arr) in
    (k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16,
     k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30,
     k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44,
     k45, k46, k47, k48)
f1
`
	wp12LowerAndOpt(t, src, true)
}

func TestWP12OptimizeAlphaRenameAndCloneSubstitute(t *testing.T) {
	t.Parallel()
	// Exercise alpha-renaming with shadowed locals, loops, try-with, sprintf, record update,
	// ADT, tuples/lists/arrays, mutables, and inlining functions whose bodies contain those IR forms.
	src := `
type Rec = { mutable x: int; y: int }
let helper r n =
    let s = $"v={n}" in
    let r2 = { r with y = n } in
    let tup = (n, s, Some n, [n], [|n|]) in
    (r2.y, tup)

let outer x =
    let x = x + 1 in
    let res1 = helper { x = 1; y = 2 } x in
    let rec loop n =
        if n <= 0 then 0 else loop (n - 1)
    let mutable acc = 0
    for i = 0 to 2 do
        acc <- acc + i
    for i in [1; 2] do
        acc <- acc + i
    let arr = [|1; 2|]
    Array.set arr 0 9
    let recObj = { x = 1; y = 2 }
    recObj.x <- 5
    let t =
        try
            acc + loop 1
        with
        | e -> 0
    (res1, t, Array.get arr 0, recObj.x)

let x = 10
let x = x + 1
outer x
`
	prog := wp12LowerAndOpt(t, src, true)
	if prog.Root == NoInstr {
		t.Fatalf("expected non-empty root")
	}

	// Test direct pushIdentity/alphaRename shadowing a previously renamed symbol at top level
	st := token.NewStringTable(256, 32)
	xSym := st.InternString("x")
	p := &Program{Strings: st}
	c1 := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
	vX := p.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
	innerLet := p.Emit(IRInstr{Kind: IRLet, Arg0: uint32(c1), Arg1: uint32(vX), Data: uint64(xSym)})
	topLet := p.Emit(IRInstr{Kind: IRLet, Arg0: uint32(c1), Arg1: uint32(NoInstr), Data: uint64(xSym)})
	vX2 := p.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
	start, count := p.AddExtra([]InstrID{innerLet, topLet, vX2})
	p.Root = p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: start, Arg1: count})
	Optimize(p)
	if err := Verify(p); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	_ = strings.Contains("ok", "ok")
}

func TestWP12OptimizeDirectAlgebraicAndLoadFold(t *testing.T) {
	t.Parallel()

	// Exercise tryAlgebraicSimplify for PrimAnd, PrimOr, PrimAdd/Sub/Mul/Div/Eq/Neq/Lt/Gt/Le/Ge directly.
	st := token.NewStringTable(256, 32)
	bSym := st.InternString("b")
	xSym := st.InternString("x")
	ySym := st.InternString("y")
	p := &Program{Strings: st}

	vB := p.Emit(IRInstr{Kind: IRVar, Data: uint64(bSym)})
	vX := p.Emit(IRInstr{Kind: IRVar, Data: uint64(xSym)})
	vY := p.Emit(IRInstr{Kind: IRVar, Data: uint64(ySym)})
	cTrue := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: 1})
	cFalse := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: 0})
	c0 := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
	c1 := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
	c2 := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 2})
	c3 := p.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 3})
	notB := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimNot, Arg0: uint32(vB), Arg1: uint32(NoInstr)})
	cmpXY := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimLt, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vY)})

	// Various algebraic expressions collected in a tuple inside fn b -> fn x -> fn y -> (...)
	exprs := []InstrID{
		// PrimAnd
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAnd, Arg0: uint32(vB), Arg1: uint32(cTrue)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAnd, Arg0: uint32(cTrue), Arg1: uint32(vB)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAnd, Arg0: uint32(cFalse), Arg1: uint32(vB)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAnd, Arg0: uint32(vB), Arg1: uint32(cFalse)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAnd, Arg0: uint32(vB), Arg1: uint32(vB)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAnd, Arg0: uint32(vB), Arg1: uint32(notB)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAnd, Arg0: uint32(notB), Arg1: uint32(vB)}),
		// PrimOr
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimOr, Arg0: uint32(vB), Arg1: uint32(cFalse)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimOr, Arg0: uint32(cFalse), Arg1: uint32(vB)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimOr, Arg0: uint32(cTrue), Arg1: uint32(vB)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimOr, Arg0: uint32(vB), Arg1: uint32(cTrue)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimOr, Arg0: uint32(vB), Arg1: uint32(vB)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimOr, Arg0: uint32(vB), Arg1: uint32(notB)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimOr, Arg0: uint32(notB), Arg1: uint32(vB)}),
		// PrimEq / PrimNeq with known bools and same operands
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(cmpXY), Arg1: uint32(cTrue)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(cmpXY), Arg1: uint32(cFalse)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(cTrue), Arg1: uint32(cmpXY)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(cFalse), Arg1: uint32(cmpXY)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimNeq, Arg0: uint32(cmpXY), Arg1: uint32(cFalse)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimNeq, Arg0: uint32(cmpXY), Arg1: uint32(cTrue)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimNeq, Arg0: uint32(cFalse), Arg1: uint32(cmpXY)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimNeq, Arg0: uint32(cTrue), Arg1: uint32(cmpXY)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimNeq, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimLe, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimGe, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimLt, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimGt, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vX)}),
		// Int arithmetic identities
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: uint32(c0), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(c0)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(c0)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimMul, Flags: IRFlagIntOp, Arg0: uint32(c1), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimMul, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(c1)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimMul, Flags: IRFlagIntOp, Arg0: uint32(c0), Arg1: uint32(vX)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimMul, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(c0)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimDiv, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(c1)}),
	}

	// (x - y) + y, (x + y) - y, (y + x) - y, (x + 2) + 3, (x - 2) + 2, (x + 3) - 2, (x + 2) - 2
	xMinusY := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vY)})
	xPlusY := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(vY)})
	yPlusX := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: uint32(vY), Arg1: uint32(vX)})
	xPlus2 := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(c2)})
	xMinus2 := p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(vX), Arg1: uint32(c2)})
	exprs = append(exprs,
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: uint32(xMinusY), Arg1: uint32(vY)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(xPlusY), Arg1: uint32(vY)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(yPlusX), Arg1: uint32(vY)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: uint32(xPlus2), Arg1: uint32(c3)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: uint32(xMinus2), Arg1: uint32(c2)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(xPlus2), Arg1: uint32(c3)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(xPlus2), Arg1: uint32(c2)}),
		p.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSub, Flags: IRFlagIntOp, Arg0: uint32(xMinus2), Arg1: uint32(c3)}),
	)

	start, count := p.AddExtra(exprs)
	tup := p.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: start, Arg1: count})
	fnY := p.Emit(IRInstr{Kind: IRFn, Arg0: uint32(tup), Arg1: uint32(NoInstr), Data: uint64(ySym)})
	fnX := p.Emit(IRInstr{Kind: IRFn, Arg0: uint32(fnY), Arg1: uint32(NoInstr), Data: uint64(xSym)})
	p.Root = p.Emit(IRInstr{Kind: IRFn, Arg0: uint32(fnX), Arg1: uint32(NoInstr), Data: uint64(bSym)})

	if err := Verify(p); err != nil {
		t.Fatalf("Verify before Optimize: %v", err)
	}
	Optimize(p)
	if err := Verify(p); err != nil {
		t.Fatalf("Verify after Optimize: %v", err)
	}

	// Also exercise tryFoldLoad on tuple, record, ADT, list, and cons, plus comp-branch multi-stmt blocks.
	src := `
let f (x: int) =
    let t = (x, x + 1) in
    let (a, b) = t in
    let l = [1; 2; 3] in
    let h = match l with | hd :: _ -> hd | [] -> 0 in
    let tl = match l with | _ :: rest -> rest | [] -> [] in
    let o = Some x in
    let v = match o with | Some n -> n | None -> 0 in
    let r = { f1 = x; f2 = 2 } in
    let r2 = { r with f2 = 3 } in
    (a, b, h, tl, v, r2.f1, r2.f2)

let ceBlock x = async {
    if x > 0 then
        let a = 1
        return a + x
    else
        let b = 2
        return b + x
}

let refutableLets (xs: int list) (o: int option) =
    let [a; b] = xs in
    let Some v = o in
    a + b + v

(f, ceBlock, refutableLets)
`
	wp12LowerAndOpt(t, src, true)
}
