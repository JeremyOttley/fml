package runtime

import (
	"errors"
	"math"
	"strings"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func evalBothBackendsWP09(t *testing.T, src string, opt bool, setup func(*VM)) (Value, Value, error, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	if opt {
		ir.Optimize(prog)
	}

	vmTW := NewVM(prog)
	if setup != nil {
		setup(vmTW)
	}
	vTW, errTW := vmTW.RunTreeWalk()

	vmBC := NewVM(prog)
	if setup != nil {
		setup(vmBC)
	}
	vBC, errBC := vmBC.Run()
	return vTW, vBC, errTW, errBC
}

func TestWP09_BE08_LetRHSScopeAndDestructuringUse(t *testing.T) {
	t.Parallel()

	// 1. Nested let on RHS must NOT clobber outer binding `a`
	srcScope := `
let a = 100
let x = (let a = 1 in a + 1)
(a, x)
`
	for _, opt := range []bool{false, true} {
		vTW, vBC, errTW, errBC := evalBothBackendsWP09(t, srcScope, opt, nil)
		if errTW != nil || errBC != nil {
			t.Fatalf("opt=%v: unexpected err TW=%v BC=%v", opt, errTW, errBC)
		}
		want := TupleVal{Elems: []Value{IntVal{V: 100}, IntVal{V: 2}}}
		if !ValuesEqual(vTW, want) {
			t.Fatalf("BE-08 tree(opt=%v): got %v, want %v", opt, vTW, want)
		}
		if !ValuesEqual(vBC, want) {
			t.Fatalf("BE-08 bc(opt=%v): got %v, want %v", opt, vBC, want)
		}
	}

	// 2. Destructuring `use (a, b) = (mkRes "a", mkRes "b")` must dispose BOTH resources
	srcUse := `
let run () =
    use (a, b) = (mkRes "a", mkRes "b")
    a + ":" + b
run ()
`
	for _, opt := range []bool{false, true} {
		var orderTW, orderBC []string
		mkSetup := func(log *[]string) func(*VM) {
			return func(vm *VM) {
				vm.DefineBuiltin("mkRes", 1, func(_ *VM, args []Value) (Value, error) {
					name := Deref(args[0]).String()
					return &DisposableVal{
						Inner: StringVal{V: name},
						OnDispose: func() {
							*log = append(*log, name)
						},
					}, nil
				})
			}
		}

		p, root, err := parser.ParseSource([]byte(srcUse), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		prog := ir.Lower(p.Arena, nil, root)
		if opt {
			ir.Optimize(prog)
		}

		vmTW := NewVM(prog)
		mkSetup(&orderTW)(vmTW)
		vTW, errTW := vmTW.RunTreeWalk()
		if errTW != nil || vTW.String() != "a:b" {
			t.Fatalf("BE-08 use tree(opt=%v): val=%v err=%v", opt, vTW, errTW)
		}
		if strings.Join(orderTW, ",") != "b,a" {
			t.Fatalf("BE-08 use tree(opt=%v): expected LIFO disposal [b,a], got %v", opt, orderTW)
		}

		vmBC := NewVM(prog)
		mkSetup(&orderBC)(vmBC)
		vBC, errBC := vmBC.Run()
		if errBC != nil || vBC.String() != "a:b" {
			t.Fatalf("BE-08 use bc(opt=%v): val=%v err=%v", opt, vBC, errBC)
		}
		if strings.Join(orderBC, ",") != "b,a" {
			t.Fatalf("BE-08 use bc(opt=%v): expected LIFO disposal [b,a], got %v", opt, orderBC)
		}
	}
}

func TestWP09_BE09_StructuralEqualityOrderingNaNAndDict(t *testing.T) {
	t.Parallel()

	// 1. ArrayVal structural equality
	a1 := &ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}}}
	a2 := &ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}}}
	a3 := &ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 3}}}
	if !ValuesEqual(a1, a2) {
		t.Fatalf("BE-09: expected [|1;2|] = [|1;2|] to be true")
	}
	if ValuesEqual(a1, a3) {
		t.Fatalf("BE-09: expected [|1;2|] = [|1;3|] to be false")
	}
	if hashValue(a1) != hashValue(a2) {
		t.Fatalf("BE-09: expected equal ArrayVals to have equal hashes")
	}

	// 2. Structural tuple/list/array ordering (NOT stringified!)
	t10 := TupleVal{Elems: []Value{IntVal{V: 10}, IntVal{V: 0}}}
	t2 := TupleVal{Elems: []Value{IntVal{V: 2}, IntVal{V: 0}}}
	if CompareValues(t10, t2) <= 0 {
		t.Fatalf("BE-09: expected (10, 0) > (2, 0), got CompareValues=%d", CompareValues(t10, t2))
	}

	// 3. IEEE-754 NaN comparisons via runtime execution (Tree VM + Bytecode VM)
	srcCmp := `
let nan = 0.0 / 0.0
(
    [|1; 2|] = [|1; 2|],
    [|1; 2|] = [|1; 3|],
    (10, 0) < (2, 0),
    (2, 0) < (10, 0),
    nan < 1.0,
    nan <= 1.0,
    nan > 1.0,
    nan >= 1.0,
    nan <= nan,
    (nan, 0) <= (1.0, 0)
)
`
	want := TupleVal{Elems: []Value{
		BoolVal{V: true},
		BoolVal{V: false},
		BoolVal{V: false},
		BoolVal{V: true},
		BoolVal{V: false},
		BoolVal{V: false},
		BoolVal{V: false},
		BoolVal{V: false},
		BoolVal{V: false},
		BoolVal{V: false},
	}}
	for _, opt := range []bool{false, true} {
		vTW, vBC, errTW, errBC := evalBothBackendsWP09(t, srcCmp, opt, nil)
		if errTW != nil || errBC != nil {
			t.Fatalf("BE-09 cmp(opt=%v): err TW=%v BC=%v", opt, errTW, errBC)
		}
		if !ValuesEqual(vTW, want) {
			t.Fatalf("BE-09 tree(opt=%v): got %v, want %v", opt, vTW, want)
		}
		if !ValuesEqual(vBC, want) {
			t.Fatalf("BE-09 bc(opt=%v): got %v, want %v", opt, vBC, want)
		}
	}

	// 4. Dict NaN keys (scalar and compound) must not leak duplicate un-deletable entries
	d := NewDictVal(4)
	nanV := FloatVal{V: math.NaN()}
	d.Set(nanV, IntVal{V: 1})
	d.Set(nanV, IntVal{V: 2})
	if d.Count() != 1 {
		t.Fatalf("BE-09: expected Dict count=1 after 2 NaN sets, got %d", d.Count())
	}
	if got, ok := d.Get(nanV); !ok || !ValuesEqual(got, IntVal{V: 2}) {
		t.Fatalf("BE-09: expected Dict.Get(NaN) == (2, true), got (%v, %v)", got, ok)
	}
	if !d.Remove(nanV) || d.Count() != 0 {
		t.Fatalf("BE-09: expected Dict.Remove(NaN) to remove entry, count=%d", d.Count())
	}
	nanTup := TupleVal{Elems: []Value{nanV, IntVal{V: 7}}}
	d.Set(nanTup, IntVal{V: 10})
	d.Set(nanTup, IntVal{V: 20})
	if d.Count() != 1 {
		t.Fatalf("BE-09: expected Dict count=1 for compound NaN tuple key, got %d", d.Count())
	}
}

func TestWP09_BE11_ShadowingStdlibRecord(t *testing.T) {
	t.Parallel()

	src := `
let List = { length = 42 }
let direct = List.length
let captured = (fn () -> List.length) ()
(direct, captured)
`
	setup := func(vm *VM) {
		vm.DefineBuiltin("List.length", 1, func(_ *VM, _ []Value) (Value, error) {
			return IntVal{V: -1}, nil
		})
	}
	want := TupleVal{Elems: []Value{IntVal{V: 42}, IntVal{V: 42}}}
	for _, opt := range []bool{false, true} {
		vTW, vBC, errTW, errBC := evalBothBackendsWP09(t, src, opt, setup)
		if errTW != nil || errBC != nil {
			t.Fatalf("BE-11(opt=%v): err TW=%v BC=%v", opt, errTW, errBC)
		}
		if !ValuesEqual(vTW, want) {
			t.Fatalf("BE-11 tree(opt=%v): got %v, want %v", opt, vTW, want)
		}
		if !ValuesEqual(vBC, want) {
			t.Fatalf("BE-11 bc(opt=%v): got %v, want %v", opt, vBC, want)
		}
	}
}

func TestWP09_BE13_CloneAndSubstituteSwitchBranchLeak(t *testing.T) {
	t.Parallel()

	src := `
let pick (opt: Option<int>) =
    match opt with
    | Some x -> x + 1
    | None ->
        let x = 100
        x + 2
let a = pick (Some 5)
let b = pick None
(a, b)
`
	want := TupleVal{Elems: []Value{IntVal{V: 6}, IntVal{V: 102}}}
	for _, opt := range []bool{false, true} {
		vTW, vBC, errTW, errBC := evalBothBackendsWP09(t, src, opt, nil)
		if errTW != nil || errBC != nil {
			t.Fatalf("BE-13(opt=%v): err TW=%v BC=%v", opt, errTW, errBC)
		}
		if !ValuesEqual(vTW, want) || !ValuesEqual(vBC, want) {
			t.Fatalf("BE-13(opt=%v): got TW=%v BC=%v want=%v", opt, vTW, vBC, want)
		}
	}
}

func TestWP09_BE15_ComposeSingleEvalMatchFailureAndNestedModule(t *testing.T) {
	t.Parallel()

	// 1. Compose `>>` evaluates f and g only once
	srcComp := `
let mutable calls = 0
let mkInc () =
    calls <- calls + 1
    fn x -> x + 1
let mkDbl () =
    calls <- calls + 10
    fn x -> x * 2
let h = (mkInc ()) >> (mkDbl ())
let r1 = h 1
let r2 = h 2
let r3 = h 3
(calls, r1, r2, r3)
`
	wantComp := TupleVal{Elems: []Value{IntVal{V: 11}, IntVal{V: 4}, IntVal{V: 6}, IntVal{V: 8}}}
	for _, opt := range []bool{false, true} {
		vTW, vBC, errTW, errBC := evalBothBackendsWP09(t, srcComp, opt, nil)
		if errTW != nil || errBC != nil {
			t.Fatalf("BE-15 compose(opt=%v): err TW=%v BC=%v", opt, errTW, errBC)
		}
		if !ValuesEqual(vTW, wantComp) || !ValuesEqual(vBC, wantComp) {
			t.Fatalf("BE-15 compose(opt=%v): got TW=%v BC=%v want=%v", opt, vTW, vBC, wantComp)
		}
	}

	// 2. Non-exhaustive match raises MatchFailureException
	srcMatchFail := `
try
    match 3 with
    | 1 -> "one"
    | 2 -> "two"
with
| MatchFailureException _ -> "caught"
`
	for _, opt := range []bool{false, true} {
		p, root, err := parser.ParseSource([]byte(srcMatchFail), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		prog := ir.Lower(p.Arena, nil, root)
		if opt {
			ir.Optimize(prog)
		}
		vmTW := NewVM(prog)
		vTW, errTW := vmTW.RunTreeWalk()
		vmBC := NewVM(prog)
		vBC, errBC := vmBC.Run()
		if errTW != nil || errBC != nil {
			t.Fatalf("BE-15 match fail(opt=%v): err TW=%v BC=%v", opt, errTW, errBC)
		}
		if vTW.String() != "caught" || vBC.String() != "caught" {
			t.Fatalf("BE-15 match fail(opt=%v): got TW=%v BC=%v want=caught", opt, vTW, vBC)
		}
	}

	// 3. Nested module exports
	srcMod := `
module Outer = struct
    module Inner = struct
        let v = 42
    end
end
Outer.Inner.v
`
	pM, rootM, err := parser.ParseSource([]byte(srcMod), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	progM := ir.Lower(pM.Arena, nil, rootM)
	vTW, errTW := NewVM(progM).RunTreeWalk()
	vBC, errBC := NewVM(progM).Run()
	if errTW != nil || errBC != nil {
		t.Fatalf("BE-15 nested module: err TW=%v BC=%v", errTW, errBC)
	}
	if !ValuesEqual(vTW, IntVal{V: 42}) || !ValuesEqual(vBC, IntVal{V: 42}) {
		t.Fatalf("BE-15 nested module: got TW=%v BC=%v want 42", vTW, vBC)
	}

	// 4. Custom CE with `if` and `match` inside builder
	srcCE := `
let box = {
    Bind = fn m -> fn k ->
        match m with
        | Some v -> k v
        | None -> None
    Return = fn x -> Some x
    ReturnFrom = fn m -> m
    Zero = fn () -> Some ()
}
let res = box {
    let! x = Some 10
    if x > 5 then
        return x * 2
    else
        return 0
}
res
`
	for _, opt := range []bool{false, true} {
		vTW, vBC, errTW, errBC := evalBothBackendsWP09(t, srcCE, opt, nil)
		if errTW != nil || errBC != nil {
			t.Fatalf("BE-15 custom CE(opt=%v): err TW=%v BC=%v", opt, errTW, errBC)
		}
		adtTW, okTW := vTW.(ADTVal)
		adtBC, okBC := vBC.(ADTVal)
		if !okTW || adtTW.TagName != "Some" || !ValuesEqual(adtTW.Payload, IntVal{V: 20}) {
			t.Fatalf("BE-15 custom CE tree(opt=%v): got %v, want Some 20", opt, vTW)
		}
		if !okBC || adtBC.TagName != "Some" || !ValuesEqual(adtBC.Payload, IntVal{V: 20}) {
			t.Fatalf("BE-15 custom CE bc(opt=%v): got %v, want Some 20", opt, vBC)
		}
	}
}

func TestWP09_BE16_RunTreeWalkRootTCOPreservesGlobals(t *testing.T) {
	t.Parallel()

	src := `
let keep = 777
let f x = x + 1
f keep
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)

	var keepID token.StringID = prog.Strings.InternString("keep")
	var xID token.StringID = prog.Strings.InternString("x")

	vmTW := NewVM(prog)
	valTW, err := vmTW.RunTreeWalk()
	if err != nil {
		t.Fatalf("RunTreeWalk failed: %v", err)
	}
	if !ValuesEqual(valTW, IntVal{V: 778}) {
		t.Fatalf("expected 778, got %v", valTW)
	}
	if gv, ok := vmTW.Globals[keepID]; !ok || !ValuesEqual(gv, IntVal{V: 777}) {
		t.Fatalf("BE-16: RunTreeWalk root TCO wiped top-level global 'keep' (got %v, ok=%v)", gv, ok)
	}
	if _, leaked := vmTW.Globals[xID]; leaked {
		t.Fatalf("BE-16: RunTreeWalk root TCO leaked callee parameter 'x' into Globals")
	}

	vmBC := NewVM(prog)
	valBC, err := vmBC.Run()
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}
	if !ValuesEqual(valBC, IntVal{V: 778}) {
		t.Fatalf("expected 778, got %v", valBC)
	}
	if gv, ok := vmBC.Globals[keepID]; !ok || !ValuesEqual(gv, IntVal{V: 777}) {
		t.Fatalf("BE-16: Bytecode root TCO wiped top-level global 'keep' (got %v, ok=%v)", gv, ok)
	}

	// Explicit root-level IRFlagTailCall in PrimSeqBlock must commit top-level bindings before TCO transfer
	st := token.NewStringTable(64, 16)
	kSym := st.InternString("keep")
	fSym := st.InternString("f")
	pSym := st.InternString("p")
	handProg := ir.NewProgram(16, st)
	c777 := handProg.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 777})
	letK := handProg.Emit(ir.IRInstr{Kind: ir.IRLet, Arg0: uint32(c777), Arg1: uint32(ir.NoInstr), Data: uint64(kSym)})
	vp := handProg.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(pSym)})
	c1 := handProg.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
	add := handProg.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimAdd, Arg0: uint32(vp), Arg1: uint32(c1)})
	fn := handProg.Emit(ir.IRInstr{Kind: ir.IRFn, Arg0: uint32(add), Arg1: uint32(ir.NoInstr), Data: uint64(pSym)})
	letF := handProg.Emit(ir.IRInstr{Kind: ir.IRLet, Arg0: uint32(fn), Arg1: uint32(ir.NoInstr), Data: uint64(fSym)})
	vf := handProg.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(fSym)})
	vk := handProg.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(kSym)})
	tailApp := handProg.Emit(ir.IRInstr{Kind: ir.IRApp, Flags: ir.IRFlagTailCall, Arg0: uint32(vf), Arg1: uint32(vk)})
	sStart, sCnt := handProg.AddExtra([]ir.InstrID{letK, letF, tailApp})
	handProg.Root = handProg.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqBlock, Arg0: sStart, Arg1: sCnt})
	ir.ConvertClosures(handProg)

	vmTW2 := NewVM(handProg)
	resTW2, err := vmTW2.RunTreeWalk()
	if err != nil || !ValuesEqual(resTW2, IntVal{V: 778}) {
		t.Fatalf("BE-16 hand root TCO tree: val=%v err=%v", resTW2, err)
	}
	if gv, ok := vmTW2.Globals[kSym]; !ok || !ValuesEqual(gv, IntVal{V: 777}) {
		t.Fatalf("BE-16 hand root TCO tree wiped keep: got %v ok=%v", gv, ok)
	}
	if _, leaked := vmTW2.Globals[pSym]; leaked {
		t.Fatalf("BE-16 hand root TCO tree leaked callee param p")
	}

	vmBC2 := NewVM(handProg)
	resBC2, err := vmBC2.Run()
	if err != nil || !ValuesEqual(resBC2, IntVal{V: 778}) {
		t.Fatalf("BE-16 hand root TCO bc: val=%v err=%v", resBC2, err)
	}
	if gv, ok := vmBC2.Globals[kSym]; !ok || !ValuesEqual(gv, IntVal{V: 777}) {
		t.Fatalf("BE-16 hand root TCO bc wiped keep: got %v ok=%v", gv, ok)
	}
}

func TestWP09_BE16_CallStackDepthGuard(t *testing.T) {
	t.Parallel()

	// Non-tail recursion exceeds MaxCallDepth cleanly (and is non-catchable by try..with)
	srcNonTail := `
let rec deep n =
    if n <= 0 then 0
    else 1 + deep (n - 1)
try
    deep 200
with
| _ -> -1
`
	p, root, err := parser.ParseSource([]byte(srcNonTail), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)

	vmTW := NewVM(prog)
	vmTW.SetCallDepthLimit(50)
	if _, err := vmTW.RunTreeWalk(); !errors.Is(err, ErrCallDepthExceeded) {
		t.Fatalf("BE-16 tree: expected ErrCallDepthExceeded, got %v", err)
	}

	vmBC := NewVM(prog)
	vmBC.SetCallDepthLimit(50)
	if _, err := vmBC.Run(); !errors.Is(err, ErrCallDepthExceeded) {
		t.Fatalf("BE-16 bc: expected ErrCallDepthExceeded, got %v", err)
	}

	// Tail recursion must NOT hit MaxCallDepth (runs 2000 iterations with limit=50)
	srcTail := `
let rec loop n acc =
    if n <= 0 then acc
    else loop (n - 1) (acc + 1)
loop 2000 0
`
	pT, rootT, err := parser.ParseSource([]byte(srcTail), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chkT := types.NewChecker(pT.Arena, nil)
	if _, err := chkT.Infer(rootT); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	progT := ir.Lower(pT.Arena, chkT.Types, rootT)

	vmTWT := NewVM(progT)
	vmTWT.SetCallDepthLimit(50)
	if v, err := vmTWT.RunTreeWalk(); err != nil || !ValuesEqual(v, IntVal{V: 2000}) {
		t.Fatalf("BE-16 tail tree: got val=%v err=%v", v, err)
	}

	vmBCT := NewVM(progT)
	vmBCT.SetCallDepthLimit(50)
	if v, err := vmBCT.Run(); err != nil || !ValuesEqual(v, IntVal{V: 2000}) {
		t.Fatalf("BE-16 tail bc: got val=%v err=%v", v, err)
	}
}

func TestWP09_BE15_StaticMemberAndCustomCEMatchAndCaret(t *testing.T) {
	t.Parallel()

	src := `
type Widget(name: string) =
    static member Widget.DefaultName () = "widget"
    member _.Name () = name

let box = {
    Bind = fn m -> fn k ->
        match m with
        | Some v -> k v
        | None -> None
    Return = fn x -> Some x
    ReturnFrom = fn m -> m
    Zero = fn () -> Some ()
}
let res = box {
    let! x = Some 7
    match x with
    | 7 -> return (Widget.DefaultName () ^ ":" ^ (Widget "ok").Name ())
    | _ -> return "other"
}
res
`
	for _, opt := range []bool{false, true} {
		vTW, vBC, errTW, errBC := evalBothBackendsWP09(t, src, opt, nil)
		if errTW != nil || errBC != nil {
			t.Fatalf("BE-15 static/CE/caret(opt=%v): err TW=%v BC=%v", opt, errTW, errBC)
		}
		adtTW, okTW := vTW.(ADTVal)
		adtBC, okBC := vBC.(ADTVal)
		if !okTW || adtTW.TagName != "Some" || adtTW.Payload.String() != "widget:ok" {
			t.Fatalf("BE-15 static/CE/caret tree(opt=%v): got %v", opt, vTW)
		}
		if !okBC || adtBC.TagName != "Some" || adtBC.Payload.String() != "widget:ok" {
			t.Fatalf("BE-15 static/CE/caret bc(opt=%v): got %v", opt, vBC)
		}
	}
}
