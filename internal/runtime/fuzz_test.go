package runtime

import (
	"bytes"
	"math"
	"os"
	"reflect"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/types"
)

func valuesMatchParity(a, b Value) bool {
	a = Deref(a)
	b = Deref(b)
	if ValuesEqual(a, b) {
		return true
	}
	if reflect.TypeOf(a) != reflect.TypeOf(b) {
		return false
	}
	switch va := a.(type) {
	case FloatVal:
		vb := b.(FloatVal)
		return va.V == vb.V || (math.IsNaN(va.V) && math.IsNaN(vb.V))
	case *ClosureVal, *BuiltinVal:
		return true
	case TupleVal:
		vb := b.(TupleVal)
		if len(va.Elems) != len(vb.Elems) {
			return false
		}
		for i := range va.Elems {
			if !valuesMatchParity(va.Elems[i], vb.Elems[i]) {
				return false
			}
		}
		return true
	case *ListVal:
		vb := b.(*ListVal)
		ca, cb := va, vb
		for ca != nil && !ca.Empty && cb != nil && !cb.Empty {
			if !valuesMatchParity(ca.Head, cb.Head) {
				return false
			}
			ca = ca.Tail
			cb = cb.Tail
		}
		return (ca == nil || ca.Empty) && (cb == nil || cb.Empty)
	case *ArrayVal:
		vb := b.(*ArrayVal)
		sa, sb := va.Snapshot(), vb.Snapshot()
		if len(sa) != len(sb) {
			return false
		}
		for i := range sa {
			if !valuesMatchParity(sa[i], sb[i]) {
				return false
			}
		}
		return true
	case ADTVal:
		vb := b.(ADTVal)
		if va.Tag != vb.Tag {
			return false
		}
		if va.Payload == nil && vb.Payload == nil {
			return true
		}
		if va.Payload == nil || vb.Payload == nil {
			return false
		}
		return valuesMatchParity(va.Payload, vb.Payload)
	case *RecordVal:
		vb := b.(*RecordVal)
		ma, mb := va.SnapshotByName(), vb.SnapshotByName()
		if len(ma) != len(mb) {
			return false
		}
		for k, fvA := range ma {
			fvB, ok := mb[k]
			if !ok || !valuesMatchParity(fvA, fvB) {
				return false
			}
		}
		return true
	default:
		return a.String() == b.String()
	}
}

func FuzzBytecodeVsTreeParity(f *testing.F) {
	seeds := []string{
		`1 + 2 * 3 - 4 / 2`,
		`let x = 10 in let y = 20 in x * y + 5`,
		`let add a b = a + b in add 17 25`,
		`let rec sum n acc = if n <= 0 then acc else sum (n - 1) (acc + n)
sum 25 0`,
		`let rec even n = if n == 0 then true else odd (n - 1)
and odd n = if n == 0 then false else even (n - 1)
(even 10, odd 11)`,
		`let makeCounter init =
    let mutable n = init
    fn d ->
        n <- n + d
        n
let c = makeCounter 5
(c 3, c 4)`,
		`let mutable acc = 0
for i = 1 to 10 do
    acc <- acc + i
for j = 5 downto 1 do
    acc <- acc - j
acc`,
		`let mutable s = 0
for x in [2; 4; 6; 8] do
    s <- s + x
let mutable w = 0
while w < 5 do
    w <- w + 1
(s, w)`,
		`type Counter = { Name: string; mutable Val: int }
let c = { Name = "ok"; Val = 1 }
c.Val <- c.Val + 41
let r = { c with Name = "done" }
(r.Name, r.Val)`,
		`type Shape = Circle of int | Rect of int * int | Point
let area s =
    match s with
    | Circle r -> r * r * 3
    | Rect (w, h) -> w * h
    | Point -> 0
area (Circle 4) + area (Rect (3, 5)) + area Point`,
		`exception Boom of int
try
    raise (Boom 99)
with
| Boom n -> n + 1
| _ -> 0`,
		`let arr = [| 10; 20; 30 |]
arr.[1] <- 99
(arr.[0], arr.[1], arr.[2])`,
		`let (a, b) = (7, 8)
let h :: t = [1; 2; 3]
print $"a={a},h={h}"
(a + b, t)`,
		`10 / 0`,
		`let xs = [1; 2; 3]
match xs with
| [a; b] -> a + b
| a :: b :: c -> a + b
| [] -> 0`,
		`let f x = (x > 0) && (x < 10) || (x == 42)
(f 5, f 42, f (-1), not (f 0))`,
		`let a = 0.0 / 0.0
let b = 1.5 + 2.5 * 3.0
(a, b)`,
	}

	for _, s := range seeds {
		f.Add([]byte(s))
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 2048 {
			data = data[:2048]
		}
		p, root, err := parser.ParseSource(data, nil)
		if err != nil {
			return
		}
		chk := types.NewChecker(p.Arena, nil)
		chk.ReadFile = func(string) ([]byte, error) {
			return nil, os.ErrNotExist
		}
		if _, err := chk.Infer(root); err != nil {
			return
		}

		prog := ir.Lower(p.Arena, chk.Types, root)

		var outBC, outTW bytes.Buffer

		vmBC := NewVM(prog)
		vmBC.Stdout = &outBC
		vmBC.SetStepLimit(5000)
		vmBC.SetCallDepthLimit(128)
		cancelBC := vmBC.SetTimeout(200 * time.Millisecond)
		valBC, errBC := vmBC.Run()
		cancelBC()

		vmTW := NewVM(prog)
		vmTW.Stdout = &outTW
		vmTW.SetStepLimit(5000)
		vmTW.SetCallDepthLimit(128)
		cancelTW := vmTW.SetTimeout(200 * time.Millisecond)
		valTW, errTW := vmTW.RunTreeWalk()
		cancelTW()

		// Step/depth/timeout guard cutoffs naturally differ in granularity between
		// the flat bytecode loop and the recursive tree-walking evaluator.
		if IsFatalRuntimeError(errBC) || IsFatalRuntimeError(errTW) {
			return
		}

		if (errBC != nil) != (errTW != nil) {
			t.Fatalf("VM error presence mismatch:\nsrc:\n%s\nbytecode err: %v (val=%v)\ntreewalk err: %v (val=%v)",
				string(data), errBC, valBC, errTW, valTW)
		}
		if outBC.String() != outTW.String() {
			t.Fatalf("VM stdout mismatch:\nsrc:\n%s\nbytecode stdout: %q\ntreewalk stdout: %q",
				string(data), outBC.String(), outTW.String())
		}
		if errBC == nil && !valuesMatchParity(valBC, valTW) {
			t.Fatalf("VM value mismatch:\nsrc:\n%s\nbytecode val: %T (%v)\ntreewalk val: %T (%v)",
				string(data), valBC, valBC, valTW, valTW)
		}
	})
}
