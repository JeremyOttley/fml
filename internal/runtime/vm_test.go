package runtime

import (
	"context"
	"errors"
	"math"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"unicode/utf8"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func evalSource(t *testing.T, src string) Value {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := NewVM(prog)
	val, err := vm.Run()
	if err != nil {
		t.Fatalf("runtime error: %v", err)
	}
	return val
}

func TestVMEvaluatorAndClosures(t *testing.T) {
	t.Parallel()
	// 1. Recursive factorial, curried closures, pipelines, composition
	src1 := `
let rec fact n = if n <= 1 then 1 else n * fact (n - 1)
let makeAdder k = fn x -> x + k
let add5 = makeAdder 5
let double x = x * 2
let pipelineRes = 5 |> fact |> add5 |> (add5 >> double)
pipelineRes
`
	v1 := evalSource(t, src1)
	// fact 5 = 120; add5 120 = 125; (add5 >> double) 125 = (125 + 5) * 2 = 260
	if iv, ok := v1.(IntVal); !ok || iv.V != 260 {
		t.Fatalf("expected 260, got %v", v1)
	}

	// 2. Mutable variables and while/for loops
	src2 := `
let mutable sum = 0
for i = 1 to 5 do sum <- sum + i
let mutable count = 3
while count > 0 do
    sum <- sum + 10
    count <- count - 1
sum
`
	v2 := evalSource(t, src2)
	// 1+2+3+4+5 = 15; + 30 = 45
	if iv, ok := v2.(IntVal); !ok || iv.V != 45 {
		t.Fatalf("expected 45, got %v", v2)
	}

	// 3. ADT, Tuple, Record, Option, Active Patterns, and Pattern Guards
	src3 := `
type Shape = Circle of int | Rect of int * int
let (|Big|Small|) n = if n >= 50 then Big else Small
let evalShape s =
    match s with
    | Circle r when r > 10 -> r * 10
    | Circle r -> r * 2
    | Rect (w, h) -> w * h
let r1 = evalShape (Circle 4)
let r2 = evalShape (Rect (6, 9))
let classify n =
    match n with
    | Big -> 100
    | Small -> 1
r1 + classify r2
`
	v3 := evalSource(t, src3)
	// r1 = 8; r2 = 54 (Big -> 100); r1 + 100 = 108
	if iv, ok := v3.(IntVal); !ok || iv.V != 108 {
		t.Fatalf("expected 108, got %v", v3)
	}
}

func TestVMModulesFunctorsClassesAndNestedPatterns(t *testing.T) {
	t.Parallel()
	src := `
type Shape = Circle of int | Rect of int * int

let evalNested s =
    match s with
    | Circle 0 -> 999
    | Circle r -> r * 2
    | Rect (0, h) -> h
    | Rect (w, h) -> w * h

let n1 = evalNested (Circle 0)
let n2 = evalNested (Circle 7)
let n3 = evalNested (Rect (0, 15))
let n4 = evalNested (Rect (3, 4))

module type COMPARABLE = sig
    val eq : int -> int -> int
end

module IntOrd =
    let eq a b = if a == b then 10 else 0

module MakeChecker (Ord: COMPARABLE) =
    let check x y = Ord.eq x y

module IntChecker = MakeChecker(IntOrd)
let fRes = IntChecker.check 5 5

type Counter(init: int) =
    member _.Get = init + 1

type IPrintable =
    abstract member Val : int

let c = Counter 41
let obj = { new IPrintable with member _.Val = 8 }

n1 + n2 + n3 + n4 + fRes + c.Get + obj.Val
`
	v := evalSource(t, src)
	// n1 (999) + n2 (14) + n3 (15) + n4 (12) + fRes (10) + c.Get (42) + obj.Val (8) = 1100
	if iv, ok := v.(IntVal); !ok || iv.V != 1100 {
		t.Fatalf("expected 1100, got %v", v)
	}
}

func TestVMPhaseIFeaturesAndRefutableMatchFailure(t *testing.T) {
	t.Parallel()
	// 1. Generalized destructuring (records, lists, options, active patterns), type aliases, and lambda shorthands
	src := `
type Score = int
type Predicate<'a> = 'a -> bool

let (|Even|Odd|) n = if n % 2 == 0 then Even (n / 2) else Odd n
let Even half = 100
let { Name = name; Address = { Zip = zip } } = { Name = "Alice"; Address = { Zip = 10001 } }
let getDistSq { X = x1; Y = y1 } { X = x2; Y = y2 } : Score =
    (x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1)

let head :: tail = [10; 20; 30]
let [first; second; third] = [1; 2; 3]
let Some bonus = Some 7

half + zip + getDistSq { X = 1; Y = 2 } { X = 4; Y = 6 } + head + first + second + third + bonus
`
	v := evalSource(t, src)
	// 50 + 10001 + 25 + 10 + 1 + 2 + 3 + 7 = 10099
	if iv, ok := v.(IntVal); !ok || iv.V != 10099 {
		t.Fatalf("expected 10099, got %v", v)
	}

	// 2. Refutable let binding failure at runtime (let Some x = None) must return error
	failSrc := `
let Some x = None
x
`
	p, root, err := parser.ParseSource([]byte(failSrc), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := NewVM(prog)
	if _, err := vm.Run(); err == nil {
		t.Fatalf("expected runtime match failure error for `let Some x = None`")
	}
}

func TestVMTypedExceptionsAndTryWithMatching(t *testing.T) {
	t.Parallel()
	src := `
exception EmptyStack
exception NotFound of string
exception HttpError of int * string
exception ValidationFailed of string list

let dispatch code =
    if code == 0 then raise EmptyStack
    elif code == 1 then raise (NotFound "missing-user")
    elif code == 2 then raise (HttpError (404, "not found"))
    elif code == 3 then raise (HttpError (503, "down"))
    elif code == 4 then raise (ValidationFailed ["bad"; "input"])
    else "ok"

let handle code =
    try
        dispatch code
    with
    | EmptyStack -> "empty"
    | NotFound msg -> "nf:" ^ msg
    | HttpError (status, body) when status == 404 -> "404:" ^ body
    | HttpError (_, body) -> "http:" ^ body
    | ValidationFailed (first :: _) -> "val:" ^ first
    | _ -> "other"

// Nested try...with where inner re-raises unhandled HttpError to outer handler
let nested =
    try
        try
            raise (HttpError (500, "boom"))
        with
        | NotFound _ -> "wrong"
    with
    | HttpError (500, msg) -> "outer:" ^ msg
    | _ -> "fallback"

// Legacy string raise caught by Failure
let legacy =
    try
        raise "legacy-err"
    with
    | Failure msg -> "fail:" ^ msg
    | _ -> "other"

handle 0 ^ "|" ^ handle 1 ^ "|" ^ handle 2 ^ "|" ^ handle 3 ^ "|" ^ handle 4 ^ "|" ^ handle 9 ^ "|" ^ nested ^ "|" ^ legacy
`
	v := evalSource(t, src)
	want := "empty|nf:missing-user|404:not found|http:down|val:bad|ok|outer:boom|fail:legacy-err"
	if sv, ok := v.(StringVal); !ok || sv.V != want {
		t.Fatalf("expected %q, got %v", want, v)
	}

	// Unhandled exception must propagate as error
	unhandledSrc := `
exception CustomErr of int
try
    raise (CustomErr 42)
with
| Failure _ -> 0
`
	p, root, err := parser.ParseSource([]byte(unhandledSrc), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := NewVM(prog)
	if _, err := vm.Run(); err == nil {
		t.Fatalf("expected unhandled CustomErr exception to propagate")
	}
}

func TestVMStringInterpolationAndFormatSpecifiers(t *testing.T) {
	t.Parallel()
	src := `
type Order = { Id: int; Customer: string; Total: float; Paid: bool }
let order = { Id = 42; Customer = "Alice"; Total = 19.5; Paid = true }

let summary = $"Order #{order.Id} for {order.Customer}: ${order.Total:0.00} ({if order.Paid then "PAID" else "PENDING"})"
let jsonSnippet = $"{{\"status\": 200, \"user\": \"{order.Customer}\"}}"
let padded = $"ID={order.Id:0000} HEX={255:X} PCT={0.755:P1} 100%"
let nested = $"outer[{$"inner({order.Id + 8})"}]"
let noHoles = $"plain {{braces}} text"

summary ^ " || " ^ jsonSnippet ^ " || " ^ padded ^ " || " ^ nested ^ " || " ^ noHoles
`
	v := evalSource(t, src)
	want := `Order #42 for Alice: $19.50 (PAID) || {"status": 200, "user": "Alice"} || ID=0042 HEX=FF PCT=75.5% 100% || outer[inner(50)] || plain {braces} text`
	if sv, ok := v.(StringVal); !ok || sv.V != want {
		t.Fatalf("expected:\n  %q\ngot:\n  %v", want, v)
	}
}

func BenchmarkStringInterpolationVsConcat(b *testing.B) {
	interpSrc := `
let name = "Alice"
let id = 42
let ip = "10.0.0.1"
let ts = "2026-11-22T09:00:00Z"
$"User {name} with ID {id} logged in from {ip} at {ts}"
`
	concatSrc := `
let name = "Alice"
let id = 42
let ip = "10.0.0.1"
let ts = "2026-11-22T09:00:00Z"
"User " ^ name ^ " with ID " ^ string id ^ " logged in from " ^ ip ^ " at " ^ ts
`
	compile := func(src string) *ir.Program {
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			b.Fatalf("parse error: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatalf("type error: %v", err)
		}
		return ir.Lower(p.Arena, chk.Types, root)
	}

	interpProg := compile(interpSrc)
	concatProg := compile(concatSrc)

	b.Run("Interpolated", func(b *testing.B) {
		vm := NewVM(interpProg)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, err := vm.Run(); err != nil {
				b.Fatal(err)
			}
		}
	})

	b.Run("ManualConcat", func(b *testing.B) {
		vm := NewVM(concatProg)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, err := vm.Run(); err != nil {
				b.Fatal(err)
			}
		}
	})
}

func TestNegativeAsAndPatternsAndStructModules(t *testing.T) {
	t.Parallel()
	src := `
module Calc = struct
    let classify n =
        match n with
        | -1 -> 100
        | -42 -> 200
        | 0 -> 0
        | x -> x

    let classifyFloat f =
        match f with
        | -3.5 -> 10
        | _ -> 0

    let headPlusLen xs =
        match xs with
        | [] -> 0
        | (h :: _) as all ->
            match all with
            | [a; b; c] -> h + a + b + c
            | _ -> h

    let sumPair p =
        match p with
        | (x, _) & (_, y) -> x + y
end

let (p1, p2) as whole = (3, 4)
let (w1, w2) = whole
Calc.classify (-1) + Calc.classify (-42) + Calc.classifyFloat (-3.5) + Calc.headPlusLen [5; 6; 7] + Calc.sumPair (8, 9) + p1 + p2 + w1 + w2
`
	val := evalSource(t, src)
	// 100 + 200 + 10 + (5+5+6+7=23) + 17 + 3 + 4 + 3 + 4 = 364
	iv, ok := val.(IntVal)
	if !ok || iv.V != 364 {
		t.Fatalf("expected IntVal(364), got %v", val)
	}
}

func TestVMStepLimitsAndTimeouts(t *testing.T) {
	t.Parallel()
	compile := func(src string) *ir.Program {
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("type error: %v", err)
		}
		return ir.Lower(p.Arena, chk.Types, root)
	}

	// 1. Step limit aborts tail-recursive infinite loop
	infRec := compile(`
let rec spin n = spin (n + 1)
spin 0
`)
	vm1 := NewVM(infRec)
	vm1.SetStepLimit(500)
	if _, err := vm1.Run(); !errors.Is(err, ErrStepLimitExceeded) {
		t.Fatalf("expected ErrStepLimitExceeded, got %v", err)
	}

	// 2. try...with wildcard MUST NOT swallow step limit errors
	wrappedInf := compile(`
let rec spin n = spin (n + 1)
try
    spin 0
with
| _ -> 999
`)
	vm2 := NewVM(wrappedInf)
	vm2.SetStepLimit(500)
	if _, err := vm2.Run(); !errors.Is(err, ErrStepLimitExceeded) {
		t.Fatalf("expected try...with to propagate ErrStepLimitExceeded, got %v", err)
	}

	// 3. Context timeout aborts infinite while loop even inside try...with
	infWhile := compile(`
try
    let mutable i = 0
    while true do
        i <- i + 1
    i
with
| _ -> -1
`)
	vm3 := NewVM(infWhile)
	cancel := vm3.SetTimeout(25 * time.Millisecond)
	defer cancel()
	if _, err := vm3.Run(); !errors.Is(err, ErrExecutionCancelled) {
		t.Fatalf("expected ErrExecutionCancelled on timeout, got %v", err)
	}
}

func TestConcurrentRefCellAndArraySafety(t *testing.T) {
	t.Parallel()
	cell := &RefCell{Val: IntVal{V: 0}}
	arr := &ArrayVal{Elems: []Value{IntVal{V: 0}, IntVal{V: 1}, IntVal{V: 2}, IntVal{V: 3}}}

	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := 0; i < 200; i++ {
				cell.Set(IntVal{V: int64(id*1000 + i)})
				if v, ok := Deref(cell).(IntVal); !ok || v.V < 0 {
					t.Errorf("unexpected cell value: %v", v)
				}
				if cell.String() == "" {
					t.Errorf("expected non-empty RefCell.String()")
				}

				if !arr.Set(i%4, IntVal{V: int64(id*100 + i)}) {
					t.Errorf("arr.Set(%d) returned false", i%4)
				}
				if got, ok := arr.Get(i % 4); !ok {
					t.Errorf("arr.Get(%d) returned ok=false", i%4)
				} else if _, isInt := got.(IntVal); !isInt {
					t.Errorf("expected IntVal at arr[%d], got %T", i%4, got)
				}
				if arr.Len() != 4 {
					t.Errorf("expected arr.Len()==4, got %d", arr.Len())
				}
				if len(arr.Snapshot()) != 4 {
					t.Errorf("expected snapshot len 4")
				}
				if arr.String() == "" {
					t.Errorf("expected non-empty ArrayVal.String()")
				}
			}
		}(g)
	}
	wg.Wait()
	if _, ok := arr.Get(-1); ok {
		t.Fatalf("expected OOB arr.Get(-1) to return ok=false")
	}
	if arr.Set(99, IntVal{V: 1}) {
		t.Fatalf("expected OOB arr.Set(99) to return false")
	}
}

func TestDictStringBuilderAndChanRuntimeSafety(t *testing.T) {
	t.Parallel()
	// 1. DictVal scalar & compound (non-Go-comparable) keys + structural equality
	d := NewDictVal(8)
	d.Set(StringVal{V: "alpha"}, IntVal{V: 1})
	d.Set(IntVal{V: 42}, StringVal{V: "answer"})

	// Compound keys: TupleVal, ListVal, RecordVal (must not panic on Go map hash)
	tup1 := TupleVal{Elems: []Value{IntVal{V: 1}, StringVal{V: "x"}}}
	tup2 := TupleVal{Elems: []Value{IntVal{V: 1}, StringVal{V: "x"}}}
	d.Set(tup1, IntVal{V: 100})
	if got, ok := d.Get(tup2); !ok || !ValuesEqual(got, IntVal{V: 100}) {
		t.Fatalf("expected structural tuple key lookup to return 100, got (%v, %v)", got, ok)
	}
	d.Set(tup2, IntVal{V: 200}) // overwrite existing compound key
	if d.Count() != 3 {
		t.Fatalf("expected dict count 3 after compound key overwrite, got %d", d.Count())
	}

	rec1 := &RecordVal{Immutable: true, Fields: []RecordField{{Name: "a", Val: IntVal{V: 1}}, {Name: "b", Val: IntVal{V: 2}}}}
	rec2 := &RecordVal{Immutable: true, Fields: []RecordField{{Name: "b", Val: IntVal{V: 2}}, {Name: "a", Val: IntVal{V: 1}}}}
	d.Set(rec1, StringVal{V: "rec-ok"})
	if got, ok := d.Get(rec2); !ok || !ValuesEqual(got, StringVal{V: "rec-ok"}) {
		t.Fatalf("expected order-independent record key lookup, got (%v, %v)", got, ok)
	}
	if !d.Remove(tup2) || d.Remove(tup2) {
		t.Fatalf("expected first compound key remove true and second false")
	}
	if !ValuesEqual(d, d) || ValuesEqual(d, NewDictVal(0)) {
		t.Fatalf("unexpected DictVal identity equality")
	}

	// 2. Concurrent DictVal & StringBuilderVal safety
	sb := NewStringBuilderVal(32)
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := 0; i < 100; i++ {
				k := IntVal{V: int64(i % 16)}
				d.Set(k, IntVal{V: int64(id*100 + i)})
				_, _ = d.Get(k)
				_ = d.ContainsKey(k)
				_ = d.Count()
				_ = d.String()

				sb.Append("x")
				_ = sb.Len()
				_ = sb.String()
			}
		}(g)
	}
	wg.Wait()
	if sb.Len() != 800 {
		t.Fatalf("expected StringBuilder length 800, got %d", sb.Len())
	}
	sb.Clear()
	if sb.Len() != 0 || sb.RuneLen() != 0 || sb.ToString() != "" {
		t.Fatalf("expected cleared StringBuilder to be empty")
	}

	// 3. ChanVal double-close protection, send-on-closed, and context cancellation
	ch := NewChanVal(2)
	if !ch.TrySend(IntVal{V: 10}) || !ch.TrySend(IntVal{V: 20}) || ch.TrySend(IntVal{V: 30}) {
		t.Fatalf("unexpected TrySend behavior on cap=2 channel")
	}
	if ch.Len() != 2 {
		t.Fatalf("expected channel len 2, got %d", ch.Len())
	}
	if !ch.Close() || ch.Close() {
		t.Fatalf("expected first Close true and second Close false")
	}
	if !ch.IsClosed() {
		t.Fatalf("expected channel to report IsClosed() == true")
	}
	if err := ch.Send(nil, IntVal{V: 99}); !errors.Is(err, ErrChanClosed) {
		t.Fatalf("expected ErrChanClosed sending on closed channel, got %v", err)
	}
	if ch.TrySend(IntVal{V: 99}) {
		t.Fatalf("expected TrySend on closed channel to return false")
	}
	// Draining buffered values after close succeeds, then returns ok=false
	v1, ok1, err1 := ch.Receive(nil)
	v2, ok2, err2 := ch.Receive(nil)
	_, ok3, err3 := ch.Receive(nil)
	if err1 != nil || err2 != nil || err3 != nil || !ok1 || !ok2 || ok3 || !ValuesEqual(v1, IntVal{V: 10}) || !ValuesEqual(v2, IntVal{V: 20}) {
		t.Fatalf("unexpected drain sequence: (%v,%v,%v) (%v,%v,%v) (%v,%v)", v1, ok1, err1, v2, ok2, err2, ok3, err3)
	}

	// Context cancellation unblocks Receive and Send on unbuffered channel
	unbuf := NewChanVal(0)
	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Millisecond)
	defer cancel()
	if _, _, err := unbuf.Receive(ctx); !errors.Is(err, ErrExecutionCancelled) {
		t.Fatalf("expected ErrExecutionCancelled on blocked Receive, got %v", err)
	}
	ctx2, cancel2 := context.WithTimeout(context.Background(), 20*time.Millisecond)
	defer cancel2()
	if err := unbuf.Send(ctx2, IntVal{V: 1}); !errors.Is(err, ErrExecutionCancelled) {
		t.Fatalf("expected ErrExecutionCancelled on blocked Send, got %v", err)
	}
}

func TestVMModuleSignaturesEncapsulationAndIsolation(t *testing.T) {
	t.Parallel()
	src := `
module type COUNTER = sig
    type t
    val create : unit -> t
    val increment : t -> int -> t
    val read : t -> int
end

module CounterA : COUNTER = struct
    type t = { count: int }
    let validateStep step = if step <= 0 then 1 else step
    let create () = { count = 0 }
    let increment c step = { count = c.count + (validateStep step) }
    let read c = c.count
end

module CounterB : COUNTER = struct
    type t = int
    let validateStep step = step * 10
    let create () = 0
    let increment c step = c + (validateStep step)
    let read c = c
end

module type ACCUM = sig
    val add : int -> unit
    val get : unit -> int
end

module Accum : ACCUM = struct
    let mutable total = 0
    let clamp n = if n < 0 then 0 else n
    let add n = total <- total + (clamp n)
    let get () = total
end

module type STACK = sig
    type t<'a>
    val empty : unit -> t<'a>
    val push : 'a -> t<'a> -> t<'a>
    val pop : t<'a> -> ('a * t<'a>) option
end

module Stack : STACK = struct
    type t<'a> = 'a list
    let empty () = []
    let push x s = x :: s
    let pop s =
        match s with
        | [] -> None
        | h :: rest -> Some (h, rest)
end

let a0 = CounterA.create ()
let a1 = CounterA.increment a0 (-5)
let a2 = CounterA.increment a1 4

let b0 = CounterB.create ()
let b1 = CounterB.increment b0 3

Accum.add (-10)
Accum.add 7
Accum.add 8

let s = Stack.empty () |> Stack.push 10 |> Stack.push 25
let topVal =
    match Stack.pop s with
    | Some (v, _) -> v
    | None -> 0

CounterA.read a2 + CounterB.read b1 + Accum.get () + topVal
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type check failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := NewVM(prog)
	res, err := vm.Run()
	if err != nil {
		t.Fatalf("VM run failed: %v", err)
	}
	// CounterA: 1 + 4 = 5; CounterB: 3 * 10 = 30; Accum: 0 + 7 + 8 = 15; Stack top: 25 => 75
	iv, ok := res.(IntVal)
	if !ok || iv.V != 75 {
		t.Fatalf("expected 75, got %v", res)
	}

	// Verify runtime module RecordVal for CounterA does NOT contain validateStep.
	counterAVal, ok := vm.Globals[p.Arena.Strings.InternString("CounterA")]
	if !ok {
		t.Fatalf("expected CounterA in Globals")
	}
	rec, ok := counterAVal.(*RecordVal)
	if !ok {
		t.Fatalf("expected CounterA to be *RecordVal, got %T", counterAVal)
	}
	if _, leaked := rec.GetFieldByID(p.Arena.Strings.InternString("validateStep")); leaked {
		t.Fatalf("private helper validateStep leaked into runtime RecordVal for CounterA")
	}
	if len(rec.Fields) != 3 {
		t.Fatalf("expected exactly 3 runtime exports on CounterA, got %d", len(rec.Fields))
	}

	// Verify Accum runtime RecordVal does NOT contain mutable `total` or `clamp`.
	accumVal, ok := vm.Globals[p.Arena.Strings.InternString("Accum")]
	if !ok {
		t.Fatalf("expected Accum in Globals")
	}
	accumRec := accumVal.(*RecordVal)
	if _, leaked := accumRec.GetFieldByID(p.Arena.Strings.InternString("total")); leaked {
		t.Fatalf("private mutable total leaked into runtime RecordVal for Accum")
	}
	if _, leaked := accumRec.GetFieldByID(p.Arena.Strings.InternString("clamp")); leaked {
		t.Fatalf("private helper clamp leaked into runtime RecordVal for Accum")
	}
}

func TestMutableRecordFieldsVMAndConcurrency(t *testing.T) {
	t.Parallel()
	src := `
type Counter = { mutable count: int; name: string }
type Wrapper = { inner: Counter }

let bump c delta = c.count <- c.count + delta

let c = { count = 0; name = "hits" }
c.count <- 5
bump c 7
let w = { inner = c }
w.inner.count <- w.inner.count + 3

let snap = { c with count = 100 }
let makeStepper r = fn () -> r.count <- r.count + 1
let step = makeStepper c
step ()
step ()

module type COUNTER = sig
    type t
    val create : unit -> t
    val increment : t -> int -> unit
    val read : t -> int
end

module EncapCounter : COUNTER =
    type t = { mutable count: int }
    let validateStep step = if step <= 0 then 1 else step
    let create () = { count = 0 }
    let increment r s = r.count <- r.count + (validateStep s)
    let read r = r.count

let ec = EncapCounter.create ()
EncapCounter.increment ec (-5)
EncapCounter.increment ec 9

(c.count, snap.count, EncapCounter.read ec)
`
	for _, optimize := range []bool{false, true} {
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("optimize=%v parse error: %v", optimize, err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("optimize=%v type error: %v", optimize, err)
		}
		prog := ir.Lower(p.Arena, chk.Types, root)
		if optimize {
			ir.Optimize(prog)
		}
		val, err := NewVM(prog).Run()
		if err != nil {
			t.Fatalf("optimize=%v runtime error: %v", optimize, err)
		}
		tup, ok := val.(TupleVal)
		if !ok || len(tup.Elems) != 3 {
			t.Fatalf("optimize=%v expected 3-tuple, got %T (%v)", optimize, val, val)
		}
		// c.count: 0 -> 5 -> +7 (12) -> +3 (15) -> +1 (16) -> +1 (17)
		// snap.count: 100 (isolated copy-with)
		// EncapCounter.read ec: 0 -> +1 (1) -> +9 (10)
		if tup.Elems[0].(IntVal).V != 17 || tup.Elems[1].(IntVal).V != 100 || tup.Elems[2].(IntVal).V != 10 {
			t.Fatalf("optimize=%v expected (17, 100, 10), got %v", optimize, val)
		}
	}

	// Thread-safety stress test on RecordVal concurrent reads, writes, equality, and snapshots under -race
	st := token.NewStringTable(64, 16)
	fID := st.InternString("count")
	rec := NewRecordVal(1, false)
	rec.PutFieldInit(fID, "count", IntVal{V: 0})
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := 0; i < 200; i++ {
				rec.SetField(fID, "count", IntVal{V: int64(id*1000 + i)})
				if _, ok := rec.GetField(fID, "count"); !ok {
					t.Errorf("missing field during concurrent access")
				}
				_ = rec.String()
				_ = ValuesEqual(rec, rec)
				dst := NewRecordVal(2, false)
				dst.CopyFieldsFrom(rec)
			}
		}(g)
	}
	wg.Wait()
}

func TestRefutableLetDestructuringVM(t *testing.T) {
	t.Parallel()
	failCases := []struct {
		name     string
		src      string
		wantLine string
	}{
		{
			name:     "list pattern too short for scrutinee",
			src:      "let x = 1\nlet [a] = [1; 2]\na\n",
			wantLine: "line 2, col 5",
		},
		{
			name:     "list pattern too long for scrutinee",
			src:      "let [a; b] = [1]\na + b\n",
			wantLine: "line 1, col 5",
		},
		{
			name:     "empty list pattern against non-empty list",
			src:      "let [] = [1]\n0\n",
			wantLine: "line 1, col 5",
		},
		{
			name:     "cons pattern against empty list",
			src:      "let h :: t = []\nh\n",
			wantLine: "line 1, col 5",
		},
		{
			name:     "Some pattern against None",
			src:      "let x = None\nlet Some v = x\nv\n",
			wantLine: "line 2, col 5",
		},
		{
			name:     "None pattern against Some",
			src:      "let None = Some 1\n0\n",
			wantLine: "line 1, col 5",
		},
		{
			name:     "nested refutable pattern in tuple",
			src:      "let (Some a, [b; 2]) = (Some 10, [20; 3])\na + b\n",
			wantLine: "line 1, col 5",
		},
		{
			name:     "short-circuit nested list head on short list",
			src:      "let [Some a; Some b] = [Some 1]\na + b\n",
			wantLine: "line 1, col 5",
		},
		{
			name:     "constant pattern mismatch",
			src:      "let (a, 42) = (1, 99)\na\n",
			wantLine: "line 1, col 5",
		},
	}

	for _, optimize := range []bool{false, true} {
		for _, tc := range failCases {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("%s (opt=%v): parse error: %v", tc.name, optimize, err)
			}
			chk := types.NewChecker(p.Arena, nil)
			chk.AttachSource(p.Source(), p.Tokens())
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("%s (opt=%v): type error: %v", tc.name, optimize, err)
			}
			if len(chk.Warnings) == 0 {
				t.Fatalf("%s (opt=%v): expected refutability warning, got none", tc.name, optimize)
			}
			prog := ir.Lower(p.Arena, chk.Types, root)
			if optimize {
				ir.Optimize(prog)
			}
			_, runErr := NewVM(prog).Run()
			if runErr == nil {
				t.Fatalf("%s (opt=%v): expected runtime match failure, got nil", tc.name, optimize)
			}
			msg := runErr.Error()
			if !strings.Contains(msg, "match failure in let binding") || !strings.Contains(msg, tc.wantLine) {
				t.Fatalf("%s (opt=%v): expected match failure containing %q, got %q", tc.name, optimize, tc.wantLine, msg)
			}
		}
	}

	// Positive cases + try/with catchability of refutable let failure
	okSrc := `
let [a; b] = [10; 20]
let h :: t = [3; 4; 5]
let Some s = Some 7
let [] = []
let caught =
    try
        let [only] = [1; 2]
        only
    with
    | Failure msg -> 999
(a + b + h + s, caught)
`
	val := evalSource(t, okSrc)
	tup, ok := val.(TupleVal)
	if !ok || tup.Elems[0].(IntVal).V != 40 || tup.Elems[1].(IntVal).V != 999 {
		t.Fatalf("expected (40, 999), got %v", val)
	}
}

func TestTypeTestPatterns(t *testing.T) {
	t.Parallel()
	src := `
exception NotFound of string
exception Timeout of int

let testOne flag =
    try
        if flag == 1 then raise (NotFound "missing")
        elif flag == 2 then raise (Timeout 500)
        else raise "plain failure"
    with
    | :? NotFound as e ->
        match e with
        | NotFound msg -> "nf:" ^ msg
        | _ -> "unexpected"
    | :? Timeout -> "timeout"
    | :? Failure -> "failure"
    | :? System.Exception -> "any"

let r1 = testOne 1
let r2 = testOne 2
let r3 = testOne 3

let r4 =
    try
        raise (Timeout 99)
    with
    | :? NotFound -> -1
    | :? System.Exception as ex ->
        match ex with
        | Timeout ms -> ms
        | _ -> 0

let r5 =
    match 42 with
    | :? int as n -> n + 1

(r1, r2, r3, r4, r5)
`
	val := evalSource(t, src)
	tup, ok := val.(TupleVal)
	if !ok || len(tup.Elems) != 5 {
		t.Fatalf("expected 5-tuple, got %v", val)
	}
	if tup.Elems[0].(StringVal).V != "nf:missing" {
		t.Fatalf("expected nf:missing, got %v", tup.Elems[0])
	}
	if tup.Elems[1].(StringVal).V != "timeout" {
		t.Fatalf("expected timeout, got %v", tup.Elems[1])
	}
	if tup.Elems[2].(StringVal).V != "failure" {
		t.Fatalf("expected failure, got %v", tup.Elems[2])
	}
	if tup.Elems[3].(IntVal).V != 99 {
		t.Fatalf("expected 99, got %v", tup.Elems[3])
	}
	if tup.Elems[4].(IntVal).V != 43 {
		t.Fatalf("expected 43, got %v", tup.Elems[4])
	}

	// Unknown type or mismatched static type must be rejected at compile time.
	for _, bad := range []string{
		`try 1 with | :? DoesNotExist -> 0`,
		`match 42 with | :? string -> 0 | _ -> 1`,
	} {
		p, root, err := parser.ParseSource([]byte(bad), nil)
		if err != nil {
			t.Fatalf("parse failed unexpectedly for %q: %v", bad, err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err == nil {
			t.Fatalf("expected type error for %q, got nil", bad)
		}
	}
}

func TestOptionalParameters(t *testing.T) {
	t.Parallel()
	src := `
let greet ?name =
    match name with
    | Some n -> "hi " ^ n
    | None -> "hi world"

let bump (?step: int) x =
    match step with
    | Some s -> x + s
    | None -> x + 1

let r1 = greet ()
let r2 = greet "alice"
let r3 = greet (Some "bob")
let r4 = greet None
let r5 = "eve" |> greet
let n1 = bump () 10
let n2 = bump 5 10
let n3 = bump (Some 7) 10
let n4 = bump None 10
(r1, r2, r3, r4, r5, n1 + n2 + n3 + n4)
`
	val := evalSource(t, src)
	tup, ok := val.(TupleVal)
	if !ok || len(tup.Elems) != 6 {
		t.Fatalf("expected 6-tuple, got %v", val)
	}
	wantStrs := []string{"hi world", "hi alice", "hi bob", "hi world", "hi eve"}
	for i, w := range wantStrs {
		if got := tup.Elems[i].(StringVal).V; got != w {
			t.Fatalf("elem %d: expected %q, got %q", i, w, got)
		}
	}
	if got := tup.Elems[5].(IntVal).V; got != 11+15+17+11 {
		t.Fatalf("expected 54, got %d", got)
	}

	// Wrong argument type must still fail type checking.
	bad := `
let bump (?step: int) x =
    match step with
    | Some s -> x + s
    | None -> x + 1
let bad = bump "nope" 10
`
	p, root, err := parser.ParseSource([]byte(bad), nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err == nil {
		t.Fatalf("expected type mismatch error for wrong optional parameter type")
	}
}

func TestOOPNamespaceAndFunctorExpr(t *testing.T) {
	t.Parallel()
	src := `
namespace Demo.OOP

type IFormatter =
    abstract member Format : int -> string

type Base(seed: int) =
    member _.Seed = seed

type Acc(init: int) =
    inherit Base(init)
    val mutable count : int
    member this.Add delta = this.count <- this.count + delta
    member this.Total () = this.Seed + this.count

type Point = { X: int; Y: int }
type Num = int

type System.Int32 with
    member this.IsEven = this % 2 == 0

type Num with
    member this.Triple = this * 3

type Point with
    member this.Sum () = this.X + this.Y

module type S = sig
    type t
end

module IntMod = struct
    type t = int
end

module MakeId = functor (X: S) -> struct
    type Alias = X.t
    let id (v: Alias) : Alias = v
end

module R = MakeId(IntMod)

let fmt = { new IFormatter with member _.Format n = $"n={n}" }
let acc = Acc 10
acc.Add 5
acc.Add 7
let pt = { X = 3; Y = 4 }
let v : R.Alias = R.id 42
(fmt.Format v, acc.Total (), (4).IsEven, (5).IsEven, pt.Sum () + (5).Triple)
`
	val := evalSource(t, src)
	tup, ok := val.(TupleVal)
	if !ok || len(tup.Elems) != 5 {
		t.Fatalf("expected 5-tuple, got %v", val)
	}
	if tup.Elems[0].(StringVal).V != "n=42" {
		t.Fatalf("expected n=42, got %v", tup.Elems[0])
	}
	if tup.Elems[1].(IntVal).V != 22 {
		t.Fatalf("expected 22, got %v", tup.Elems[1])
	}
	if !tup.Elems[2].(BoolVal).V || tup.Elems[3].(BoolVal).V {
		t.Fatalf("expected (true, false) for IsEven, got (%v, %v)", tup.Elems[2], tup.Elems[3])
	}
	if tup.Elems[4].(IntVal).V != 22 {
		t.Fatalf("expected 22 for pt.Sum() + (5).Triple, got %v", tup.Elems[4])
	}

	// Missing interface member in object expression must fail type checking.
	missingMember := `
type IPrintable =
    abstract member Print : unit -> string
let bad = { new IPrintable with member _.Other () = "x" }
`
	p, root, err := parser.ParseSource([]byte(missingMember), nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err == nil {
		t.Fatalf("expected compile error for missing interface member Print")
	}
}

func TestValueEqualityHashCompareAndString(t *testing.T) {
	t.Parallel()
	st := token.NewStringTable(256, 32)
	tagSome := st.InternString("Some")
	tagNone := st.InternString("None")
	fX := st.InternString("x")
	fY := st.InternString("y")

	negZero := math.Copysign(0, -1)
	recA := &RecordVal{
		Immutable: true,
		Fields:    []RecordField{{ID: fX, Name: "x", Val: IntVal{V: 1}}, {ID: fY, Name: "y", Val: StringVal{V: "a"}}},
	}
	recB := &RecordVal{
		Immutable: true,
		Fields:    []RecordField{{ID: fX, Name: "x", Val: IntVal{V: 1}}, {ID: fY, Name: "y", Val: StringVal{V: "a"}}},
	}
	recDiff := &RecordVal{
		Immutable: true,
		Fields:    []RecordField{{ID: fX, Name: "x", Val: IntVal{V: 2}}, {ID: fY, Name: "y", Val: StringVal{V: "a"}}},
	}
	recShort := &RecordVal{
		Immutable: true,
		Fields:    []RecordField{{ID: fX, Name: "x", Val: IntVal{V: 1}}},
	}

	list12 := SliceToList([]Value{IntVal{V: 1}, IntVal{V: 2}})
	list12Copy := SliceToList([]Value{IntVal{V: 1}, IntVal{V: 2}})
	list1 := SliceToList([]Value{IntVal{V: 1}})
	list13 := SliceToList([]Value{IntVal{V: 1}, IntVal{V: 3}})

	adtSome1 := ADTVal{Tag: tagSome, TagName: "Some", Payload: IntVal{V: 7}}
	adtSome1Copy := ADTVal{Tag: tagSome, TagName: "Some", Payload: IntVal{V: 7}}
	adtSome2 := ADTVal{Tag: tagSome, TagName: "Some", Payload: IntVal{V: 8}}
	adtNone := ADTVal{Tag: tagNone, TagName: "None"}
	adtNoneCopy := ADTVal{Tag: tagNone, TagName: "None"}

	t.Run("EqualPairsShareIdenticalHash", func(t *testing.T) {
		equalPairs := [][2]Value{
			{Unit, UnitVal{}},
			{BoolVal{V: true}, BoolVal{V: true}},
			{BoolVal{V: false}, BoolVal{V: false}},
			{IntVal{V: 42}, IntVal{V: 42}},
			{FloatVal{V: 3.5}, FloatVal{V: 3.5}},
			{FloatVal{V: 0.0}, FloatVal{V: negZero}},
			{StringVal{V: "fml"}, StringVal{V: "fml"}},
			{TupleVal{Elems: []Value{IntVal{V: 1}, BoolVal{V: true}}}, TupleVal{Elems: []Value{IntVal{V: 1}, BoolVal{V: true}}}},
			{EmptyList, EmptyList},
			{list12, list12Copy},
			{adtSome1, adtSome1Copy},
			{adtNone, adtNoneCopy},
			{recA, recA},
			{recA, recB},
			{&RefCell{Val: IntVal{V: 9}}, IntVal{V: 9}},
		}
		for i, pair := range equalPairs {
			a, b := pair[0], pair[1]
			if !ValuesEqual(a, b) || !ValuesEqual(b, a) {
				t.Fatalf("pair %d: expected ValuesEqual(%v, %v) == true", i, a, b)
			}
			ha, hb := hashValue(a), hashValue(b)
			if ha != hb {
				t.Fatalf("pair %d: hash invariant violated for equal values (%v, %v): %d != %d", i, a, b, ha, hb)
			}
			if CompareValues(a, b) != 0 || CompareValues(b, a) != 0 {
				t.Fatalf("pair %d: expected CompareValues == 0 for (%v, %v)", i, a, b)
			}
		}
	})

	t.Run("UnequalPairsAndOrdering", func(t *testing.T) {
		unequalPairs := [][2]Value{
			{Unit, IntVal{V: 0}},
			{BoolVal{V: false}, BoolVal{V: true}},
			{BoolVal{V: true}, IntVal{V: 1}},
			{IntVal{V: 1}, IntVal{V: 2}},
			{FloatVal{V: 1.5}, FloatVal{V: 2.5}},
			{FloatVal{V: math.NaN()}, FloatVal{V: math.NaN()}},
			{StringVal{V: "a"}, StringVal{V: "b"}},
			{TupleVal{Elems: []Value{IntVal{V: 1}}}, TupleVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}}}},
			{TupleVal{Elems: []Value{IntVal{V: 1}}}, TupleVal{Elems: []Value{IntVal{V: 2}}}},
			{list12, list1},
			{list12, list13},
			{list12, IntVal{V: 1}},
			{adtSome1, adtSome2},
			{adtSome1, adtNone},
			{adtSome1, ADTVal{Tag: tagSome, TagName: "Some", Payload: nil}},
			{recA, recDiff},
			{recA, recShort},
			{recA, IntVal{V: 1}},
		}
		for i, pair := range unequalPairs {
			a, b := pair[0], pair[1]
			if ValuesEqual(a, b) {
				t.Fatalf("pair %d: expected ValuesEqual(%v, %v) == false", i, a, b)
			}
		}

		orderedPairs := [][2]Value{
			{IntVal{V: -5}, IntVal{V: 10}},
			{FloatVal{V: -1.5}, FloatVal{V: 2.5}},
			{StringVal{V: "alpha"}, StringVal{V: "beta"}},
			{BoolVal{V: false}, BoolVal{V: true}},
			{TupleVal{Elems: []Value{IntVal{V: 1}}}, TupleVal{Elems: []Value{IntVal{V: 2}}}},
		}
		for _, pair := range orderedPairs {
			a, b := pair[0], pair[1]
			if got := CompareValues(a, b); got >= 0 {
				t.Fatalf("expected CompareValues(%v, %v) < 0, got %d", a, b, got)
			}
			if got := CompareValues(b, a); got <= 0 {
				t.Fatalf("expected CompareValues(%v, %v) > 0, got %d", b, a, got)
			}
		}
	})

	t.Run("DictComplexKeyHashingAndAllValueStrings", func(t *testing.T) {
		d := NewDictVal(4)
		d.Set(list12, StringVal{V: "list_ok"})
		d.Set(adtSome1, StringVal{V: "adt_ok"})
		d.Set(recA, StringVal{V: "rec_ok"})
		if v, ok := d.Get(list12Copy); !ok || v.(StringVal).V != "list_ok" {
			t.Fatalf("Dict.Get(list12Copy): got (%v, %v)", v, ok)
		}
		if v, ok := d.Get(adtSome1Copy); !ok || v.(StringVal).V != "adt_ok" {
			t.Fatalf("Dict.Get(adtSome1Copy): got (%v, %v)", v, ok)
		}
		if v, ok := d.Get(recB); !ok || v.(StringVal).V != "rec_ok" {
			t.Fatalf("Dict.Get(recB): got (%v, %v)", v, ok)
		}
		// Default hashValue branch (reference type such as *ChanVal)
		ch := NewChanVal(2)
		d.Set(ch, IntVal{V: 55})
		if v, ok := d.Get(ch); !ok || v.(IntVal).V != 55 {
			t.Fatalf("Dict.Get(ch): got (%v, %v)", v, ok)
		}

		// Exercise String() on every Value type (including open & closed ChanVal, NativeVal, BuiltinVal, DisposableVal).
		openChanStr := ch.String()
		ch.Close()
		closedChanStr := ch.String()
		if !strings.Contains(openChanStr, "len=") || !strings.Contains(closedChanStr, "closed") {
			t.Fatalf("unexpected ChanVal.String(): open=%q closed=%q", openChanStr, closedChanStr)
		}

		builtin := &BuiltinVal{Name: "demo", Arity: 1}
		clos := &ClosureVal{}
		disp := &DisposableVal{Inner: StringVal{V: "handle"}}
		natDefault := &NativeVal{Kind: "myNative", Payload: 1}
		natCustom := &NativeVal{Kind: "custom", Format: func(any) string { return "formatted_native" }}
		sb := NewStringBuilderVal(8)
		sb.Append("hi")

		for _, v := range []Value{
			Unit, BoolVal{V: true}, BoolVal{V: false}, IntVal{V: 1}, FloatVal{V: 1.5},
			StringVal{V: "s"}, TupleVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}}},
			EmptyList, list12, &ArrayVal{Elems: []Value{IntVal{V: 1}}}, recA,
			adtSome1, adtNone, &RefCell{Val: IntVal{V: 3}}, clos, builtin, disp,
			natDefault, natCustom, d, sb, ch,
		} {
			if v.String() == "" {
				t.Fatalf("empty String() for %T", v)
			}
		}
		if natCustom.String() != "formatted_native" || !strings.Contains(builtin.String(), "demo") {
			t.Fatalf("unexpected String(): native=%q builtin=%q", natCustom.String(), builtin.String())
		}
		var nilExn *RaisedException
		if nilExn.Error() != "exception" {
			t.Fatalf("expected 'exception' for nil RaisedException, got %q", nilExn.Error())
		}
		if err := NewRaisedException(StringVal{V: "oops"}); !strings.Contains(err.Error(), "oops") {
			t.Fatalf("unexpected RaisedException error: %v", err)
		}
	})
}

func TestVMLifecycleSetContextDisposeSwitchTagAndArrayStore(t *testing.T) {
	t.Parallel()
	t.Run("SetContextPreCancelledAndLiveCancel", func(t *testing.T) {
		p, root, err := parser.ParseSource([]byte(`let rec spin n = spin (n + 1)`+"\n"+`spin 0`), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("type error: %v", err)
		}
		prog := ir.Lower(p.Arena, chk.Types, root)

		ctx, cancel := context.WithCancel(context.Background())
		cancel()
		vm := NewVM(prog)
		vm.SetContext(ctx)
		if _, err := vm.Run(); !errors.Is(err, ErrExecutionCancelled) {
			t.Fatalf("expected ErrExecutionCancelled for pre-cancelled SetContext, got %v", err)
		}

		ctx2, cancel2 := context.WithTimeout(context.Background(), 25*time.Millisecond)
		defer cancel2()
		vm2 := NewVM(prog)
		vm2.SetContext(ctx2)
		if _, err := vm2.Run(); !errors.Is(err, ErrExecutionCancelled) {
			t.Fatalf("expected ErrExecutionCancelled for SetContext timeout, got %v", err)
		}
	})

	t.Run("DisposeValueDirectAndNestedRefCellAndUseUnwind", func(t *testing.T) {
		var count atomic.Int32
		dv := &DisposableVal{
			Inner:     StringVal{V: "res"},
			OnDispose: func() { count.Add(1) },
		}
		DisposeValue(dv)
		DisposeValue(dv) // idempotent
		if count.Load() != 1 {
			t.Fatalf("expected OnDispose called once, got %d", count.Load())
		}

		var cellCount atomic.Int32
		cell := &RefCell{Val: &DisposableVal{
			Inner:     IntVal{V: 7},
			OnDispose: func() { cellCount.Add(1) },
		}}
		DisposeValue(cell)
		DisposeValue(IntVal{V: 1}) // no-op on non-disposable
		if cellCount.Load() != 1 {
			t.Fatalf("expected nested RefCell DisposableVal disposed once, got %d", cellCount.Load())
		}

		// Verify `let use` disposes resource even when body raises an exception.
		var unwindDisposed atomic.Int32
		src := `
exception Fail of string
let res =
    try
        let use h = makeHandle ()
        raise (Fail "boom")
    with
    | Fail m -> m
res
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		makeHandleSym := p.Arena.Strings.InternString("makeHandle")
		chk.Scopes[0][makeHandleSym] = types.Binding{
			Scheme: types.TypeScheme{
				Body: chk.Types.Add(types.TypeNode{
					Kind:  types.TyArrow,
					Left:  uint32(types.TypeUnit),
					Right: uint32(types.TypeString),
				}),
			},
		}
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("type error: %v", err)
		}
		prog := ir.Lower(p.Arena, chk.Types, root)
		vm := NewVM(prog)
		vm.DefineGlobal("makeHandle", &BuiltinVal{
			Name:  "makeHandle",
			Arity: 1,
			Fn: func(_ *VM, _ []Value) (Value, error) {
				return &DisposableVal{
					Inner:     StringVal{V: "opened"},
					OnDispose: func() { unwindDisposed.Add(1) },
				}, nil
			},
		})
		val, err := vm.Run()
		if err != nil {
			t.Fatalf("runtime error: %v", err)
		}
		if sv, ok := val.(StringVal); !ok || sv.V != "boom" {
			t.Fatalf("expected 'boom', got %v", val)
		}
		if unwindDisposed.Load() != 1 {
			t.Fatalf("expected let use to dispose on exception unwind, count=%d", unwindDisposed.Load())
		}
	})

	t.Run("ExtractSwitchTagAllBranches", func(t *testing.T) {
		st := token.NewStringTable(128, 16)
		helloID := st.InternString("hello")
		ctorID := st.InternString("MyTag")

		if got := ExtractSwitchTag(BoolVal{V: true}, st); got != 1 {
			t.Fatalf("BoolVal(true): got %d want 1", got)
		}
		if got := ExtractSwitchTag(BoolVal{V: false}, st); got != 0 {
			t.Fatalf("BoolVal(false): got %d want 0", got)
		}
		if got := ExtractSwitchTag(IntVal{V: 123}, st); got != 123 {
			t.Fatalf("IntVal(123): got %d want 123", got)
		}
		if got := ExtractSwitchTag(StringVal{V: "hello"}, st); got != uint32(helloID) {
			t.Fatalf("StringVal(hello): got %d want %d", got, helloID)
		}
		if got := ExtractSwitchTag(ADTVal{Tag: ctorID, TagName: "MyTag"}, st); got != uint32(ctorID) {
			t.Fatalf("ADTVal: got %d want %d", got, ctorID)
		}
		if got := ExtractSwitchTag(Unit, st); got != 0 {
			t.Fatalf("Unit default: got %d want 0", got)
		}
	})

	t.Run("VMStoreArrayElemInBoundsOOBAndTypeError", func(t *testing.T) {
		runArrayStore := func(arrVal Value, idx int64) (*ArrayVal, error) {
			st := token.NewStringTable(128, 16)
			prog := ir.NewProgram(16, st)
			arrSym := st.InternString("arr")
			arrVar := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(arrSym)})
			idxIns := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: uint64(idx)})
			valIns := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 77})
			prog.Root = prog.Emit(ir.IRInstr{
				Kind:  ir.IRStore,
				SubOp: ir.StoreArrayElem,
				Arg0:  uint32(arrVar),
				Arg1:  uint32(valIns),
				Aux:   uint32(idxIns),
			})
			vm := NewVM(prog)
			vm.DefineGlobal("arr", arrVal)
			_, err := vm.Run()
			av, _ := arrVal.(*ArrayVal)
			return av, err
		}

		arr := &ArrayVal{Elems: []Value{IntVal{V: 1}, IntVal{V: 2}}}
		if _, err := runArrayStore(arr, 1); err != nil {
			t.Fatalf("in-bounds VM StoreArrayElem failed: %v", err)
		}
		if got, ok := arr.Get(1); !ok || got.(IntVal).V != 77 {
			t.Fatalf("expected arr[1]==77, got (%v, %v)", got, ok)
		}
		if _, err := runArrayStore(arr, 5); err == nil || !strings.Contains(err.Error(), "out of bounds") {
			t.Fatalf("expected OOB error, got %v", err)
		}
		if _, err := runArrayStore(IntVal{V: 0}, 0); err == nil {
			t.Fatalf("expected type error storing into non-array")
		}
	})
}

func TestRuntimeBackendOptimizationsInvariants(t *testing.T) {
	t.Parallel()

	t.Run("OPT-BE-01_mutual_rec_TCO_and_escaped_closures", func(t *testing.T) {
		src := `
let rec isEven (n: int) =
    if n == 0 then true else isOdd (n - 1)
and isOdd (n: int) =
    if n == 0 then false else isEven (n - 1)

let rec buildThunks (n: int) (acc: (unit -> int) list) =
    if n == 0 then acc
    else
        let thunk = fn () -> n
        buildThunks (n - 1) (thunk :: acc)

let thunks = buildThunks 3 []
let firstVal =
    match thunks with
    | f :: _ -> f ()
    | [] -> -1
(isEven 20000, firstVal)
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
		vm := NewVM(prog)
		res, err := vm.Run()
		if err != nil {
			t.Fatalf("vm.Run failed: %v", err)
		}
		tup, ok := res.(TupleVal)
		if !ok || len(tup.Elems) != 2 || !tup.Elems[0].(BoolVal).V || tup.Elems[1].(IntVal).V != 1 {
			t.Fatalf("expected (true, 1), got %v", res)
		}
	})

	t.Run("OPT-BE-03_direct_for_to_downto_and_for_in", func(t *testing.T) {
		src := `
let mutable s1 = 0
for i = 1 to 100 do
    s1 <- s1 + i
let mutable s2 = 0
for i = 10 downto 1 do
    s2 <- s2 + i
let mutable s3 = 0
for i = 1 downto 5 do
    s3 <- s3 + i
let mutable s4 = 0
for x in [10; 20; 30] do
    s4 <- s4 + x
(s1, s2, s3, s4)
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
		vm := NewVM(prog)
		res, err := vm.Run()
		if err != nil {
			t.Fatalf("vm.Run failed: %v", err)
		}
		tup := res.(TupleVal)
		if tup.Elems[0].(IntVal).V != 5050 || tup.Elems[1].(IntVal).V != 55 ||
			tup.Elems[2].(IntVal).V != 0 || tup.Elems[3].(IntVal).V != 60 {
			t.Fatalf("expected (5050, 55, 0, 60), got %v", res)
		}
	})

	t.Run("OPT-BE-04_immutable_record_guard_and_GetFieldByID", func(t *testing.T) {
		st := token.NewStringTable(64, 16)
		xID := st.InternString("x")
		rec := NewRecordVal(2, true)
		rec.PutFieldInit(xID, "x", IntVal{V: 42})
		if v, ok := rec.GetFieldByID(xID); !ok || v.(IntVal).V != 42 {
			t.Fatalf("expected GetFieldByID(x)==42, got (%v, %v)", v, ok)
		}
		if rec.SetField(xID, "x", IntVal{V: 99}) {
			t.Fatalf("expected SetField to reject mutation on Immutable RecordVal")
		}
	})

	t.Run("OPT-BE-05_Apply2_and_ApplyN", func(t *testing.T) {
		add3 := &BuiltinVal{
			Name:  "add3",
			Arity: 3,
			Fn: func(_ *VM, args []Value) (Value, error) {
				return IntVal{V: args[0].(IntVal).V + args[1].(IntVal).V + args[2].(IntVal).V}, nil
			},
		}
		vm := NewVM(ir.NewProgram(16, token.NewStringTable(16, 16)))
		part, err := vm.Apply2(add3, IntVal{V: 10}, IntVal{V: 20})
		if err != nil {
			t.Fatalf("Apply2 partial failed: %v", err)
		}
		res, err := vm.Apply(part, IntVal{V: 12})
		if err != nil || res.(IntVal).V != 42 {
			t.Fatalf("expected 42 from partial Apply2+Apply, got (%v, %v)", res, err)
		}
		resN, err := vm.ApplyN(add3, []Value{IntVal{V: 1}, IntVal{V: 2}, IntVal{V: 3}})
		if err != nil || resN.(IntVal).V != 6 {
			t.Fatalf("expected 6 from ApplyN, got (%v, %v)", resN, err)
		}
	})
}

func TestRuntimeValuesEnvDictChanAndHelpersUnit(t *testing.T) {
	t.Parallel()
	st := token.NewStringTable(256, 64)
	symA := st.InternString("a")
	symB := st.InternString("b")
	symC := st.InternString("c")

	// 1. Env snapshots, ClosureVal.BindCapture, CommitToGlobals
	env := &Env{}
	env.Bind(symA, IntVal{V: 10})
	env.Bind(symB, StringVal{V: "hi"})
	all := env.SnapshotAll()
	if len(all) < 2 {
		t.Fatalf("expected SnapshotAll >= 2 bindings, got %d", len(all))
	}
	clos := &ClosureVal{Param: symA}
	clos.BindCapture(symB, StringVal{V: "cap"})
	if len(clos.Captures) != 1 || clos.Captures[0].Sym != symB {
		t.Fatalf("unexpected BindCapture result: %+v", clos.Captures)
	}
	globals := make(map[token.StringID]Value)
	env.CommitToGlobals(globals)
	if globals[symA].(IntVal).V != 10 {
		t.Fatalf("CommitToGlobals missed symA")
	}

	// 2. DictVal operations (scalar + compound keys, Entries, Keys, Values, Clear)
	d := NewDictVal(4)
	d.Set(IntVal{V: 1}, StringVal{V: "one"})
	d.Set(TupleVal{Elems: []Value{IntVal{V: 2}, BoolVal{V: true}}}, StringVal{V: "pair"})
	if d.Count() != 2 || len(d.Keys()) != 2 || len(d.Values()) != 2 || len(d.Entries()) != 2 {
		t.Fatalf("unexpected DictVal counts: count=%d keys=%d vals=%d entries=%d", d.Count(), len(d.Keys()), len(d.Values()), len(d.Entries()))
	}
	if v, ok := d.Get(TupleVal{Elems: []Value{IntVal{V: 2}, BoolVal{V: true}}}); !ok || v.(StringVal).V != "pair" {
		t.Fatalf("compound DictVal lookup failed: (%v, %v)", v, ok)
	}
	d.Clear()
	if d.Count() != 0 {
		t.Fatalf("expected DictVal count 0 after Clear, got %d", d.Count())
	}

	// 3. ChanVal TryReceive (empty, buffered, closed)
	ch := NewChanVal(1)
	if _, ok := ch.TryReceive(); ok {
		t.Fatalf("expected TryReceive on empty open chan -> (_, false)")
	}
	if !ch.TrySend(IntVal{V: 77}) {
		t.Fatalf("expected TrySend to succeed")
	}
	if v, ok := ch.TryReceive(); !ok || v.(IntVal).V != 77 {
		t.Fatalf("expected TryReceive -> (77, true), got (%v, %v)", v, ok)
	}
	ch.Close()
	if _, ok := ch.TryReceive(); ok {
		t.Fatalf("expected TryReceive on closed empty chan -> (_, false)")
	}

	// 4. RecordVal mutable fields, CopyFieldsFrom, SnapshotByName, and GetField fallback
	r1 := NewRecordVal(2, false)
	r1.PutFieldInit(symA, "a", IntVal{V: 1})
	r1.PutFieldInit(symB, "b", IntVal{V: 2})
	if !r1.SetField(symA, "a", IntVal{V: 11}) {
		t.Fatalf("expected SetField on mutable record to succeed")
	}
	snap := r1.SnapshotByName()
	if snap["a"].(IntVal).V != 11 || snap["b"].(IntVal).V != 2 {
		t.Fatalf("unexpected SnapshotByName: %v", snap)
	}
	r2 := NewRecordVal(2, true)
	r2.CopyFieldsFrom(r1)
	if v, ok := r2.GetField(token.NoString, "a"); !ok || v.(IntVal).V != 11 {
		t.Fatalf("expected copied field a==11, got (%v, %v)", v, ok)
	}
	if _, ok := r2.GetField(symC, "c"); ok {
		t.Fatalf("expected missing field c lookup to fail")
	}

	// 5. Value.isValue marker and String() coverage
	vals := []Value{
		Unit,
		BoolVal{V: true},
		IntVal{V: 5},
		FloatVal{V: 1.5},
		StringVal{V: "s"},
		TupleVal{Elems: []Value{IntVal{V: 1}}},
		&ArrayVal{Elems: []Value{IntVal{V: 2}}},
		SliceToList([]Value{IntVal{V: 3}}),
		r1,
		ADTVal{Tag: symA, TagName: "A", Payload: IntVal{V: 4}},
		clos,
		&BuiltinVal{Name: "b"},
		&RefCell{Val: IntVal{V: 6}},
		&NativeVal{Kind: "N", Payload: 1},
		&DisposableVal{Inner: Unit},
		d,
		NewStringBuilderVal(16),
		ch,
	}
	for _, v := range vals {
		v.isValue()
		_ = v.String()
	}

	// 6. VM RefreshProgram with nil Prog and CloneForWorker preserving Args
	vm := NewVM(nil)
	vm.Args = []string{"x", "y"}
	vm.RefreshProgram()
	child := vm.CloneForWorker()
	if len(child.Args) != 2 || child.Args[0] != "x" {
		t.Fatalf("expected CloneForWorker to preserve Args, got %v", child.Args)
	}

	// 7. Direct EvalBinaryPrim coverage across all ops, types, and error paths
	binCases := []struct {
		op      uint16
		a, b    Value
		wantErr bool
	}{
		{ir.PrimAdd, IntVal{V: 2}, IntVal{V: 3}, false},
		{ir.PrimAdd, FloatVal{V: 1.5}, FloatVal{V: 2.5}, false},
		{ir.PrimAdd, StringVal{V: "a"}, StringVal{V: "b"}, false},
		{ir.PrimAdd, IntVal{V: 1}, StringVal{V: "b"}, true},
		{ir.PrimSub, IntVal{V: 5}, IntVal{V: 3}, false},
		{ir.PrimSub, FloatVal{V: 5.0}, FloatVal{V: 2.5}, false},
		{ir.PrimSub, StringVal{V: "a"}, StringVal{V: "b"}, true},
		{ir.PrimMul, IntVal{V: 4}, IntVal{V: 3}, false},
		{ir.PrimMul, FloatVal{V: 2.0}, FloatVal{V: 3.5}, false},
		{ir.PrimMul, BoolVal{V: true}, BoolVal{V: false}, true},
		{ir.PrimDiv, IntVal{V: 10}, IntVal{V: 2}, false},
		{ir.PrimDiv, IntVal{V: 10}, IntVal{V: 0}, true},
		{ir.PrimDiv, FloatVal{V: 10.0}, FloatVal{V: 2.0}, false},
		{ir.PrimDiv, FloatVal{V: 10.0}, FloatVal{V: 0.0}, false},
		{ir.PrimDiv, StringVal{V: "a"}, StringVal{V: "b"}, true},
		{ir.PrimMod, IntVal{V: 10}, IntVal{V: 3}, false},
		{ir.PrimMod, IntVal{V: 10}, IntVal{V: 0}, true},
		{ir.PrimMod, FloatVal{V: 1.0}, FloatVal{V: 2.0}, true},
		{ir.PrimEq, IntVal{V: 1}, IntVal{V: 1}, false},
		{ir.PrimNeq, IntVal{V: 1}, IntVal{V: 2}, false},
		{ir.PrimLt, IntVal{V: 1}, IntVal{V: 2}, false},
		{ir.PrimLt, FloatVal{V: 1.0}, FloatVal{V: 2.0}, false},
		{ir.PrimLt, StringVal{V: "a"}, StringVal{V: "b"}, false},
		{ir.PrimLe, IntVal{V: 2}, IntVal{V: 2}, false},
		{ir.PrimLe, FloatVal{V: 2.0}, FloatVal{V: 2.0}, false},
		{ir.PrimLe, StringVal{V: "a"}, StringVal{V: "a"}, false},
		{ir.PrimGt, IntVal{V: 3}, IntVal{V: 2}, false},
		{ir.PrimGt, FloatVal{V: 3.0}, FloatVal{V: 2.0}, false},
		{ir.PrimGt, StringVal{V: "b"}, StringVal{V: "a"}, false},
		{ir.PrimGe, IntVal{V: 3}, IntVal{V: 3}, false},
		{ir.PrimGe, FloatVal{V: 3.0}, FloatVal{V: 3.0}, false},
		{ir.PrimGe, StringVal{V: "b"}, StringVal{V: "b"}, false},
		{ir.PrimAnd, BoolVal{V: true}, BoolVal{V: false}, false},
		{ir.PrimOr, BoolVal{V: false}, BoolVal{V: true}, false},
		{ir.PrimCons, IntVal{V: 1}, EmptyList, false},
		{ir.PrimCons, IntVal{V: 1}, IntVal{V: 2}, false},
		{ir.PrimAppend, StringVal{V: "hi"}, StringVal{V: "!"}, false},
		{ir.PrimAppend, SliceToList([]Value{IntVal{V: 1}}), SliceToList([]Value{IntVal{V: 2}}), false},
		{ir.PrimAppend, IntVal{V: 1}, IntVal{V: 2}, false},
		{ir.PrimRange, IntVal{V: 1}, IntVal{V: 3}, false},
		{ir.PrimRange, IntVal{V: 3}, IntVal{V: 1}, false},
		{ir.PrimRange, StringVal{V: "a"}, StringVal{V: "b"}, true},
	}
	for _, tc := range binCases {
		_, err := EvalBinaryPrim(tc.op, 0, tc.a, tc.b)
		if (err != nil) != tc.wantErr {
			t.Fatalf("EvalBinaryPrim(%d, %v, %v): err=%v wantErr=%v", tc.op, tc.a, tc.b, err, tc.wantErr)
		}
	}

	// 8. FormatInterpolatedValue across all format specifiers
	fmtSpecs := []struct {
		val  Value
		spec string
	}{
		{IntVal{V: 42}, ""},
		{IntVal{V: 42}, "d"},
		{IntVal{V: 255}, "x"},
		{IntVal{V: 255}, "X"},
		{IntVal{V: 42}, "0000"},
		{IntVal{V: 42}, "0.00"},
		{IntVal{V: 42}, "f"},
		{IntVal{V: 42}, ".2f"},
		{IntVal{V: 42}, "%04d"},
		{FloatVal{V: 3.14159}, "0.00"},
		{FloatVal{V: 3.14159}, "f"},
		{FloatVal{V: 3.14159}, ".2f"},
		{FloatVal{V: 3.14159}, "e"},
		{FloatVal{V: 3.14159}, "g"},
		{FloatVal{V: 3.14159}, "%.3f"},
		{StringVal{V: "hi"}, "%s"},
		{BoolVal{V: true}, "%t"},
		{IntVal{V: 5}, "b"},
		{IntVal{V: 8}, "o"},
	}
	for _, fc := range fmtSpecs {
		if s := FormatInterpolatedValue(fc.val, fc.spec); s == "" {
			t.Fatalf("FormatInterpolatedValue(%v, %q) returned empty", fc.val, fc.spec)
		}
	}

	// 9. ApplyN over-application, under-application, closures, and non-callable error
	prog := ir.NewProgram(16, st)
	vm2 := NewVM(prog)
	retFn := &BuiltinVal{
		Name:  "mkAdd",
		Arity: 1,
		Fn: func(_ *VM, a []Value) (Value, error) {
			x := a[0].(IntVal).V
			return &BuiltinVal{
				Name:  "addX",
				Arity: 1,
				Fn: func(_ *VM, b []Value) (Value, error) {
					return IntVal{V: x + b[0].(IntVal).V}, nil
				},
			}, nil
		},
	}
	resOver, err := vm2.ApplyN(retFn, []Value{IntVal{V: 10}, IntVal{V: 32}})
	if err != nil || resOver.(IntVal).V != 42 {
		t.Fatalf("ApplyN over-application failed: (%v, %v)", resOver, err)
	}
	if _, err := vm2.ApplyN(IntVal{V: 1}, []Value{IntVal{V: 2}}); err == nil {
		t.Fatalf("expected ApplyN on non-callable to fail")
	}
	if _, err := vm2.Apply2(IntVal{V: 1}, IntVal{V: 2}, IntVal{V: 3}); err == nil {
		t.Fatalf("expected Apply2 on non-callable to fail")
	}
	resZero, err := vm2.ApplyN(retFn, nil)
	if err != nil || resZero != retFn {
		t.Fatalf("ApplyN with 0 args should return fn unchanged")
	}

	// 10. Direct evalPrim, evalLoad, evalStore error & edge paths
	runIR := func(build func(p *ir.Program) ir.InstrID) (Value, error) {
		p := ir.NewProgram(32, token.NewStringTable(256, 32))
		p.Root = build(p)
		v := NewVM(p)
		return v.Run()
	}
	errBuilders := []struct {
		name  string
		build func(p *ir.Program) ir.InstrID
	}{
		{"neg_string", func(p *ir.Program) ir.InstrID {
			s := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstString, Data: uint64(p.Strings.InternString("x"))})
			return p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimNeg, Arg0: uint32(s)})
		}},
		{"not_int", func(p *ir.Program) ir.InstrID {
			i := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
			return p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimNot, Arg0: uint32(i)})
		}},
		{"load_tuple_oob", func(p *ir.Program) ir.InstrID {
			i := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
			st, cnt := p.AddExtra([]ir.InstrID{i})
			tup := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocTuple, Arg0: st, Arg1: cnt})
			return p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadTupleElem, Arg0: uint32(tup), Arg1: 5})
		}},
		{"load_record_non_record", func(p *ir.Program) ir.InstrID {
			i := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
			return p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadRecordField, Arg0: uint32(i), Data: uint64(p.Strings.InternString("f"))})
		}},
		{"load_record_missing_field", func(p *ir.Program) ir.InstrID {
			rec := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocRecord})
			return p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadRecordField, Arg0: uint32(rec), Data: uint64(p.Strings.InternString("nope"))})
		}},
		{"store_record_non_record", func(p *ir.Program) ir.InstrID {
			i := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
			return p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreRecordField, Arg0: uint32(i), Arg1: uint32(i), Data: uint64(p.Strings.InternString("f"))})
		}},
		{"store_record_missing_field", func(p *ir.Program) ir.InstrID {
			rec := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocRecord})
			i := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
			return p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreRecordField, Arg0: uint32(rec), Arg1: uint32(i), Data: uint64(p.Strings.InternString("nope"))})
		}},
		{"store_array_oob", func(p *ir.Program) ir.InstrID {
			i := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
			st, cnt := p.AddExtra([]ir.InstrID{i})
			arr := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocArray, Arg0: st, Arg1: cnt})
			idx := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 9})
			return p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreArrayElem, Arg0: uint32(arr), Arg1: uint32(i), Aux: uint32(idx)})
		}},
		{"store_array_bad_type", func(p *ir.Program) ir.InstrID {
			i := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
			return p.Emit(ir.IRInstr{Kind: ir.IRStore, SubOp: ir.StoreArrayElem, Arg0: uint32(i), Arg1: uint32(i), Aux: uint32(i)})
		}},
		{"load_list_head_empty", func(p *ir.Program) ir.InstrID {
			empty := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocList})
			return p.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadListHead, Arg0: uint32(empty)})
		}},
	}
	for _, eb := range errBuilders {
		if _, err := runIR(eb.build); err == nil {
			t.Fatalf("%s: expected runtime error, got nil", eb.name)
		}
	}
	// Verify float negation and TryFinally error propagation
	if v, err := runIR(func(p *ir.Program) ir.InstrID {
		f := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstFloat, Data: math.Float64bits(2.5)})
		return p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimNeg, Arg0: uint32(f)})
	}); err != nil || v.(FloatVal).V != -2.5 {
		t.Fatalf("expected -2.5 from PrimNeg float, got (%v, %v)", v, err)
	}

	// Cover PrimForIn over ArrayVal, PrimForTo/PrimForIn/PrimWhile body errors and step limits
	loopSrcs := []struct {
		src      string
		maxSteps int64
		wantErr  bool
	}{
		{`let mutable s = 0` + "\n" + `for x in [| 1; 2; 3 |] do s <- s + x` + "\n" + `s`, 0, false},
		{`for x in [| 1; 2 |] do failwith "boom"`, 0, true},
		{`for x in [1; 2] do failwith "boom"`, 0, true},
		{`for i = 1 to 5 do failwith "boom"`, 0, true},
		{`for i = 5 downto 1 do failwith "boom"`, 0, true},
		{`while true do failwith "boom"`, 0, true},
		{`for i = 1 to 100 do ()`, 10, true},
		{`for i = 100 downto 1 do ()`, 10, true},
		{`for x in [1; 2; 3; 4; 5; 6; 7; 8; 9; 10] do ()`, 10, true},
		{`for x in [| 1; 2; 3; 4; 5; 6; 7; 8; 9; 10 |] do ()`, 10, true},
	}
	for _, lc := range loopSrcs {
		lp, lroot, err := parser.ParseSource([]byte(lc.src), nil)
		if err != nil {
			t.Fatalf("parse loop src failed: %v", err)
		}
		lchk := types.NewChecker(lp.Arena, nil)
		if _, err := lchk.Infer(lroot); err != nil {
			t.Fatalf("infer loop src failed: %v", err)
		}
		lprog := ir.Lower(lp.Arena, lchk.Types, lroot)
		lvm := NewVM(lprog)
		if lc.maxSteps > 0 {
			lvm.SetStepLimit(lc.maxSteps)
		}
		_, err = lvm.Run()
		if (err != nil) != lc.wantErr {
			t.Fatalf("loop %q: err=%v wantErr=%v", lc.src, err, lc.wantErr)
		}
	}

	// Direct-IR PrimForTo over non-Range ListVal and ArrayVal (success, body error, step limit)
	for _, isArr := range []bool{false, true} {
		for _, mode := range []string{"ok", "err", "limit"} {
			p := ir.NewProgram(16, token.NewStringTable(256, 32))
			i1 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
			i2 := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 2})
			st, cnt := p.AddExtra([]ir.InstrID{i1, i2})
			sub := ir.AllocList
			if isArr {
				sub = ir.AllocArray
			}
			coll := p.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: sub, Arg0: st, Arg1: cnt})
			var body ir.InstrID
			if mode == "err" {
				z := p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 0})
				body = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimDiv, Arg0: uint32(i1), Arg1: uint32(z)})
			} else {
				body = p.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstUnit})
			}
			xSym := p.Strings.InternString("x")
			p.Root = p.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimForTo, Arg0: uint32(coll), Arg1: uint32(body), Data: uint64(xSym)})
			vm := NewVM(p)
			if mode == "limit" {
				vm.SetStepLimit(3)
			}
			_, err := vm.Run()
			wantErr := mode != "ok"
			if (err != nil) != wantErr {
				t.Fatalf("PrimForTo non-range (isArr=%v mode=%s): err=%v wantErr=%v", isArr, mode, err, wantErr)
			}
		}
	}

	// Cover Apply / Apply2 / ApplyN for Arity > 4, partial, empty, and over-saturated paths
	sum5 := &BuiltinVal{
		Name:  "sum5",
		Arity: 5,
		Fn: func(_ *VM, args []Value) (Value, error) {
			var s int64
			for _, a := range args {
				s += Deref(a).(IntVal).V
			}
			return IntVal{V: s}, nil
		},
	}
	makeAdder5 := &BuiltinVal{
		Name:  "makeAdder5",
		Arity: 5,
		Fn: func(_ *VM, args []Value) (Value, error) {
			var s int64
			for _, a := range args {
				s += Deref(a).(IntVal).V
			}
			return &BuiltinVal{
				Name:  "add1",
				Arity: 1,
				Fn: func(_ *VM, a2 []Value) (Value, error) {
					return IntVal{V: s + Deref(a2[0]).(IntVal).V}, nil
				},
			}, nil
		},
	}
	makeAdder2 := &BuiltinVal{
		Name:  "makeAdder2",
		Arity: 2,
		Fn: func(_ *VM, args []Value) (Value, error) {
			s := Deref(args[0]).(IntVal).V + Deref(args[1]).(IntVal).V
			return &BuiltinVal{
				Name:  "add1",
				Arity: 1,
				Fn: func(_ *VM, a2 []Value) (Value, error) {
					return IntVal{V: s + Deref(a2[0]).(IntVal).V}, nil
				},
			}, nil
		},
	}
	avm := NewVM(ir.NewProgram(4, token.NewStringTable(64, 16)))
	// Apply 5 times (hits total == 5 > 4)
	cur := Value(sum5)
	for i := int64(1); i <= 5; i++ {
		var err error
		cur, err = avm.Apply(cur, IntVal{V: i})
		if err != nil {
			t.Fatalf("Apply step %d failed: %v", i, err)
		}
	}
	if cur.(IntVal).V != 15 {
		t.Fatalf("expected 15, got %v", cur)
	}
	// Apply2 partial (2 < 5), then Apply2 (4 < 5), then Apply (5)
	p2, err := avm.Apply2(sum5, IntVal{V: 1}, IntVal{V: 2})
	if err != nil {
		t.Fatalf("Apply2 partial failed: %v", err)
	}
	p3, err := avm.Apply(p2, IntVal{V: 3})
	if err != nil {
		t.Fatalf("Apply 3rd failed: %v", err)
	}
	s5, err := avm.Apply2(p3, IntVal{V: 4}, IntVal{V: 5})
	if err != nil || s5.(IntVal).V != 15 {
		t.Fatalf("Apply2 saturated >4 failed: %v %v", s5, err)
	}
	// ApplyN empty, partial, exact >4, over-saturated <=4, over-saturated >4
	if v, err := avm.ApplyN(sum5, nil); err != nil || v != sum5 {
		t.Fatalf("ApplyN empty failed: %v %v", v, err)
	}
	if v, err := avm.ApplyN(sum5, []Value{IntVal{V: 1}, IntVal{V: 2}, IntVal{V: 3}, IntVal{V: 4}, IntVal{V: 5}}); err != nil || v.(IntVal).V != 15 {
		t.Fatalf("ApplyN exact >4 failed: %v %v", v, err)
	}
	if v, err := avm.ApplyN(makeAdder2, []Value{IntVal{V: 1}, IntVal{V: 2}, IntVal{V: 3}}); err != nil || v.(IntVal).V != 6 {
		t.Fatalf("ApplyN over-saturated <=4 failed: %v %v", v, err)
	}
	if v, err := avm.ApplyN(makeAdder5, []Value{IntVal{V: 1}, IntVal{V: 2}, IntVal{V: 3}, IntVal{V: 4}, IntVal{V: 5}, IntVal{V: 6}}); err != nil || v.(IntVal).V != 21 {
		t.Fatalf("ApplyN over-saturated >4 failed: %v %v", v, err)
	}
}

func TestStringBuilderValUTF8RuneLen(t *testing.T) {
	t.Parallel()
	sb := NewStringBuilderVal(0)
	if sb.Len() != 0 || sb.RuneLen() != 0 {
		t.Fatalf("expected empty builder len=0 runeLen=0, got %d/%d", sb.Len(), sb.RuneLen())
	}

	s1 := "héllo 🌍"
	sb.Append(s1)
	if sb.Len() != len(s1) {
		t.Fatalf("expected byte Len()=%d, got %d", len(s1), sb.Len())
	}
	if sb.RuneLen() != utf8.RuneCountInString(s1) || sb.RuneLen() != 7 {
		t.Fatalf("expected RuneLen()=7, got %d", sb.RuneLen())
	}

	s2 := "日本語"
	sb.AppendLine(s2)
	wantStr := s1 + s2 + "\n"
	if sb.ToString() != wantStr {
		t.Fatalf("expected %q, got %q", wantStr, sb.ToString())
	}
	if sb.Len() != len(wantStr) {
		t.Fatalf("expected byte Len()=%d, got %d", len(wantStr), sb.Len())
	}
	if sb.RuneLen() != utf8.RuneCountInString(wantStr) || sb.RuneLen() != 11 {
		t.Fatalf("expected RuneLen()=11, got %d", sb.RuneLen())
	}

	sb.Clear()
	if sb.Len() != 0 || sb.RuneLen() != 0 || sb.ToString() != "" {
		t.Fatalf("expected Clear() to reset Len/RuneLen/ToString, got %d/%d/%q", sb.Len(), sb.RuneLen(), sb.ToString())
	}

	// Concurrent multi-byte UTF-8 appends maintain exact byte and rune counts.
	const workers = 4
	const iters = 50
	const chunk = "é🌍"
	var wg sync.WaitGroup
	for g := 0; g < workers; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				sb.Append(chunk)
				sb.AppendLine("α")
			}
		}()
	}
	wg.Wait()
	wantBytes := workers * iters * (len(chunk) + len("α") + 1)
	wantRunes := workers * iters * (utf8.RuneCountInString(chunk) + 2)
	if sb.Len() != wantBytes || sb.RuneLen() != wantRunes {
		t.Fatalf("concurrent UTF-8 counts mismatch: got bytes=%d runes=%d, want bytes=%d runes=%d",
			sb.Len(), sb.RuneLen(), wantBytes, wantRunes)
	}
}

func TestExtractSwitchTagNoInternLeakAndEmptyString(t *testing.T) {
	st := token.NewStringTable(256, 32)
	fooID := st.InternString("foo")
	beforeLen := st.Len()

	if tag := ExtractSwitchTag(StringVal{V: "foo"}, st); tag != uint32(fooID) {
		t.Fatalf("expected tag %d for interned \"foo\", got %d", fooID, tag)
	}
	if tag := ExtractSwitchTag(StringVal{V: ""}, st); tag != 0 {
		t.Fatalf("expected tag 0 for empty string, got %d", tag)
	}
	unmatchedTag := ExtractSwitchTag(StringVal{V: "never_interned_runtime_value"}, st)
	if unmatchedTag == 0 || unmatchedTag == uint32(fooID) {
		t.Fatalf("unmatched string tag %d must not collide with empty string (0) or known tag (%d)", unmatchedTag, fooID)
	}
	if st.Len() != beforeLen {
		t.Fatalf("ExtractSwitchTag leaked string into StringTable: len %d -> %d", beforeLen, st.Len())
	}

	// Verify FML string match distinguishes "", "foo", and unmatched dynamic strings without leaking StringIDs.
	src := `
let classify s =
    match s with
    | "" -> 1
    | "foo" -> 2
    | _ -> 3
let dynamic = "unmatched_" + "dynamic_value"
(classify "", classify "foo", classify dynamic)
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := NewVM(prog)
	lenBeforeRun := prog.Strings.Len()
	res, err := vm.Run()
	if err != nil {
		t.Fatalf("vm.Run failed: %v", err)
	}
	if res.String() != "(1, 2, 3)" {
		t.Fatalf("expected (1, 2, 3), got %s", res.String())
	}
	if prog.Strings.Len() != lenBeforeRun {
		t.Fatalf("string match mutated StringTable: len %d -> %d", lenBeforeRun, prog.Strings.Len())
	}
}

func TestConcurrentStringSwitchAndExceptions(t *testing.T) {
	src := `
let runCase s =
    let matched =
        match s with
        | "" -> 10
        | "ok" -> 20
        | _ -> 30
    let caught =
        try
            failwith s
        with
        | Failure msg -> if msg == s then 1 else 0
    matched + caught
runCase
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	baseVM := NewVM(prog)
	fnVal, err := baseVM.Run()
	if err != nil {
		t.Fatalf("vm.Run failed: %v", err)
	}

	const workers = 8
	const iters = 100
	var wg sync.WaitGroup
	wg.Add(workers)
	for g := 0; g < workers; g++ {
		wVM := baseVM.CloneForWorker()
		go func(gid int) {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				var s string
				var want int64
				switch i % 3 {
				case 0:
					s = ""
					want = 11
				case 1:
					s = "ok"
					want = 21
				default:
					s = "dyn_" + string(rune('a'+gid)) + "_" + string(rune('0'+i%10))
					want = 31
				}
				out, err := wVM.Apply(fnVal, StringVal{V: s})
				if err != nil {
					t.Errorf("worker %d apply failed: %v", gid, err)
					return
				}
				if iv, ok := Deref(out).(IntVal); !ok || iv.V != want {
					t.Errorf("worker %d input %q: got %v, want %d", gid, s, out, want)
					return
				}
			}
		}(g)
	}
	wg.Wait()
}
