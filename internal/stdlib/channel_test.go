package stdlib

import (
	"context"
	"errors"
	"sync"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/token"
	"fml/internal/types"
)

func TestChannelBasicSendReceiveAndClose(t *testing.T) {
	t.Parallel()
	src := `
let ch = Chan.create 2
let capVal = Chan.cap ch
let s1 = Chan.trySend ch 10
let s2 = Chan.trySend ch 20
let s3 = Chan.trySend ch 30 // buffer full -> false
let lenVal = Chan.len ch

let r1 = Chan.receive ch
let r2 =
    match Chan.tryReceive ch with
    | Some v -> v
    | None -> -1
let rEmpty =
    match Chan.tryReceive ch with
    | Some _ -> 1
    | None -> 0

Chan.close ch
Chan.close ch // double-close must be idempotent and safe
let closedFlag = Chan.isClosed ch

let sendClosedCaught =
    try
        Chan.send ch 99
        0
    with
    | Failure _ -> 1

let recvClosedCaught =
    try
        ignore (Chan.receive ch)
        0
    with
    | Failure _ -> 1

let optClosed =
    match Chan.receiveOption ch with
    | Some _ -> 0
    | None -> 1

if s1 && s2 && (not s3) && closedFlag && (rEmpty == 0) then
    capVal + lenVal + r1 + r2 + sendClosedCaught + recvClosedCaught + optClosed
else
    0
`
	res := runWithAllStdlib(t, src)
	// capVal(2) + lenVal(2) + r1(10) + r2(20) + 1 + 1 + 1 = 37
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 37 {
		t.Fatalf("expected 37 from basic Chan operations, got %v", res)
	}
}

func TestChannelSelectMultiplexing(t *testing.T) {
	t.Parallel()
	src := `
let jobs = Chan.create 4
let results = Chan.create 4
let neverReady = Chan.create 1

// Background worker reading jobs and sending doubled results
Async.Start (async {
    let rec loop () =
        match Chan.receiveOption jobs with
        | Some n ->
            Chan.send results (n * 2)
            loop ()
        | None ->
            Chan.close results
    loop ()
})

// 1. onSend via select
let sendStatus =
    Chan.select [
        Chan.onSend jobs 21 (fn () -> "sent");
        Chan.onTimeout 1000 (fn () -> "timeout")
    ]

// 2. onReceive via select
let recvVal =
    Chan.select [
        Chan.onReceive results (fn r -> r);
        Chan.onTimeout 1000 (fn () -> -1)
    ]

// 3. onTimeout fires when no channel is ready
let timedOut =
    Chan.select [
        Chan.onReceive neverReady (fn _ -> "unexpected");
        Chan.onTimeout 20 (fn () -> "timed-out")
    ]

// 4. onDefault fires immediately when non-blocking
let defVal =
    Chan.select [
        Chan.onReceive neverReady (fn _ -> "unexpected");
        Chan.onDefault (fn () -> "default-hit")
    ]

// 5. Close jobs -> worker closes results -> onReceiveOption observes None
Chan.close jobs
let closedRes =
    Chan.select [
        Chan.onReceiveOption results (fn opt ->
            match opt with
            | Some _ -> "still-open"
            | None -> "closed-clean");
        Chan.onTimeout 1000 (fn () -> "timeout")
    ]

$"{sendStatus}|{recvVal}|{timedOut}|{defVal}|{closedRes}"
`
	res := runWithAllStdlib(t, src)
	want := "sent|42|timed-out|default-hit|closed-clean"
	if sv, ok := res.(runtime.StringVal); !ok || sv.V != want {
		t.Fatalf("expected %q, got %v", want, res)
	}
}

func TestChannelSelectErrorGuards(t *testing.T) {
	t.Parallel()
	// Empty case list must fail cleanly (not deadlock)
	emptySrc := `
try
    Chan.select []
    "no-err"
with
| Failure _ -> "caught-empty"
`
	if res := runWithAllStdlib(t, emptySrc); res.String() != "caught-empty" {
		t.Fatalf("expected caught-empty, got %v", res)
	}

	// Multiple onDefault cases must fail cleanly (not panic inside reflect.Select)
	dupDefaultSrc := `
try
    Chan.select [
        Chan.onDefault (fn () -> 1);
        Chan.onDefault (fn () -> 2)
    ]
with
| Failure _ -> 99
`
	if res := runWithAllStdlib(t, dupDefaultSrc); !runtime.ValuesEqual(res, runtime.IntVal{V: 99}) {
		t.Fatalf("expected 99 for duplicate onDefault error, got %v", res)
	}
}

func TestChannelContextCancellation(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name string
		src  string
	}{
		{
			name: "blocked receive",
			src:  "let ch = Chan.create 0\nChan.receive ch\n",
		},
		{
			name: "blocked send",
			src:  "let ch = Chan.create 0\nChan.send ch 1\n",
		},
		{
			name: "blocked select",
			src:  "let ch = Chan.create 0\nChan.select [Chan.onReceive ch (fn x -> x); Chan.onTimeout 5000 (fn () -> 0)]\n",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := types.NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("type error: %v", err)
			}
			prog := ir.Lower(p.Arena, chk.Types, root)
			vm := runtime.NewVM(prog)
			RegisterAll(vm)
			cancel := vm.SetTimeout(30 * time.Millisecond)
			defer cancel()

			start := time.Now()
			_, err = vm.Run()
			if !errors.Is(err, runtime.ErrExecutionCancelled) {
				t.Fatalf("expected ErrExecutionCancelled, got %v", err)
			}
			if elapsed := time.Since(start); elapsed > 2*time.Second {
				t.Fatalf("cancellation took too long: %v", elapsed)
			}
		})
	}
}

func TestChannelHighConcurrencyStress(t *testing.T) {
	t.Parallel()
	// Fan-out / fan-in worker pool across 4 producers, 4 workers, and a multiplexing
	// collector accumulating into shared thread-safe Dict and StringBuilder.
	src := `
let jobs = Chan.create 16
let outA = Chan.create 16
let outB = Chan.create 16
let counts = Dict.create 16
let log = StringBuilder.create ()

// 4 worker goroutines reading from jobs and routing evens to outA, odds to outB
let startWorker () =
    Async.Start (async {
        let rec loop () =
            match Chan.receiveOption jobs with
            | Some n ->
                if n % 2 == 0 then Chan.send outA n
                else Chan.send outB n
                loop ()
            | None -> ()
        loop ()
    })

startWorker ()
startWorker ()
startWorker ()
startWorker ()

// 4 concurrent producers sending 1..25 each (total 100 items, sum = 4 * 325 = 1300)
let producer pid = async {
    let mutable i = 1
    while i <= 25 do
        Chan.send jobs i
        i <- i + 1
    return pid
}

Async.Start (async {
    ignore (Async.RunSynchronously (Async.Parallel [producer 1; producer 2; producer 3; producer 4]))
    Chan.close jobs
})

// Multiplex outA and outB for all 100 processed results
let mutable received = 0
let mutable total = 0
while received < 100 do
    let v =
        Chan.select [
            Chan.onReceive outA (fn x -> x);
            Chan.onReceive outB (fn x -> x);
            Chan.onTimeout 5000 (fn () -> -100000)
        ]
    total <- total + v
    let prev = Dict.tryFind counts v |> Option.defaultValue 0
    Dict.add counts v (prev + 1)
    StringBuilder.append log "."
    received <- received + 1

if (Dict.count counts == 25) && (Dict.get counts 1 == 4) && (Dict.get counts 25 == 4) && (StringBuilder.length log == 100) then
    total
else
    -1
`
	res := runWithAllStdlib(t, src)
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 1300 {
		t.Fatalf("expected 1300 from concurrent producer-worker-select stress test, got %v", res)
	}
}

func TestM5F11ChannelSelectFastPathsAndFallback(t *testing.T) {
	t.Parallel()

	t.Run("FastPathsRecvSendTimeoutDefaultClosedAndFallback", func(t *testing.T) {
		src := `
let c1 = Chan.create 2
let c2 = Chan.create 2
let c3 = Chan.create 2
let closedCh = Chan.create 1
Chan.close closedCh

// 1. 1-recv + default (empty -> default, then ready -> recv)
let rDef = Chan.select [Chan.onReceive c1 (fn x -> x); Chan.onDefault (fn () -> -1)]
Chan.send c1 10
let rHit = Chan.select [Chan.onReceive c1 (fn x -> x); Chan.onDefault (fn () -> -1)]

// 2. 2-recv + 0ms timeout (immediate timeout when both empty)
let rImmTo = Chan.select [Chan.onReceive c1 (fn x -> x); Chan.onReceive c2 (fn x -> x); Chan.onTimeout 0 (fn () -> 77)]

// 3. 1-send + default (ready -> sent, full -> default, closed -> default)
let sReady = Chan.select [Chan.onSend c2 20 (fn () -> 1); Chan.onDefault (fn () -> 0)]
Chan.send c2 21 // c2 now full (cap 2)
let sFull = Chan.select [Chan.onSend c2 22 (fn () -> 1); Chan.onDefault (fn () -> 2)]
let sClosedDef = Chan.select [Chan.onSend closedCh 99 (fn () -> 1); Chan.onDefault (fn () -> 3)]
let sClosedTo = Chan.select [Chan.onSend closedCh 99 (fn () -> 1); Chan.onTimeout 0 (fn () -> 4)]
let sClosedErr =
    try
        Chan.select [Chan.onSend closedCh 99 (fn () -> 1)]
    with
    | Failure _ -> 5

// 4. 3-recv fallback path (>2 receives -> hoisted reflect.Select)
Chan.send c3 30
let fbRecv = Chan.select [
    Chan.onReceive c1 (fn x -> x);
    Chan.onReceive c2 (fn x -> x);
    Chan.onReceive c3 (fn x -> x)
]
// Drain remaining two from c2 (or c3)
let fbRecv2 = Chan.select [
    Chan.onReceive c1 (fn x -> x);
    Chan.onReceive c2 (fn x -> x);
    Chan.onReceive c3 (fn x -> x)
]
let fbRecv3 = Chan.select [
    Chan.onReceive c1 (fn x -> x);
    Chan.onReceive c2 (fn x -> x);
    Chan.onReceive c3 (fn x -> x)
]

// 5. Mixed send + recv fallback path
let mixedRes = Chan.select [
    Chan.onSend c1 55 (fn () -> 100);
    Chan.onReceive c3 (fn _ -> 0)
]
let mixedGot = Chan.receive c1

// 6. Closed onReceive in fast path returns error
let rClosedErr =
    try
        Chan.select [Chan.onReceive closedCh (fn x -> x)]
    with
    | Failure _ -> 6

(rDef, rHit, rImmTo, sReady, sFull, sClosedDef, sClosedTo, sClosedErr, fbRecv + fbRecv2 + fbRecv3, mixedRes, mixedGot, rClosedErr)
`
		res := runWithAllStdlib(t, src)
		want := "(-1, 10, 77, 1, 2, 3, 4, 5, 71, 100, 55, 6)"
		if res.String() != want {
			t.Fatalf("got %s, want %s", res.String(), want)
		}
	})

	t.Run("ConcurrentCloseDuringSingleSendFastPath", func(t *testing.T) {
		prog := ir.NewProgram(8, token.NewStringTable(128, 32))
		vm := runtime.NewVM(prog)
		RegisterAll(vm)
		chanSelect := vm.Globals[prog.Strings.InternString("Chan.select")].(*runtime.BuiltinVal)
		chanOnSend := vm.Globals[prog.Strings.InternString("Chan.onSend")].(*runtime.BuiltinVal)
		chanOnTimeout := vm.Globals[prog.Strings.InternString("Chan.onTimeout")].(*runtime.BuiltinVal)

		ch := runtime.NewChanVal(0) // unbuffered, send will block until close
		okFn := &runtime.BuiltinVal{Name: "ok", Arity: 1, Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.StringVal{V: "sent"}, nil
		}}
		toFn := &runtime.BuiltinVal{Name: "to", Arity: 1, Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.StringVal{V: "timeout"}, nil
		}}
		sc1, _ := chanOnSend.Fn(vm, []runtime.Value{ch, runtime.IntVal{V: 1}, okFn})
		sc2, _ := chanOnTimeout.Fn(vm, []runtime.Value{runtime.IntVal{V: 20}, toFn})
		cases := runtime.SliceToList([]runtime.Value{sc1, sc2})

		var wg sync.WaitGroup
		wg.Add(1)
		go func() {
			defer wg.Done()
			time.Sleep(5 * time.Millisecond)
			ch.Close()
		}()
		res, err := chanSelect.Fn(vm, []runtime.Value{cases})
		wg.Wait()
		if err != nil || res.String() != "timeout" {
			t.Fatalf("expected timeout after concurrent send close, got (%v, %v)", res, err)
		}
	})

	t.Run("SendFastPathCtxCancel", func(t *testing.T) {
		prog := ir.NewProgram(8, token.NewStringTable(128, 32))
		vm := runtime.NewVM(prog)
		ctx, cancel := context.WithTimeout(context.Background(), 20*time.Millisecond)
		defer cancel()
		vm.SetContext(ctx)
		RegisterAll(vm)
		chanSelect := vm.Globals[prog.Strings.InternString("Chan.select")].(*runtime.BuiltinVal)
		chanOnSend := vm.Globals[prog.Strings.InternString("Chan.onSend")].(*runtime.BuiltinVal)

		ch := runtime.NewChanVal(0)
		okFn := &runtime.BuiltinVal{Name: "ok", Arity: 1, Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.Unit, nil
		}}
		sc, _ := chanOnSend.Fn(vm, []runtime.Value{ch, runtime.IntVal{V: 1}, okFn})
		if _, err := chanSelect.Fn(vm, []runtime.Value{runtime.SliceToList([]runtime.Value{sc})}); !errors.Is(err, runtime.ErrExecutionCancelled) {
			t.Fatalf("expected ErrExecutionCancelled, got %v", err)
		}
	})
}

func BenchmarkM5F11ChanSelectRecvDefault(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(128, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	chanSelect := vm.Globals[prog.Strings.InternString("Chan.select")].(*runtime.BuiltinVal)
	chanOnRecv := vm.Globals[prog.Strings.InternString("Chan.onReceive")].(*runtime.BuiltinVal)
	chanOnDef := vm.Globals[prog.Strings.InternString("Chan.onDefault")].(*runtime.BuiltinVal)

	ch := runtime.NewChanVal(1)
	idFn := &runtime.BuiltinVal{Name: "id", Arity: 1, Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) { return args[0], nil }}
	defFn := &runtime.BuiltinVal{Name: "def", Arity: 1, Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) { return runtime.IntVal{V: 0}, nil }}
	sc1, _ := chanOnRecv.Fn(vm, []runtime.Value{ch, idFn})
	sc2, _ := chanOnDef.Fn(vm, []runtime.Value{defFn})
	caseList := runtime.SliceToList([]runtime.Value{sc1, sc2})
	callArgs := []runtime.Value{caseList}
	var payload runtime.Value = runtime.IntVal{V: 42}

	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		ch.Ch <- payload
		if _, err := chanSelect.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F11ChanSelectTwoRecvDefault(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(128, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	chanSelect := vm.Globals[prog.Strings.InternString("Chan.select")].(*runtime.BuiltinVal)
	chanOnRecv := vm.Globals[prog.Strings.InternString("Chan.onReceive")].(*runtime.BuiltinVal)
	chanOnDef := vm.Globals[prog.Strings.InternString("Chan.onDefault")].(*runtime.BuiltinVal)

	ch1 := runtime.NewChanVal(1)
	ch2 := runtime.NewChanVal(1)
	idFn := &runtime.BuiltinVal{Name: "id", Arity: 1, Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) { return args[0], nil }}
	defFn := &runtime.BuiltinVal{Name: "def", Arity: 1, Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) { return runtime.IntVal{V: 0}, nil }}
	sc1, _ := chanOnRecv.Fn(vm, []runtime.Value{ch1, idFn})
	sc2, _ := chanOnRecv.Fn(vm, []runtime.Value{ch2, idFn})
	sc3, _ := chanOnDef.Fn(vm, []runtime.Value{defFn})
	caseList := runtime.SliceToList([]runtime.Value{sc1, sc2, sc3})
	callArgs := []runtime.Value{caseList}
	var payload runtime.Value = runtime.IntVal{V: 42}

	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		ch1.Ch <- payload
		if _, err := chanSelect.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F11ChanSelectThreeRecvFallback(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(128, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	chanSelect := vm.Globals[prog.Strings.InternString("Chan.select")].(*runtime.BuiltinVal)
	chanOnRecv := vm.Globals[prog.Strings.InternString("Chan.onReceive")].(*runtime.BuiltinVal)

	ch1 := runtime.NewChanVal(1)
	ch2 := runtime.NewChanVal(1)
	ch3 := runtime.NewChanVal(1)
	idFn := &runtime.BuiltinVal{Name: "id", Arity: 1, Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) { return args[0], nil }}
	sc1, _ := chanOnRecv.Fn(vm, []runtime.Value{ch1, idFn})
	sc2, _ := chanOnRecv.Fn(vm, []runtime.Value{ch2, idFn})
	sc3, _ := chanOnRecv.Fn(vm, []runtime.Value{ch3, idFn})
	caseList := runtime.SliceToList([]runtime.Value{sc1, sc2, sc3})
	callArgs := []runtime.Value{caseList}
	var payload runtime.Value = runtime.IntVal{V: 42}

	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		ch1.Ch <- payload
		if _, err := chanSelect.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}
