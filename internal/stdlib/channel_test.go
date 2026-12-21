package stdlib

import (
	"errors"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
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
