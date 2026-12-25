package codegen

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/stdlib"
	"fml/internal/types"
)

type parityCorpusCase struct {
	name             string
	src              string
	wantOut          string        // exact trimmed stdout expected (when !wantErr)
	wantErr          bool          // expect runtime error / non-zero exit across all 3 engines
	wantErrContains  string        // substring that must appear in Tree, Bytecode, and AOT stderr
	wantFatal        bool          // expect runtime.IsFatalRuntimeError(err) in Tree & Bytecode
	wantOutBeforeErr string        // exact trimmed stdout emitted before failure (optional check)
	forbidOut        string        // substring that MUST NOT appear in stdout on any engine
	maxSteps         int64         // optional step limit guard for all 3 engines
	timeout          time.Duration // optional execution timeout guard for all 3 engines
	skipTypecheck    bool          // only for cases intentionally testing untyped/dynamic edge cases
}

func runVMWithOptions(t *testing.T, prog *ir.Program, useBytecode bool, maxSteps int64, timeout time.Duration) (string, error) {
	t.Helper()
	vm := runtime.NewVM(prog)
	var outBuf bytes.Buffer
	vm.Stdout = &outBuf
	stdlib.RegisterAll(vm)
	if maxSteps > 0 {
		vm.SetStepLimit(maxSteps)
	}
	var cancel context.CancelFunc
	if timeout > 0 {
		cancel = vm.SetTimeout(timeout)
		defer cancel()
	}
	var (
		val runtime.Value
		err error
	)
	if useBytecode {
		val, err = vm.Run()
	} else {
		val, err = vm.RunTreeWalk()
	}
	if err == nil && val != nil && val != runtime.Unit {
		outBuf.WriteString(val.String())
		outBuf.WriteByte('\n')
	}
	return outBuf.String(), err
}

func runAOTCase(t *testing.T, tc parityCorpusCase) (stdout string, stderr string, err error) {
	t.Helper()
	dir := t.TempDir()
	srcPath := filepath.Join(dir, tc.name+".fml")
	binPath := filepath.Join(dir, tc.name+"_bin")
	if wErr := os.WriteFile(srcPath, []byte(tc.src), 0o600); wErr != nil {
		t.Fatalf("write source failed: %v", wErr)
	}
	opts := AOTOptions{
		MaxSteps: tc.maxSteps,
		Timeout:  tc.timeout,
	}
	if bErr := BuildBinaryWithOptions(srcPath, binPath, opts); bErr != nil {
		t.Fatalf("BuildBinaryWithOptions failed for %s: %v", tc.name, bErr)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, binPath)
	var outBuf, errBuf bytes.Buffer
	cmd.Stdout = &outBuf
	cmd.Stderr = &errBuf
	runErr := cmd.Run()
	return outBuf.String(), errBuf.String(), runErr
}

// TestThreeWayEngineParityCorpus verifies identical semantics across Tree VM,
// Bytecode VM (both unoptimized and optimized IR), and AOT native binaries
// across 40+ programs covering TC-01 parity-sensitive language and runtime features.
func TestThreeWayEngineParityCorpus(t *testing.T) {
	t.Parallel()

	cases := []parityCorpusCase{
		// 1. Short-circuit && / || with side effects & guarded errors
		{
			name: "01_short_circuit_and_or_side_effects",
			src: `
let mutable hits = 0
let bump b =
    hits <- hits + 1
    b
let r1 = false && (bump true)
let r2 = true || (bump false)
let r3 = true && (bump false)
let r4 = false || (bump true)
let r5 = false && ((1 / 0) == 1)
let r6 = true || (failwith "must_not_run")
let r7 = (false || true) && (true && not false) && (false || (bump true))
printfn ($"{r1}|{r2}|{r3}|{r4}|{r5}|{r6}|{r7}|hits={hits}")
`,
			wantOut: "false|true|false|true|false|true|true|hits=3",
		},
		// 2. Short-circuit inside closures, loops, and match guards
		{
			name: "02_short_circuit_closures_loops_guards",
			src: `
let mutable checks = 0
let probe x =
    checks <- checks + 1
    x > 2
let mutable i = 0
let mutable acc = 0
while i < 5 && (i < 3 || probe i) do
    acc <- acc + i
    i <- i + 1
let classify n =
    match n with
    | x when x > 0 && probe x -> "big"
    | x when x <= 0 || not (probe x) -> "small"
    | _ -> "other"
printfn ($"acc={acc}|i={i}|{classify 0}|{classify 5}|checks={checks}")
`,
			wantOut: "acc=10|i=5|small|big|checks=3",
		},
		// 3. try..with..finally: finally exception overrides body exception
		{
			name: "03_try_finally_override_body_error",
			src: `
let mutable trace = ""
let res =
    try
        try
            trace <- trace + "body;"
            failwith "body_err"
        finally
            trace <- trace + "finally;"
            failwith "finally_err"
    with
    | Failure msg -> $"caught={msg}"
printfn ($"{trace}{res}")
`,
			wantOut: "body;finally;caught=finally_err",
		},
		// 4. try..finally: finally exception overrides normal return value
		{
			name: "04_try_finally_override_normal_return",
			src: `
let mutable cleaned = false
let res =
    try
        try
            "normal"
        finally
            cleaned <- true
            failwith "cleanup_boom"
    with
    | Failure msg -> msg
printfn ($"{cleaned}|{res}")
`,
			wantOut: "true|cleanup_boom",
		},
		// 5. Nested try..with and try..finally ordering & rethrow propagation
		{
			name: "05_try_with_finally_nested_rethrow",
			src: `
exception InnerErr of string
exception OuterErr of string
let mutable log = ""
let run () =
    try
        try
            try
                log <- log + "1:"
                raise (InnerErr "e1")
            finally
                log <- log + "2:"
        with
        | :? InnerErr ->
            log <- log + "3:"
            raise (OuterErr "e2")
    with
    | :? OuterErr as ex ->
        match ex with
        | OuterErr s -> log <- log + "4:" + s
        | _ -> ()
run ()
printfn log
`,
			wantOut: "1:2:3:4:e2",
		},
		// 6. Fatal step limit inside try..with MUST NOT be caught
		{
			name: "06_fatal_step_limit_uncatchable_in_try_with",
			src: `
let rec spin n = spin (n + 1)
let res =
    try
        let _ = spin 0
        "done"
    with
    | _ -> "CAUGHT_FATAL"
printfn res
`,
			wantErr:         true,
			wantFatal:       true,
			wantErrContains: "step limit exceeded",
			forbidOut:       "CAUGHT_FATAL",
			maxSteps:        400,
		},
		// 7. Fatal step limit inside try body MUST NOT run finally
		{
			name: "07_fatal_step_limit_in_try_skips_finally",
			src: `
let rec spin n = spin (n + 1)
try
    let _ = spin 0
    ()
finally
    printfn "FINALLY_RAN"
`,
			wantErr:         true,
			wantFatal:       true,
			wantErrContains: "step limit exceeded",
			forbidOut:       "FINALLY_RAN",
			maxSteps:        400,
		},
		// 8. Fatal step limit triggered INSIDE finally MUST NOT be caught by outer try..with
		{
			name: "08_fatal_step_limit_in_finally_uncatchable",
			src: `
let rec spin n = spin (n + 1)
let res =
    try
        try
            failwith "normal_body_err"
        finally
            let _ = spin 0
            ()
    with
    | _ -> "CAUGHT_FINALLY_FATAL"
printfn res
`,
			wantErr:         true,
			wantFatal:       true,
			wantErrContains: "step limit exceeded",
			forbidOut:       "CAUGHT_FINALLY_FATAL",
			maxSteps:        400,
		},
		// 9. Fatal timeout triggered INSIDE finally MUST NOT be caught by outer try..with
		{
			name: "09_fatal_timeout_in_finally_uncatchable",
			src: `
let rec spin n = spin (n + 1)
let res =
    try
        try
            "ok"
        finally
            let _ = spin 0
            ()
    with
    | _ -> "CAUGHT_TIMEOUT"
printfn res
`,
			wantErr:         true,
			wantFatal:       true,
			wantErrContains: "execution cancelled",
			forbidOut:       "CAUGHT_TIMEOUT",
			timeout:         60 * time.Millisecond,
		},
		// 10. `use _` and destructuring `use (a, b)` dispose deterministically on normal exit & exception
		{
			name: "10_use_wildcard_and_destructuring_use",
			src: `
let checkDisposed opt =
    match opt with
    | Some act ->
        try
            Mailbox.Post act 1
            "alive"
        with
        | _ -> "disposed"
    | None -> "none"

let mutable leakedWild = None
let mutable leakedA = None
let mutable leakedB = None
let mutable leakedErr = None

let runWild () =
    let a = Mailbox.Start (fn inbox ->
        let _ = Mailbox.Receive inbox
        ())
    leakedWild <- Some a
    use _ = a
    "ok_wild"

let runDestruct () =
    use (a, b) = (
        Mailbox.Start (fn inbox ->
            let _ = Mailbox.Receive inbox
            ()),
        Mailbox.Start (fn inbox ->
            let _ = Mailbox.Receive inbox
            ())
    )
    leakedA <- Some a
    leakedB <- Some b
    "ok_pair"

let runErr () =
    try
        use (x, _) = (
            Mailbox.Start (fn inbox ->
                let _ = Mailbox.Receive inbox
                ()),
            42
        )
        leakedErr <- Some x
        failwith "boom"
    with
    | Failure _ -> "ok_err"

let s1 = runWild ()
let s2 = runDestruct ()
let s3 = runErr ()
printfn ($"{s1}|{s2}|{s3}|{checkDisposed leakedWild}|{checkDisposed leakedA}|{checkDisposed leakedB}|{checkDisposed leakedErr}")
`,
			wantOut: "ok_wild|ok_pair|ok_err|disposed|disposed|disposed|disposed",
		},
		// 11. Mutable captures shared across sibling & nested closures
		{
			name: "11_mutable_captures_shared_nested",
			src: `
let makeBank initial =
    let mutable bal = initial
    let deposit x =
        bal <- bal + x
        bal
    let makeWithdrawer fee =
        fn x ->
            bal <- bal - x - fee
            bal
    let get () = bal
    (deposit, makeWithdrawer 2, get)

let (dep, wd, get) = makeBank 100
let a = dep 50
let b = wd 30
let c = dep 10
printfn ($"{a}|{b}|{c}|{get ()}")
`,
			wantOut: "150|118|128|128",
		},
		// 12. Mutable captures across top-level + loop + higher-order function
		{
			name: "12_mutable_captures_top_level_and_hof",
			src: `
let mutable globalAcc = 0
let addGlobal n =
    globalAcc <- globalAcc + n
    globalAcc
let ys = List.map (fn x -> addGlobal (x * 2)) [1; 2; 3; 4]
let mutable loopSum = 0
for i = 1 to 5 do
    let f = fn k ->
        loopSum <- loopSum + k
    f i
printfn ($"{globalAcc}|{ys}|{loopSum}")
`,
			wantOut: "20|[2; 6; 12; 20]|15",
		},
		// 13. Self-slot TCO deep recursion (scalar + composite accumulator)
		{
			name: "13_self_slot_tco_deep_recursion",
			src: `
let rec sumTCO n acc =
    if n <= 0 then acc
    else sumTCO (n - 1) (acc + n)

let rec pairTCO n acc =
    let (s, c) = acc
    if n <= 0 then (s, c)
    else pairTCO (n - 1) (s + n, c + 1)

let s1 = sumTCO 25000 0
let (s2, c2) = pairTCO 15000 (0, 0)
printfn ($"{s1}|{s2}|{c2}")
`,
			wantOut: "312512500|112507500|15000",
		},
		// 14. Mutual tail recursion (top-level & local nested let rec)
		{
			name: "14_mutual_tco_top_and_local",
			src: `
let rec isEven n =
    if n == 0 then true else isOdd (n - 1)
and isOdd n =
    if n == 0 then false else isEven (n - 1)

let localMutual target =
    let rec ping k acc =
        if k <= 0 then acc else pong (k - 1) (acc + 1)
    and pong k acc =
        if k <= 0 then acc else ping (k - 1) (acc + 2)
    ping target 0

printfn ($"{isEven 12000}|{isOdd 12001}|{localMutual 1000}")
`,
			wantOut: "true|true|1500",
		},
		// 15. 64-bit switch tags (values outside uint32 MUST NOT alias low 32 bits)
		{
			name: "15_switch_64bit_int_tags",
			src: `
let classify64 n =
    match n with
    | 0 -> "zero"
    | 1 -> "one"
    | 4294967296 -> "2^32"
    | 4294967297 -> "2^32+1"
    | -1 -> "neg1"
    | -4294967296 -> "-2^32"
    | 9000000000000 -> "9T"
    | _ -> "other"

let inputs = [0; 1; 4294967296; 4294967297; 8589934592; -1; -4294967296; 9000000000000; 9000000000001]
let res = List.map classify64 inputs
printfn (String.join "," res)
`,
			wantOut: "zero,one,2^32,2^32+1,other,neg1,-2^32,9T,other",
		},
		// 16. Switch on strings (ASCII, empty, UTF-8) and ADTs
		{
			name: "16_switch_strings_and_adts",
			src: `
type Tok = Num of int | Str of string | Pair of int * int | Eof
let evalTok t =
    match t with
    | Num n -> $"N:{n}"
    | Str "" -> "EMPTY"
    | Str "αβ" -> "GREEK"
    | Str s -> $"S:{s}"
    | Pair (a, b) -> $"P:{a + b}"
    | Eof -> "EOF"
let xs = [Num 7; Str ""; Str "αβ"; Str "hi"; Pair (3, 4); Eof]
printfn (String.join "|" (List.map evalTok xs))
`,
			wantOut: "N:7|EMPTY|GREEK|S:hi|P:7|EOF",
		},
		// 17. Async workflows + Async.Parallel + Async.RunSynchronously
		{
			name: "17_async_workflow_and_parallel",
			src: `
let compute n = async {
    let sq = n * n
    return sq + 1
}
let combined = async {
    let! a = compute 3
    let! b = compute 4
    let! parts = Async.Parallel [compute 5; compute 6; compute 7]
    return (a, b, parts)
}
let (a, b, parts) = Async.RunSynchronously combined
printfn ($"{a}|{b}|{parts}")
`,
			wantOut: "10|17|[26; 37; 50]",
		},
		// 18. Chan send/receive/trySend/tryReceive/receiveOption/close/select
		{
			name: "18_chan_full_lifecycle_and_select",
			src: `
let ch = Chan.create 2
let ts1 = Chan.trySend ch 10
let ts2 = Chan.trySend ch 20
let ts3 = Chan.trySend ch 30
let len1 = Chan.len ch
let r1 = Chan.tryReceive ch
let r2 = Chan.receive ch
let r3 = Chan.tryReceive ch
Chan.close ch
let closed = Chan.isClosed ch
let optClosed = Chan.receiveOption ch

let jobs = Chan.create 2
let out = Chan.create 2
Async.Start (async {
    let v = Chan.receive jobs
    Chan.send out (v * 3)
})
Chan.send jobs 14
let sel =
    Chan.select [
        Chan.onReceive out (fn x -> $"got={x}");
        Chan.onTimeout 2000 (fn () -> "timeout")
    ]
printfn ($"{ts1}|{ts2}|{ts3}|{len1}|{r1}|{r2}|{r3}|{closed}|{optClosed}|{sel}")
`,
			wantOut: "true|true|false|2|Some(10)|20|None|true|None|got=42",
		},
		// 19. Mailbox stateful actor with Post and PostAndAsyncReply
		{
			name: "19_mailbox_stateful_actor",
			src: `
let run () =
    use actor = Mailbox.Start (fn inbox ->
        let rec loop total =
            let msg = Mailbox.Receive inbox
            match msg with
            | (tag, v) ->
                if tag == "add" then
                    loop (total + v)
                else
                    ()
        let m1 = Mailbox.Receive inbox
        let m2 = Mailbox.Receive inbox
        let req = Mailbox.Receive inbox
        match req with
        | (payload, reply) ->
            let sum = m1 + m2 + payload
            reply sum
    )
    Mailbox.Post actor 10
    Mailbox.Post actor 25
    Mailbox.PostAndAsyncReply actor 7
printfn (run ())
`,
			wantOut: "42",
		},
		// 20. Dict CRUD + compound keys + NaN key canonicalization
		{
			name: "20_dict_crud_compound_and_nan_keys",
			src: `
let d = Dict.create 8
Dict.add d "a" 1
Dict.set d "b" 2
Dict.set d "a" 10
let hasA = Dict.containsKey d "a"
let rmB = Dict.remove d "b"
let rmMissing = Dict.remove d "zzz"
let findA = Dict.tryFind d "a"
let findB = Dict.tryFind d "b"

let nan1 = 0.0 / 0.0
let nan2 = 0.0 / 0.0
let dn = Dict.create 4
Dict.set dn nan1 100
Dict.set dn nan2 200
let dp = Dict.create 4
Dict.set dp (nan1, 1) 300
Dict.set dp (nan2, 1) 400
let nanCount = Dict.count dn
let pairCount = Dict.count dp
let nanVal = Dict.get dn nan1
let pairVal = Dict.get dp (nan2, 1)
Dict.clear dn
printfn ($"{hasA}|{rmB}|{rmMissing}|{findA}|{findB}|nanCount={nanCount}|pairCount={pairCount}|nanVal={nanVal}|pairVal={pairVal}|afterClear={Dict.count dn}")
`,
			wantOut: "true|true|false|Some(10)|None|nanCount=1|pairCount=1|nanVal=200|pairVal=400|afterClear=0",
		},
		// 21. StringBuilder ASCII + UTF-8 runes + appendLine + clear
		{
			name: "21_string_builder_utf8_and_clear",
			src: `
let sb = StringBuilder.create ()
StringBuilder.append sb "héllo"
StringBuilder.append sb " 🌍"
let len1 = StringBuilder.length sb
StringBuilder.appendLine sb "!"
let s1 = StringBuilder.toString sb
let len2 = StringBuilder.length sb
StringBuilder.clear sb
let len3 = StringBuilder.length sb
StringBuilder.append sb "ok"
printfn ($"{len1}|{len2}|{len3}|{String.trim s1}|{StringBuilder.toString sb}")
`,
			wantOut: "7|9|0|héllo 🌍!|ok",
		},
		// 22. OOP classes with inheritance, val mutable, methods, static members
		{
			name: "22_oop_classes_inheritance_static",
			src: `
type Base(seed: int) =
    member _.Seed = seed

type Counter(init: int) =
    inherit Base(init)
    val mutable delta : int
    static member Zero = 0
    static member Make x = Counter x
    member this.Bump n = this.delta <- this.delta + n
    member this.Total () = this.Seed + this.delta

let c = Counter.Make 10
c.Bump 5
c.Bump 7
printfn ($"{Counter.Zero}|{c.Seed}|{c.Total ()}")
`,
			wantOut: "0|10|22",
		},
		// 23. OOP interfaces, object expressions, and type extensions
		{
			name: "23_oop_interfaces_and_extensions",
			src: `
type IFormat =
    abstract member Format : int -> string

type System.Int32 with
    member this.IsEven = this % 2 == 0
    member this.Double = this * 2

let makeFmt prefix =
    { new IFormat with
        member _.Format n = $"{prefix}:{n}" }

let applyFmt (f: IFormat) x = f.Format x
let f1 = makeFmt "val"
printfn ($"{applyFmt f1 9}|{(8).IsEven}|{(7).IsEven}|{(6).Double}")
`,
			wantOut: "val:9|true|false|12",
		},
		// 24. Optional parameters: omitted, direct value, Some, None, multiple
		{
			name: "24_optional_params_all_forms",
			src: `
let stepAdd (?step: int) x =
    match step with
    | Some s -> x + s
    | None -> x + 1

let clamp (?lo: int) (?hi: int) x =
    let low = match lo with | Some v -> v | None -> 0
    let high = match hi with | Some v -> v | None -> 100
    if x < low then low else if x > high then high else x

let a = stepAdd () 10
let b = stepAdd 5 10
let c = stepAdd (Some 3) 10
let d = stepAdd None 10
let e = clamp () () 150
let f = clamp 10 20 5
let g = clamp (Some 10) None 50
printfn ($"{a}|{b}|{c}|{d}|{e}|{f}|{g}")
`,
			wantOut: "11|15|13|11|100|10|50",
		},
		// 25. Active patterns: total, partial, multi-case, parameterized
		{
			name: "25_active_patterns_all_kinds",
			src: `
let (|Even|Odd|) n = if n % 2 == 0 then Even (n / 2) else Odd n
let (|Positive|_|) n = if n > 0 then Some n else None
let (|Small|Medium|Large|) n =
    if n < 10 then Small
    else if n < 100 then Medium
    else Large
let (|DivBy|_|) d n = if n % d == 0 then Some (n / d) else None

let describe n =
    let p = match n with | Even h -> $"E{h}" | Odd k -> $"O{k}"
    let s = match n with | Positive v -> $"+{v}" | _ -> "nonpos"
    let b = match n with | Small -> "S" | Medium -> "M" | Large -> "L"
    let d = match n with | DivBy 5 q -> $"5*{q}" | _ -> "nd5"
    $"{p}:{s}:{b}:{d}"

printfn ($"{describe (-3)}|{describe 10}|{describe 125}")
`,
			wantOut: "O-3:nonpos:S:nd5|E5:+10:M:5*2|O125:+125:L:5*25",
		},
		// 26. Local stdlib shadowing (List, Array, String, Math, nested let RHS)
		{
			name: "26_local_stdlib_shadowing",
			src: `
let outer = 100
let innerRes = (let outer = 1 in outer + 1)
let realLen = List.length [1; 2; 3]
let realArrLen = Array.length [|10; 20|]
let shadowed =
    let List = { length = 42 }
    let Array = { length = 99 }
    let Math = { abs = 77 }
    (List.length, Array.length, Math.abs)
let (sl, sa, sm) = shadowed
let afterLen = List.length [1; 2; 3; 4]
printfn ($"{outer}|{innerRes}|{realLen}|{realArrLen}|{sl}|{sa}|{sm}|{afterLen}")
`,
			wantOut: "100|2|3|2|42|99|77|4",
		},
		// 27. Structural ArrayVal, tuple, record, list, ADT equality & ordering
		{
			name: "27_structural_array_and_compound_comparisons",
			src: `
let a1 = [|1; 2; 3|]
let a2 = [|1; 2; 3|]
let a3 = [|1; 2; 4|]
let a4 = [|1; 2|]
let eq1 = a1 = a2
let neq1 = a1 != a3
let lt1 = a1 < a3
let lt2 = a4 < a1
let gt1 = a3 > a1
let le1 = a1 <= a2
let ge1 = a1 >= a2
let tupOrd = (10, 0) < (2, 0)
let listOrd = [1; 10] < [1; 2]
let recOrd = { X = 1; Y = 2 } < { X = 1; Y = 3 }
let nestedEq = ([|1; 2|], { A = [3; 4] }) = ([|1; 2|], { A = [3; 4] })
printfn ($"{eq1}|{neq1}|{lt1}|{lt2}|{gt1}|{le1}|{ge1}|{tupOrd}|{listOrd}|{recOrd}|{nestedEq}")
`,
			wantOut: "true|true|true|true|true|true|true|false|false|true|true",
		},
		// 28. IEEE-754 NaN comparisons (scalar & compound) and signed zero
		{
			name: "28_ieee754_nan_scalar_and_compound_comparisons",
			src: `
let nan = 0.0 / 0.0
let sEq = nan = nan
let sNeq = nan != nan
let sLt = nan < 1.0
let sLe = nan <= 1.0
let sGt = nan > 1.0
let sGe = nan >= 1.0
let sLtNan = nan < nan
let cEq = (nan, 1) = (nan, 1)
let cLt = (nan, 1) < (1.0, 2)
let cLe = (1, nan) <= (1, 0.0)
let aEq = [|nan|] = [|nan|]
let zEq = (-0.0) = 0.0
printfn ($"{sEq}|{sNeq}|{sLt}|{sLe}|{sGt}|{sGe}|{sLtNan}|{cEq}|{cLt}|{cLe}|{aEq}|{zEq}")
`,
			wantOut: "false|true|false|false|false|false|false|false|false|false|false|true",
		},
		// 29. Custom exceptions, payload extraction, type tests, and HOF unwinding
		{
			name: "29_exceptions_custom_and_hof_unwind",
			src: `
exception Empty
exception BadInput of int * string

let parsePositive n =
    if n == 0 then raise Empty
    else if n < 0 then raise (BadInput (n, "neg"))
    else n * 2

let safeCall n =
    try
        let res = List.map parsePositive [1; n; 3]
        $"ok:{res}"
    with
    | :? Empty -> "empty"
    | :? BadInput as ex ->
        match ex with
        | BadInput (code, msg) -> $"bad:{code}:{msg}"
        | _ -> "other"
    | :? System.Exception -> "sys"

printfn ($"{safeCall 2}|{safeCall 0}|{safeCall (-5)}")
`,
			wantOut: "ok:[2; 4; 6]|empty|bad:-5:neg",
		},
		// 30. Refutable destructuring let failure caught parity
		{
			name: "30_refutable_let_match_failure_caught",
			src: `
let unwrapOrFail opt =
    let (Some x) = opt
    x

let ok = unwrapOrFail (Some 42)
let res =
    try
        let _ = unwrapOrFail None
        "unreachable"
    with
    | Failure _ -> "caught_let_failure"
printfn ($"{ok}|{res}")
`,
			wantOut: "42|caught_let_failure",
		},
		// 31. Uncaught exception error parity across all 3 engines
		{
			name: "31_uncaught_exception_error_parity",
			src: `
printfn "before_boom"
failwith "parity_kaboom"
`,
			wantErr:          true,
			wantErrContains:  "parity_kaboom",
			wantOutBeforeErr: "before_boom",
		},
		// 32. Division by zero caught & propagated parity
		{
			name: "32_div_by_zero_caught_and_mod",
			src: `
let safeDiv a b =
    try
        Ok (a / b)
    with
    | _ -> Error "div0"
let safeMod a b =
    try
        Ok (a % b)
    with
    | _ -> Error "mod0"
printfn ($"{safeDiv 10 2}|{safeDiv 10 0}|{safeMod 10 3}|{safeMod 10 0}")
`,
			wantOut: "Ok(5)|Error(div0)|Ok(1)|Error(mod0)",
		},
		// 33. Pipe |> and composition >> / << strict CBV evaluation order
		{
			name: "33_pipe_and_compose_cbv_order",
			src: `
let mutable order = ""
let mkStep label delta =
    order <- order + label + ";"
    fn x -> x + delta

let composed = (mkStep "f" 10) >> (mkStep "g" 5)
let revComposed = (mkStep "h" 2) << (mkStep "k" 3)
let r1 = 1 |> composed |> revComposed
let r2 = 2 |> composed
printfn ($"{order}{r1}|{r2}")
`,
			wantOut: "f;g;h;k;21|17",
		},
		// 34. Loops: for..to, empty for..to, for..downto, for..in list & array, while
		{
			name: "34_loops_all_variants",
			src: `
let mutable s1 = 0
for i = 1 to 6 do
    s1 <- s1 + i
let mutable sEmpty = 99
for i = 5 to 1 do
    sEmpty <- 0
let mutable sDown = 0
for i = 4 downto 1 do
    sDown <- sDown * 10 + i
let mutable sList = 0
for x in [2; 4; 6] do
    sList <- sList + x
let mutable sArr = 0
for x in [|10; 20; 30|] do
    sArr <- sArr + x
let mutable w = 1
while w < 32 do
    w <- w * 2
printfn ($"{s1}|{sEmpty}|{sDown}|{sList}|{sArr}|{w}")
`,
			wantOut: "21|99|4321|12|60|32",
		},
		// 35. Records: copy-update (`with`) isolation + mutable fields
		{
			name: "35_records_with_update_and_mutable",
			src: `
type Box = { Name: string; mutable Val: int; Tag: int }
let b1 = { Name = "alpha"; Val = 10; Tag = 1 }
let b2 = { b1 with Tag = 2 }
b1.Val <- 77
b2.Val <- 88
printfn ($"{b1.Name}:{b1.Val}:{b1.Tag}|{b2.Name}:{b2.Val}:{b2.Tag}")
`,
			wantOut: "alpha:77:1|alpha:88:2",
		},
		// 36. Array.rev non-aliasing + seq generators + higher-order collections
		{
			name: "36_arrays_non_aliasing_and_seq_gen",
			src: `
let orig = [|1; 2; 3; 4|]
let dblRev = Array.rev (Array.rev orig)
Array.set dblRev 0 99
let evens = Seq.toList (seq {
    for i in [1; 2; 3; 4; 5; 6; 7; 8] do
        if i % 2 == 0 then
            yield (i * i)
})
let mappedArr = Array.map (fn x -> x + 10) [|1; 2; 3|]
let folded = List.fold (fn acc x -> acc + x) 0 evens
printfn ($"{Array.get orig 0}|{Array.get dblRev 0}|{evens}|{mappedArr}|{folded}")
`,
			wantOut: "1|99|[4; 16; 36; 64]|[|11; 12; 13|]|120",
		},
		// 37. Computation expressions: result, option, and custom builder with control flow
		{
			name: "37_computation_expressions_builtin_and_custom",
			src: `
let safeDiv a b = if b == 0 then Error "zero" else Ok (a / b)
let rOk = result {
    let! x = safeDiv 100 5
    let! y = safeDiv x 4
    return y + 2
}
let rErr = result {
    let! x = safeDiv 10 0
    return x + 1
}
let oVal = option {
    let! a = Some 10
    let! b = Some 32
    return a + b
}
let idBuilder = {
    Bind = fn m f -> f m;
    Return = fn x -> x;
    ReturnFrom = fn x -> x;
    Zero = fn () -> 0;
    Combine = fn a b -> a + b
}
let custom = idBuilder {
    let! x = 10
    let y = if x > 5 then x * 2 else 0
    return y + 1
}
printfn ($"{rOk}|{rErr}|{oVal}|{custom}")
`,
			wantOut: "Ok(7)|Error(zero)|Some(42)|21",
		},
		// 38. Modules, signatures, functors, and destructuring exports
		{
			name: "38_modules_signatures_and_functors",
			src: `
module type ADDABLE = sig
    type t
    val zero : t
    val add : t -> t -> t
end

module IntAdd = struct
    type t = int
    let zero = 0
    let add a b = a + b
end

module MakeDouble = functor (M: ADDABLE) -> struct
    let twice x = M.add x x
    let plusZero x = M.add x M.zero
end

module IntDouble = MakeDouble(IntAdd)

module MathMod = struct
    let (a, b) = (10, 20)
    let sum = a + b
end

printfn ($"{IntDouble.twice 15}|{IntDouble.plusZero 7}|{MathMod.sum}")
`,
			wantOut: "30|7|30",
		},
		// 39. Quotations (`<@ ... @>` + `Quote.eval`) and units of measure
		{
			name: "39_quotations_and_units_of_measure",
			src: `
[<Measure>] type m
[<Measure>] type s
let vel (d: float<m>) (t: float<s>) = d / t
let v = vel 100.0<m> 4.0<s>
let q = <@ (6 * 7) + 8 @>
let qv = Quote.eval q
printfn ($"{v:0.0}|{qv}")
`,
			wantOut: "25.0|50",
		},
		// 40. String interpolation format specifiers + string concat operator `^`
		{
			name: "40_string_interpolation_formats_and_caret",
			src: `
let pi = 3.14159
let n = 42
let pct = 0.256
let joined = "hello" ^ " " ^ "world"
printfn ($"{pi:0.00}|{pi:F3}|{n:D4}|{n:x}|{n:X}|{pct:P1}|{joined}")
`,
			wantOut: "3.14|3.142|0042|2a|2A|25.6%|hello world",
		},
		// 41. Complex pattern matching: or-patterns, as-patterns, nested lists/records/tuples
		{
			name: "41_complex_patterns_or_as_nested",
			src: `
let score x =
    match x with
    | 1 | 2 | 3 -> "low"
    | 4 | 5 -> "mid"
    | _ -> "high"

let inspect xs =
    match xs with
    | [] -> "empty"
    | [only] -> $"one:{only}"
    | (h :: _) as whole -> $"head:{h},len:{List.length whole}"

let matchRec r =
    match r with
    | { X = 0; Y = y } -> $"yaxis:{y}"
    | { X = x; Y = y } as full -> $"pt:{x + y}:{full.X}"

printfn ($"{score 2}|{score 5}|{score 9}|{inspect []}|{inspect [7]}|{inspect [3; 4; 5]}|{matchRec { X = 0; Y = 8 }}|{matchRec { X = 3; Y = 4 }}")
`,
			wantOut: "low|mid|high|empty|one:7|head:3,len:3|yaxis:8|pt:7:3",
		},
		// 42. Currying, partial application, higher-order composition, and closures over ADTs
		{
			name: "42_currying_partial_app_and_closures",
			src: `
let fold3 f a b c = f (f a b) c
let add3 = fold3 (fn x y -> x + y) 10
let add3With20 = add3 20
let makeScaler k =
    let offset = k * 2
    fn x -> (x * k) + offset
let s3 = makeScaler 3
let mapped = List.map s3 [1; 2; 3]
printfn ($"{add3With20 30}|{add3 5 7}|{mapped}")
`,
			wantOut: "60|22|[9; 12; 15]",
		},
	}

	if len(cases) < 35 {
		t.Fatalf("parity corpus must contain >= 35 programs, got %d", len(cases))
	}

	// Bound concurrent `go build` subprocesses to keep memory/CPU smooth under -race.
	sem := make(chan struct{}, 6)

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			// Compile source to unoptimized and optimized IR for Tree & Bytecode VMs.
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse failed: %v", err)
			}
			var typeArena *types.TypeArena
			if !tc.skipTypecheck {
				chk := types.NewChecker(p.Arena, nil)
				chk.AttachSource(p.Source(), p.Tokens())
				if _, err := chk.Infer(root); err != nil {
					t.Fatalf("typecheck failed: %v", err)
				}
				typeArena = chk.Types
			}
			unoptProg := ir.Lower(p.Arena, typeArena, root)
			optProg := ir.Lower(p.Arena, typeArena, root)
			ir.Optimize(optProg)

			// 1 & 2: Tree VM (unoptimized + optimized)
			twUnoptOut, twUnoptErr := runVMWithOptions(t, unoptProg, false, tc.maxSteps, tc.timeout)
			twOptOut, twOptErr := runVMWithOptions(t, optProg, false, tc.maxSteps, tc.timeout)

			// 3 & 4: Bytecode VM (unoptimized + optimized)
			bcUnoptOut, bcUnoptErr := runVMWithOptions(t, unoptProg, true, tc.maxSteps, tc.timeout)
			bcOptOut, bcOptErr := runVMWithOptions(t, optProg, true, tc.maxSteps, tc.timeout)

			// 5: AOT native binary
			sem <- struct{}{}
			aotOut, aotStderr, aotErr := runAOTCase(t, tc)
			<-sem

			if tc.wantErr {
				for _, r := range []struct {
					engine string
					out    string
					err    error
					errStr string
					vm     bool
				}{
					{"tree(unopt)", twUnoptOut, twUnoptErr, errString(twUnoptErr), true},
					{"tree(opt)", twOptOut, twOptErr, errString(twOptErr), true},
					{"bytecode(unopt)", bcUnoptOut, bcUnoptErr, errString(bcUnoptErr), true},
					{"bytecode(opt)", bcOptOut, bcOptErr, errString(bcOptErr), true},
					{"aot", aotOut, aotErr, aotStderr + " " + errString(aotErr), false},
				} {
					if r.err == nil {
						t.Errorf("%s: expected error, got nil (stdout=%q)", r.engine, r.out)
						continue
					}
					if tc.wantFatal && r.vm && !runtime.IsFatalRuntimeError(r.err) {
						t.Errorf("%s: expected fatal runtime error, got %v", r.engine, r.err)
					}
					if tc.wantErrContains != "" && !strings.Contains(r.errStr, tc.wantErrContains) {
						t.Errorf("%s: expected error containing %q, got %q", r.engine, tc.wantErrContains, r.errStr)
					}
					if tc.forbidOut != "" && strings.Contains(r.out, tc.forbidOut) {
						t.Errorf("%s: forbidden output %q appeared in stdout %q", r.engine, tc.forbidOut, r.out)
					}
					if tc.wantOutBeforeErr != "" && strings.TrimSpace(r.out) != tc.wantOutBeforeErr {
						t.Errorf("%s: stdout before error mismatch: got %q, want %q", r.engine, strings.TrimSpace(r.out), tc.wantOutBeforeErr)
					}
				}
				return
			}

			// Normal (non-error) parity check across all 5 executions.
			for _, r := range []struct {
				engine string
				out    string
				err    error
				stderr string
			}{
				{"tree(unopt)", twUnoptOut, twUnoptErr, ""},
				{"tree(opt)", twOptOut, twOptErr, ""},
				{"bytecode(unopt)", bcUnoptOut, bcUnoptErr, ""},
				{"bytecode(opt)", bcOptOut, bcOptErr, ""},
				{"aot", aotOut, aotErr, aotStderr},
			} {
				if r.err != nil {
					t.Errorf("%s: unexpected error: %v (stdout=%q stderr=%q)", r.engine, r.err, r.out, r.stderr)
					continue
				}
				got := strings.TrimSpace(r.out)
				if got != tc.wantOut {
					t.Errorf("%s: stdout mismatch:\n  got:  %q\n  want: %q", r.engine, got, tc.wantOut)
				}
			}

			// Direct 3-way equality check (even if wantOut matched, assert exact cross-engine identity).
			if twOptOut != bcOptOut || bcOptOut != aotOut || twUnoptOut != twOptOut || bcUnoptOut != bcOptOut {
				t.Errorf("3-way raw output divergence:\n  tree(unopt)=%q\n  tree(opt)=%q\n  bc(unopt)=%q\n  bc(opt)=%q\n  aot=%q",
					twUnoptOut, twOptOut, bcUnoptOut, bcOptOut, aotOut)
			}
		})
	}
}

func errString(err error) string {
	if err == nil {
		return ""
	}
	return err.Error()
}
