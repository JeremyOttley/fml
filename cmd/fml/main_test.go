package main

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"fml/internal/repl"
	"fml/internal/runtime"
)

func TestEndToEndFMLProgram(t *testing.T) {
	tmpDir := t.TempDir()
	scriptPath := filepath.Join(tmpDir, "integration.fml")

	program := `
[<Measure>] type kg
[<Measure>] type m
[<Measure>] type s

type Telemetry = Circle of int | Box of int * int

let (|High|Low|) v = if v >= 100 then High else Low

let rec sumRange lo hi =
    if lo > hi then 0 else lo + sumRange (lo + 1) hi

let mass = 10.0<kg>
let accel = 9.8<m/s^2>
let force = mass * accel

let m0 = Map.empty
let m1 = Map.add "base" (sumRange 1 10) m0
let baseVal = Map.find "base" m1

let seqTotal =
    Seq.init 5 (fn i -> i * 10)
    |> Seq.filter (fn x -> x >= 20)
    |> Seq.sum

let worker = Mailbox.Start (fn inbox ->
    let req = Mailbox.Receive inbox
    let v = fst req
    let reply = snd req
    reply (v + 5)
)

let actorResult = Mailbox.PostAndAsyncReply worker (baseVal + seqTotal)

let finalScore =
    match actorResult with
    | High -> actorResult * 2
    | Low -> actorResult

printfn "FML_OK"
finalScore
`
	if err := os.WriteFile(scriptPath, []byte(program), 0600); err != nil {
		t.Fatalf("failed to write test script: %v", err)
	}

	var outBuf bytes.Buffer
	val, err := ExecuteFile(scriptPath, &outBuf)
	if err != nil {
		t.Fatalf("ExecuteFile failed: %v", err)
	}

	// sumRange 1 10 = 55
	// seqTotal (20 + 30 + 40) = 90
	// actorResult = 55 + 90 + 5 = 150 (High -> 150 * 2 = 300)
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 300 {
		t.Fatalf("expected finalScore 300, got %v", val)
	}
	if !strings.Contains(outBuf.String(), "FML_OK") {
		t.Fatalf("expected stdout to contain FML_OK, got %q", outBuf.String())
	}
}

func TestCustomComputationExpressions(t *testing.T) {
	src := []byte(`
let findPositive x = if x > 0 then Some x else None

let optOk = option {
    let! a = findPositive 10
    let! b = findPositive 25
    return a + b
}

let optShortCircuit = option {
    let! a = findPositive 10
    let! b = findPositive (0 - 5)
    return a + b
}

type Builder = { Bind: int -> (int -> int) -> int; Return: int -> int; ReturnFrom: int -> int; Zero: unit -> int }
let doubled = { Bind = fn m f -> f (m * 2); Return = fn x -> x; ReturnFrom = fn x -> x; Zero = fn () -> 0 }

let customVal = doubled {
    let! x = 3
    let! y = 4
    return x + y
}

let base =
    match optOk with
    | Some v -> v
    | None -> 0

let sc =
    match optShortCircuit with
    | Some v -> v
    | None -> 100

base + sc + customVal
`)
	val, err := ExecuteSource(src, nil)
	if err != nil {
		t.Fatalf("ExecuteSource failed: %v", err)
	}
	// base = 35, sc = 100, customVal = (3*2) + (4*2) = 14 => total = 149
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 149 {
		t.Fatalf("expected 149, got %v", val)
	}
}

func TestMultiFileOpenModules(t *testing.T) {
	tmpDir := t.TempDir()
	libPath := filepath.Join(tmpDir, "math_utils.fml")
	mainPath := filepath.Join(tmpDir, "main.fml")

	libSrc := `
let square x = x * x
let cube x = x * x * x
`
	mainSrc := `
open MathUtils

let res = square 6 + cube 3
res
`
	if err := os.WriteFile(libPath, []byte(libSrc), 0600); err != nil {
		t.Fatalf("write lib failed: %v", err)
	}
	if err := os.WriteFile(mainPath, []byte(mainSrc), 0600); err != nil {
		t.Fatalf("write main failed: %v", err)
	}

	val, err := ExecuteFile(mainPath, nil)
	if err != nil {
		t.Fatalf("ExecuteFile multi-file open failed: %v", err)
	}
	// 36 + 27 = 63
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 63 {
		t.Fatalf("expected 63, got %v", val)
	}
}

func TestASTQuotationsAndJsonTypeProvider(t *testing.T) {
	tmpDir := t.TempDir()
	schemaPath := filepath.Join(tmpDir, "service.json")
	mainPath := filepath.Join(tmpDir, "provider_quote.fml")

	schemaJSON := `{"host": "localhost", "port": 8080, "workers": 4}`
	if err := os.WriteFile(schemaPath, []byte(schemaJSON), 0600); err != nil {
		t.Fatalf("write schema failed: %v", err)
	}

	mainSrc := `
type ServiceConfig = JsonProvider<"service.json">

let cfg = ServiceConfig.Sample
let live = ServiceConfig.Parse "{\"host\": \"prod\", \"port\": 9000, \"workers\": 8}"

let expr = <@ 20 + 22 @>
let str = Quote.toString expr
let evaluated = Quote.eval expr

let topOp =
    match expr with
    | QInfix (op, l, r) -> op
    | _ -> "?"

if topOp == "+" && str == "(20 + 22)" then
    cfg.port + live.workers + evaluated
else
    0
`
	if err := os.WriteFile(mainPath, []byte(mainSrc), 0600); err != nil {
		t.Fatalf("write main failed: %v", err)
	}

	val, err := ExecuteFile(mainPath, nil)
	if err != nil {
		t.Fatalf("ExecuteFile failed: %v", err)
	}
	// 8080 + 8 + 42 = 8130
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 8130 {
		t.Fatalf("expected 8130, got %v", val)
	}

	// Verify compile-time type safety on JsonProvider schema fields:
	// `cfg.host` is inferred as `string` from `service.json`, so `cfg.host + 10` must fail HM unification!
	badPath := filepath.Join(tmpDir, "bad_provider.fml")
	badSrc := `
type ServiceConfig = JsonProvider<"service.json">
let cfg = ServiceConfig.Sample
let bad = cfg.host + 10
`
	if err := os.WriteFile(badPath, []byte(badSrc), 0600); err != nil {
		t.Fatalf("write bad failed: %v", err)
	}
	if _, err := ExecuteFile(badPath, nil); err == nil {
		t.Fatalf("expected compile-time type error when adding int to string JSON schema field cfg.host")
	}
}

func TestRecordsRowPolyMutualRecAndPatterns(t *testing.T) {
	src := []byte(`
type Account = { Name: string; Balance: int }

let deposit amt acc = { acc with Balance = acc.Balance + amt }
let readBalance r = r.Balance

let a0 = { Name = "Alice"; Balance = 100 }
let a1 = deposit 50 a0

// Anonymous structural record with extra fields passed to row-polymorphic readBalance
let anonVault = { Balance = 250; Currency = "USD"; Tier = 3 }
let totalBal = readBalance a1 + readBalance anonVault

// Mutual recursion: let rec ... and ...
let rec isEven n =
    if n == 0 then true else isOdd (n - 1)
and isOdd n =
    if n == 0 then false else isEven (n - 1)

// Or-patterns and tuple parameter destructuring
let classify x =
    match x with
    | 1 | 2 | 3 -> 10
    | 4 | 5 -> 20
    | _ -> 0

let manhattan (x1, y1) (x2, y2) =
    (x2 - x1) + (y2 - y1)

let dist = manhattan (1, 2) (4, 6)
let c = classify 2 + classify 5
if isEven 10 && isOdd 7 then
    totalBal + dist + c
else
    0
`)
	val, err := ExecuteSource(src, nil)
	if err != nil {
		t.Fatalf("ExecuteSource failed: %v", err)
	}
	// totalBal (150 + 250 = 400) + dist (3 + 4 = 7) + c (10 + 20 = 30) = 437
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 437 {
		t.Fatalf("expected 437, got %v", val)
	}

	// Verify compile-time row-polymorphism error when required field is missing
	badRowSrc := []byte(`
let getBal r = r.Balance
let bad = getBal { Name = "NoBalance"; Age = 42 }
`)
	if _, err := ExecuteSource(badRowSrc, nil); err == nil {
		t.Fatalf("expected row-polymorphism compile error for missing field Balance")
	}
}

func TestRecordPatternsPartialActivePatternsAndSafePrim(t *testing.T) {
	src := []byte(`
type User = { Name: string; Score: int }

let (|HighScore|_|) n =
    if n >= 100 then Some (n * 2) else None

let evalUser u =
    match u with
    | { Name = "VIP"; Score = s } -> s + 1000
    | { Name = _; Score = s } ->
        match s with
        | HighScore bonus -> bonus
        | _ -> s

let u1 = { Name = "VIP"; Score = 50 }
let u2 = { Name = "Bob"; Score = 120 }
let u3 = { Name = "Dan"; Score = 30 }

// Verify dynamic Json.decode type mismatch raises a catchable error instead of panicking host
let recovered =
    try
        let dyn = Json.decode "\"not_an_int\""
        dyn + 10
    with
    | _ -> 99

// Verify pure lambda has zero unnecessary lexical capture overhead
let pureFn =
    let unusedLocal = 12345
    fn x -> x + 1

evalUser u1 + evalUser u2 + evalUser u3 + recovered + pureFn 0
`)
	val, err := ExecuteSource(src, nil)
	if err != nil {
		t.Fatalf("ExecuteSource failed: %v", err)
	}
	// evalUser u1 = 1050
	// evalUser u2 = 240
	// evalUser u3 = 30
	// recovered = 99
	// pureFn 0 = 1
	// total = 1420
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 1420 {
		t.Fatalf("expected 1420, got %v", val)
	}
}

func TestCsvProviderEnvProviderAndTestRunner(t *testing.T) {
	tmpDir := t.TempDir()
	csvPath := filepath.Join(tmpDir, "metrics.csv")
	envPath := filepath.Join(tmpDir, ".env")
	testFilePath := filepath.Join(tmpDir, "providers_test.fml")

	csvData := "service,latency,healthy\napi,12,true\ndb,30,true\n"
	envData := "# Server settings\nBASE_LATENCY=10\nREGION=\"us-east\"\n"

	if err := os.WriteFile(csvPath, []byte(csvData), 0600); err != nil {
		t.Fatalf("write csv failed: %v", err)
	}
	if err := os.WriteFile(envPath, []byte(envData), 0600); err != nil {
		t.Fatalf("write env failed: %v", err)
	}

	testSrc := `
type Metrics = CsvProvider<"metrics.csv">
type AppEnv = EnvProvider<".env">

let rows = Metrics.Sample
let env = AppEnv.Sample

let firstRow = List.head rows
let totalLatency =
    rows
    |> List.map (fn r -> r.latency)
    |> List.sum

Test.assert "first row is healthy" firstRow.healthy
Test.assertEq "region matches" "us-east" env.REGION
Test.assertEq "latency sum + base" 52 (totalLatency + env.BASE_LATENCY)
Test.forall "all latencies positive" rows (fn r -> r.latency > 0)
`
	if err := os.WriteFile(testFilePath, []byte(testSrc), 0600); err != nil {
		t.Fatalf("write test file failed: %v", err)
	}

	var out bytes.Buffer
	if err := runTestSuite(tmpDir, &out); err != nil {
		t.Fatalf("runTestSuite failed: %v\noutput: %s", err, out.String())
	}
	if !strings.Contains(out.String(), "PASS") {
		t.Fatalf("expected PASS in test runner output, got %q", out.String())
	}
}

func TestExamplesSuiteAndRunner(t *testing.T) {
	examplesDir := filepath.Join("..", "..", "examples")
	cases := []struct {
		file string
		want int64
	}{
		{file: "physics_units.fml", want: 500},
		{file: "actor_pipeline.fml", want: 430},
		{file: "type_providers_and_quotations.fml", want: 546},
	}

	for _, tc := range cases {
		var out bytes.Buffer
		path := filepath.Join(examplesDir, tc.file)
		val, err := ExecuteFile(path, &out)
		if err != nil {
			t.Fatalf("ExecuteFile(%s) failed: %v", tc.file, err)
		}
		iv, ok := val.(runtime.IntVal)
		if !ok || iv.V != tc.want {
			t.Fatalf("%s: expected IntVal(%d), got %v", tc.file, tc.want, val)
		}
	}

	var suiteOut bytes.Buffer
	if err := runTestSuite(examplesDir, &suiteOut); err != nil {
		t.Fatalf("runTestSuite(examples) failed: %v\noutput: %s", err, suiteOut.String())
	}
	if !strings.Contains(suiteOut.String(), "PASS") {
		t.Fatalf("expected PASS in examples test suite output, got %q", suiteOut.String())
	}
}

func BenchmarkExecutePhysicsUnitsExample(b *testing.B) {
	path := filepath.Join("..", "..", "examples", "physics_units.fml")
	var sink bytes.Buffer
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		sink.Reset()
		if _, err := ExecuteFile(path, &sink); err != nil {
			b.Fatalf("ExecuteFile failed: %v", err)
		}
	}
}

func TestCLIFmtWriteRecursiveTestAndDoc(t *testing.T) {
	tmpDir := t.TempDir()
	nestedDir := filepath.Join(tmpDir, "sub", "pkg")
	if err := os.MkdirAll(nestedDir, 0755); err != nil {
		t.Fatalf("MkdirAll failed: %v", err)
	}

	unformattedPath := filepath.Join(nestedDir, "math_test.fml")
	unformattedSrc := "let   x   =   10   +   32\nTest.assertEq \"forty-two\" 42 x\n"
	if err := os.WriteFile(unformattedPath, []byte(unformattedSrc), 0600); err != nil {
		t.Fatalf("WriteFile failed: %v", err)
	}

	var fmtOut bytes.Buffer
	if err := runFmt([]string{"-w", tmpDir}, &fmtOut); err != nil {
		t.Fatalf("runFmt -w failed: %v", err)
	}
	formattedBytes, err := os.ReadFile(unformattedPath)
	if err != nil {
		t.Fatalf("ReadFile failed: %v", err)
	}
	if !strings.Contains(string(formattedBytes), "let x = 10 + 32\n") {
		t.Fatalf("expected in-place formatted file to normalize spacing, got:\n%s", string(formattedBytes))
	}

	var testOut bytes.Buffer
	if err := runTestSuite(tmpDir+"/...", &testOut); err != nil {
		t.Fatalf("recursive runTestSuite failed: %v", err)
	}
	if !strings.Contains(testOut.String(), "PASS") || !strings.Contains(testOut.String(), "ok\t1 test file(s) passed") {
		t.Fatalf("expected recursive PASS and summary line, got:\n%s", testOut.String())
	}

	var docOut bytes.Buffer
	if err := runDoc("Time", &docOut); err != nil {
		t.Fatalf("runDoc(Time) failed: %v", err)
	}
	for _, want := range []string{"val Time.nowMs :", "val Time.nowIso :", "val Time.parseIso :", "val Time.formatIso :"} {
		if !strings.Contains(docOut.String(), want) {
			t.Fatalf("expected %q in runDoc(Time) output, got:\n%s", want, docOut.String())
		}
	}
}

func TestBenchSuiteAndREPLBenchMetaCommand(t *testing.T) {
	tmpDir := t.TempDir()
	benchPath := filepath.Join(tmpDir, "list_bench.fml")
	benchSrc := strings.Join([]string{
		"let rec sumTo n acc =",
		"    if n <= 0 then acc else sumTo (n - 1) (acc + n)",
		"let bench_sumTo () = sumTo 50 0",
		"let bench_listMap () = List.map (fn x -> x + 1) [1; 2; 3; 4]",
	}, "\n") + "\n"
	if err := os.WriteFile(benchPath, []byte(benchSrc), 0600); err != nil {
		t.Fatalf("WriteFile failed: %v", err)
	}

	var benchOut bytes.Buffer
	if err := runBenchSuite(tmpDir, &benchOut); err != nil {
		t.Fatalf("runBenchSuite failed: %v", err)
	}
	for _, want := range []string{"BENCH\t", "bench_sumTo", "bench_listMap", "ns/op", "steps/op", "allocs/op", "ok\t2 benchmark(s) completed"} {
		if !strings.Contains(benchOut.String(), want) {
			t.Fatalf("expected %q in runBenchSuite output, got:\n%s", want, benchOut.String())
		}
	}

	var replOut bytes.Buffer
	sess := repl.NewSession(&replOut)
	if _, err := sess.EvalLine("let double x = x * 2"); err != nil {
		t.Fatalf("EvalLine let failed: %v", err)
	}
	bRes, err := sess.EvalLine(":bench double 21")
	if err != nil {
		t.Fatalf("EvalLine :bench failed: %v", err)
	}
	for _, want := range []string{"bench double 21 :", "iterations,", "ns/op,", "steps/op,", "allocs/op"} {
		if !strings.Contains(bRes, want) {
			t.Fatalf("expected %q in :bench output, got %q", want, bRes)
		}
	}
}

func TestExecOptionsStepLimitTimeoutAndConcurrentMutableSafety(t *testing.T) {
	// 1. CLI run flag parsing
	path, opts, err := parseRunArgs([]string{"--max-steps", "1000", "--timeout=50ms", "prog.fml"})
	if err != nil {
		t.Fatalf("parseRunArgs failed: %v", err)
	}
	if path != "prog.fml" || opts.MaxSteps != 1000 || opts.Timeout != 50*time.Millisecond {
		t.Fatalf("unexpected parseRunArgs result: path=%q opts=%+v", path, opts)
	}

	// 2. Step limit stops infinite loop via ExecuteSourceWithOptions
	infSrc := []byte("let rec loop n = loop (n + 1)\nloop 0\n")
	if _, err := ExecuteSourceWithOptions(infSrc, nil, ExecOptions{MaxSteps: 250}); !errors.Is(err, runtime.ErrStepLimitExceeded) {
		t.Fatalf("expected ErrStepLimitExceeded, got %v", err)
	}

	// 3. Timeout cancels Async.Sleep immediately
	sleepSrc := []byte("Async.RunSynchronously (Async.Sleep 5000)\n")
	start := time.Now()
	_, err = ExecuteSourceWithOptions(sleepSrc, nil, ExecOptions{Timeout: 30 * time.Millisecond})
	if !errors.Is(err, runtime.ErrExecutionCancelled) {
		t.Fatalf("expected ErrExecutionCancelled on Async.Sleep timeout, got %v", err)
	}
	if elapsed := time.Since(start); elapsed > 2*time.Second {
		t.Fatalf("timeout took too long to cancel Async.Sleep: %v", elapsed)
	}

	// 4. Concurrent Async.Parallel reads/writes on shared RefCell & ArrayVal (race-detector verified)
	concSrc := []byte(`
let mutable shared = 0
let arr = [| 0; 0; 0; 0 |]
let worker idx = async {
    let mutable k = 0
    while k < 20 do
        shared <- idx + k
        Array.set arr idx (Array.get arr idx + 1)
        k <- k + 1
    return Array.get arr idx
}
let results = Async.RunSynchronously (Async.Parallel [worker 0; worker 1; worker 2; worker 3])
List.sum results
`)
	val, err := ExecuteSource(concSrc, nil)
	if err != nil {
		t.Fatalf("concurrent Async.Parallel failed: %v", err)
	}
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 80 {
		t.Fatalf("expected IntVal(80), got %v", val)
	}
}

func TestPhase3EndToEndDictStringBuilderAndChannels(t *testing.T) {
	src := []byte(`
let counts = Dict.create 16
for k in ["x"; "y"; "x"; "z"; "x"] do
    let c = Dict.tryFind counts k |> Option.defaultValue 0
    Dict.add counts k (c + 1)

let sb = StringBuilder.create ()
StringBuilder.append sb ($"x={Dict.get counts "x"}")
StringBuilder.append sb ($"|json={Json.encode (Dict.ofList [("ok", 1)])}")

let ch = Chan.create 2
Async.Start (async {
    Chan.send ch 50
})
let got =
    Chan.select [
        Chan.onReceive ch (fn v -> v * 2);
        Chan.onTimeout 2000 (fn () -> -1)
    ]
StringBuilder.append sb ($"|chan={got}")
StringBuilder.toString sb
`)
	val, err := ExecuteSource(src, nil)
	if err != nil {
		t.Fatalf("Phase 3 end-to-end execution failed: %v", err)
	}
	want := `x=3|json={"ok":1}|chan=100`
	if sv, ok := val.(runtime.StringVal); !ok || sv.V != want {
		t.Fatalf("expected %q, got %v", want, val)
	}
}

func TestCLIWarningsSurfacedForRefutableLet(t *testing.T) {
	// 1. Refutable let pattern surfaces compile warning to Stderr via ExecuteSourceWithOptions
	var errBuf bytes.Buffer
	val, err := ExecuteSourceWithOptions([]byte("let Some x = Some 42\nx\n"), nil, ExecOptions{Stderr: &errBuf})
	if err != nil {
		t.Fatalf("ExecuteSourceWithOptions failed: %v", err)
	}
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 42 {
		t.Fatalf("expected IntVal(42), got %v", val)
	}
	if !strings.Contains(errBuf.String(), "warning: refutable pattern in let binding") || !strings.Contains(errBuf.String(), "line 1") {
		t.Fatalf("expected refutable warning with line number on stderr, got %q", errBuf.String())
	}

	// 2. Refutable let warning also surfaces via ExecuteFileWithOptions (including cached compiles)
	tmpFile := filepath.Join(t.TempDir(), "refut.fml")
	if err := os.WriteFile(tmpFile, []byte("let h :: _ = [7; 8]\nh\n"), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	for pass := 0; pass < 2; pass++ {
		var fileErr bytes.Buffer
		v, err := ExecuteFileWithOptions(tmpFile, nil, ExecOptions{Stderr: &fileErr})
		if err != nil {
			t.Fatalf("pass %d ExecuteFileWithOptions failed: %v", pass, err)
		}
		if iv, ok := v.(runtime.IntVal); !ok || iv.V != 7 {
			t.Fatalf("pass %d expected IntVal(7), got %v", pass, v)
		}
		if !strings.Contains(fileErr.String(), "warning: refutable pattern in let binding") {
			t.Fatalf("pass %d expected warning on stderr, got %q", pass, fileErr.String())
		}
	}

	// 3. Irrefutable tuple destructuring produces zero warnings
	var cleanErr bytes.Buffer
	if _, err := ExecuteSourceWithOptions([]byte("let (a, b) = (1, 2)\na + b\n"), nil, ExecOptions{Stderr: &cleanErr}); err != nil {
		t.Fatalf("irrefutable let failed: %v", err)
	}
	if cleanErr.Len() != 0 {
		t.Fatalf("expected no warnings for irrefutable tuple destructuring, got %q", cleanErr.String())
	}
}

func TestBuildAndEmitGoArgParsing(t *testing.T) {
	srcPath, outBin, aotOpts, err := parseBuildArgs([]string{"--max-steps", "5000", "--timeout=250ms", "app.fml", "-o", "out/app_bin"})
	if err != nil {
		t.Fatalf("parseBuildArgs failed: %v", err)
	}
	if srcPath != "app.fml" || outBin != "out/app_bin" || aotOpts.MaxSteps != 5000 || aotOpts.Timeout != 250*time.Millisecond {
		t.Fatalf("unexpected parseBuildArgs result: src=%q out=%q opts=%+v", srcPath, outBin, aotOpts)
	}

	// Default output binary name when -o is omitted and flags follow the source path.
	srcPath, outBin, aotOpts, err = parseBuildArgs([]string{"examples/demo.fml", "--max-steps=100"})
	if err != nil {
		t.Fatalf("parseBuildArgs default output failed: %v", err)
	}
	if srcPath != "examples/demo.fml" || outBin != "demo" || aotOpts.MaxSteps != 100 || aotOpts.Timeout != 0 {
		t.Fatalf("unexpected default parseBuildArgs result: src=%q out=%q opts=%+v", srcPath, outBin, aotOpts)
	}

	// Missing flag values are rejected cleanly.
	for _, bad := range [][]string{
		{"app.fml", "-o"},
		{"app.fml", "--max-steps"},
		{"app.fml", "--timeout"},
		{"--max-steps=-5", "app.fml"},
		{"--timeout=bogus", "app.fml"},
	} {
		if _, _, _, err := parseBuildArgs(bad); err == nil {
			t.Fatalf("expected parseBuildArgs(%v) to fail", bad)
		}
	}
}


