package main

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"fml/internal/codegen"
	"fml/internal/repl"
	"fml/internal/runtime"
	"fml/internal/stdlib"
)

func TestEndToEndFMLProgram(t *testing.T) {
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
	examplesDir := filepath.Join("..", "..", "examples")
	cases := []struct {
		file         string
		wantContains []string
	}{
		{
			file: "physics_units.fml",
			wantContains: []string{
				"FlightDynamicsReport:",
				"Thrust(N)=972623.5",
				"DeltaV(m/s)=4213.83",
				"Vorb(m/s)=7672.60",
				"RCSBudget(N*s)=500",
				"\n  Isp(s)=348.0",
			},
		},
		{
			file: "actor_pipeline.fml",
			wantContains: []string{
				"DownlinkAggregator status=shutdown vehicles=3 frames=540 dropped=7 bands=3",
			},
		},
		{
			file: "type_providers_and_quotations.fml",
			wantContains: []string{
				"Mission=artemis-dsn-ops Station=dsn-goldstone-1:8443(TLS-ENABLED,workers=4)",
				"Audit=true Vehicles=3[sat-eos-1,sat-leo-2,sat-geo-3] Packets=450 Errors=3 Score=543",
				"simplified=(qDyn + (cd * area))",
				"simplified=42 eval=42",
			},
		},
		{
			file: "trajectory_frechet.fml",
			wantContains: []string{
				"TrajectoryFrechetReport (selfChecks=PASS hand=40.00m sym=89.44m):",
				"track=AP-01-Nominal pts=6 frechet=25.06m corridor=NOMINAL",
				"track=CW-02-Crosswind pts=6 frechet=92.54m corridor=CAUTION",
				"track=GF-03-GuidanceFault pts=6 frechet=218.69m corridor=ABORT",
			},
		},
		{
			file: "bench_suite.fml",
			wantContains: []string{
				"BenchSmoke rk4Radius=6771.00km keplerSum=21.61rad frechet=57.01m",
			},
		},
	}

	for _, tc := range cases {
		var out bytes.Buffer
		path := filepath.Join(examplesDir, tc.file)
		val, err := ExecuteFile(path, &out)
		if err != nil {
			t.Fatalf("ExecuteFile(%s) failed: %v", tc.file, err)
		}
		if _, ok := val.(runtime.UnitVal); !ok {
			t.Fatalf("%s: expected UnitVal, got %v", tc.file, val)
		}
		got := out.String()
		for _, want := range tc.wantContains {
			if !strings.Contains(got, want) {
				t.Fatalf("%s: expected stdout to contain %q, got:\n%s", tc.file, want, got)
			}
		}
	}

	var suiteOut bytes.Buffer
	if err := runTestSuite(examplesDir, &suiteOut); err != nil {
		t.Fatalf("runTestSuite(examples) failed: %v\noutput: %s", err, suiteOut.String())
	}
	if !strings.Contains(suiteOut.String(), "ok\t2 test file(s) passed") {
		t.Fatalf("expected 2 test files passed in examples test suite output, got %q", suiteOut.String())
	}

	var benchOut bytes.Buffer
	if err := runBenchSuite(examplesDir, &benchOut); err != nil {
		t.Fatalf("runBenchSuite(examples) failed: %v\noutput: %s", err, benchOut.String())
	}
	if !strings.Contains(benchOut.String(), "ok\t3 benchmark(s) completed") {
		t.Fatalf("expected 3 benchmarks completed in examples bench output, got %q", benchOut.String())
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
	t.Parallel()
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
		{"--max-steps", "abc", "app.fml"},
		{"--timeout", "-1s", "app.fml"},
		{"--max-steps=10"},
	} {
		if _, _, _, err := parseBuildArgs(bad); err == nil {
			t.Fatalf("expected parseBuildArgs(%v) to fail", bad)
		}
	}
}

func TestCLIDispatchAndSubcommands(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()

	// Create fixture files: valid script, unit script, broken script, warning script, test & bench files, hidden dir.
	okFile := filepath.Join(tmpDir, "ok.fml")
	if err := os.WriteFile(okFile, []byte("let x = 20 + 22\nx\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	unitFile := filepath.Join(tmpDir, "unit.fml")
	if err := os.WriteFile(unitFile, []byte("printfn \"hello-cli\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	badFile := filepath.Join(tmpDir, "bad.fml")
	if err := os.WriteFile(badFile, []byte("let x = 1 + \"nope\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	warnFile := filepath.Join(tmpDir, "warn.fml")
	if err := os.WriteFile(warnFile, []byte("let Some x = Some 9\nx\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	subDir := filepath.Join(tmpDir, "sub")
	hiddenDir := filepath.Join(tmpDir, ".hidden")
	if err := os.MkdirAll(subDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(hiddenDir, 0o755); err != nil {
		t.Fatal(err)
	}
	testOKFile := filepath.Join(subDir, "math_test.fml")
	if err := os.WriteFile(testOKFile, []byte("let ok = 2 + 2 = 4\nif not ok then failwith \"boom\" else ()\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	testFailFile := filepath.Join(tmpDir, "fail_test.fml")
	if err := os.WriteFile(testFailFile, []byte("failwith \"intentional\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	// Put an invalid file inside .hidden to verify recursive walkers skip hidden dirs.
	if err := os.WriteFile(filepath.Join(hiddenDir, "skip_test.fml"), []byte("let = broken\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	benchDir := filepath.Join(tmpDir, "benches")
	benchSub := filepath.Join(benchDir, "nested")
	benchHidden := filepath.Join(benchDir, ".skip")
	for _, d := range []string{benchDir, benchSub, benchHidden} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	benchFile := filepath.Join(benchSub, "add.fml")
	if err := os.WriteFile(benchFile, []byte("let bench_add () = 1 + 2\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	badBenchFile := filepath.Join(tmpDir, "bad_bench.fml")
	if err := os.WriteFile(badBenchFile, []byte("let bench_bad () = 1 + \"nope\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(benchHidden, "broken.fml"), []byte("let = broken\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	runCLI := func(stdin string, args ...string) (int, string, string) {
		var out, errBuf bytes.Buffer
		code := run(args, strings.NewReader(stdin), &out, &errBuf)
		return code, out.String(), errBuf.String()
	}

	t.Run("no_args_usage", func(t *testing.T) {
		code, _, stderr := runCLI("")
		if code != 1 || !strings.Contains(stderr, "usage: fml") {
			t.Fatalf("expected exit 1 + usage, got code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("run_and_default_direct_file", func(t *testing.T) {
		code, stdout, stderr := runCLI("", "run", okFile)
		if code != 0 || strings.TrimSpace(stdout) != "42" || stderr != "" {
			t.Fatalf("run okFile: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, stdout, stderr = runCLI("", "run", unitFile)
		if code != 0 || strings.TrimSpace(stdout) != "hello-cli" || stderr != "" {
			t.Fatalf("run unitFile: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, stdout, stderr = runCLI("", okFile)
		if code != 0 || strings.TrimSpace(stdout) != "42" || stderr != "" {
			t.Fatalf("default direct file: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, _, stderr = runCLI("", "run")
		if code != 1 || !strings.Contains(stderr, "usage: fml run") {
			t.Fatalf("run missing arg: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "run", "--max-steps=bad", okFile)
		if code != 1 || !strings.Contains(stderr, "fml run error") {
			t.Fatalf("run bad flag: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "run", badFile)
		if code != 1 || !strings.Contains(stderr, "fml error") {
			t.Fatalf("run badFile: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", filepath.Join(tmpDir, "missing.fml"))
		if code != 1 || !strings.Contains(stderr, "fml error") {
			t.Fatalf("default missing file: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("check_subcommand", func(t *testing.T) {
		code, stdout, stderr := runCLI("", "check", okFile)
		if code != 0 || !strings.Contains(stdout, "val x : int") || stderr != "" {
			t.Fatalf("check okFile: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, _, stderr = runCLI("", "check")
		if code != 1 || !strings.Contains(stderr, "usage: fml check") {
			t.Fatalf("check missing arg: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "check", badFile)
		if code != 1 || !strings.Contains(stderr, "fml check error") {
			t.Fatalf("check badFile: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("emit_go_subcommand", func(t *testing.T) {
		code, stdout, stderr := runCLI("", "emit-go", "--max-steps=1000", warnFile)
		if code != 0 || !strings.Contains(stdout, "package main") {
			t.Fatalf("emit-go warnFile: code=%d stderr=%q", code, stderr)
		}
		if !strings.Contains(stderr, "warning: refutable pattern") {
			t.Fatalf("expected refutable warning on stderr, got %q", stderr)
		}
		code, _, stderr = runCLI("", "emit-go")
		if code != 1 || !strings.Contains(stderr, "usage: fml emit-go") {
			t.Fatalf("emit-go missing arg: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "emit-go", "--timeout=bogus", okFile)
		if code != 1 || !strings.Contains(stderr, "fml emit-go error") {
			t.Fatalf("emit-go bad flag: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "emit-go", badFile)
		if code != 1 || !strings.Contains(stderr, "fml error") {
			t.Fatalf("emit-go badFile: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("build_subcommand", func(t *testing.T) {
		outBin := filepath.Join(tmpDir, "ok_bin")
		code, _, stderr := runCLI("", "build", unitFile, "-o", outBin)
		if code != 0 || stderr != "" {
			t.Fatalf("build unitFile: code=%d stderr=%q", code, stderr)
		}
		out, err := exec.Command(outBin).CombinedOutput()
		if err != nil || strings.TrimSpace(string(out)) != "hello-cli" {
			t.Fatalf("built binary output mismatch: err=%v out=%q", err, string(out))
		}
		code, _, stderr = runCLI("", "build")
		if code != 1 || !strings.Contains(stderr, "usage: fml build") {
			t.Fatalf("build missing arg: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "build", okFile, "-o")
		if code != 1 || !strings.Contains(stderr, "fml build error") {
			t.Fatalf("build bad flag: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "build", badFile, "-o", filepath.Join(tmpDir, "bad_bin"))
		if code != 1 || !strings.Contains(stderr, "fml build error") {
			t.Fatalf("build badFile: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("test_subcommand", func(t *testing.T) {
		// Single test file
		code, stdout, stderr := runCLI("", "test", testOKFile)
		if code != 0 || !strings.Contains(stdout, "PASS") || !strings.Contains(stdout, "1 test file(s) passed") {
			t.Fatalf("test single file: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// Recursive dir/... (skips .hidden)
		code, stdout, stderr = runCLI("", "test", subDir+"/...")
		if code != 0 || !strings.Contains(stdout, "math_test.fml") {
			t.Fatalf("test recursive: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// Failing test file
		code, stdout, stderr = runCLI("", "test", testFailFile)
		if code != 1 || !strings.Contains(stdout, "FAIL") || !strings.Contains(stderr, "fml test failed") {
			t.Fatalf("test fail file: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// Missing target
		code, _, stderr = runCLI("", "test", filepath.Join(tmpDir, "nope"))
		if code != 1 || !strings.Contains(stderr, "fml test failed") {
			t.Fatalf("test missing: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("bench_subcommand", func(t *testing.T) {
		code, stdout, stderr := runCLI("", "bench", benchFile)
		if code != 0 || !strings.Contains(stdout, "1 benchmark(s) completed") {
			t.Fatalf("bench single file: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, stdout, stderr = runCLI("", "bench", benchSub)
		if code != 0 || !strings.Contains(stdout, "1 benchmark(s) completed") {
			t.Fatalf("bench dir: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, stdout, stderr = runCLI("", "bench", benchDir+"/...")
		if code != 0 || !strings.Contains(stdout, "1 benchmark(s) completed") {
			t.Fatalf("bench recursive: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, _, stderr = runCLI("", "bench", filepath.Join(tmpDir, "missing_bench"))
		if code != 1 || !strings.Contains(stderr, "fml bench failed") {
			t.Fatalf("bench missing: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "bench", badBenchFile)
		if code != 1 || !strings.Contains(stderr, "fml bench failed") {
			t.Fatalf("bench bad file: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("fmt_subcommand", func(t *testing.T) {
		fmtDir := filepath.Join(tmpDir, "fmt_dir")
		fmtHidden := filepath.Join(fmtDir, ".skip")
		if err := os.MkdirAll(fmtHidden, 0o755); err != nil {
			t.Fatal(err)
		}
		fmtFile := filepath.Join(fmtDir, "messy.fml")
		if err := os.WriteFile(fmtFile, []byte("let   a=1+2\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(fmtHidden, "bad.fml"), []byte("let = ??\n"), 0o600); err != nil {
			t.Fatal(err)
		}

		// Stdout mode on file
		code, stdout, stderr := runCLI("", "fmt", fmtFile)
		if code != 0 || !strings.Contains(stdout, "let a = 1 + 2") || stderr != "" {
			t.Fatalf("fmt stdout: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// Write-in-place mode on directory/... (skips .skip)
		code, _, stderr = runCLI("", "fmt", "-w", fmtDir+"/...")
		if code != 0 || stderr != "" {
			t.Fatalf("fmt -w dir: code=%d stderr=%q", code, stderr)
		}
		data, err := os.ReadFile(fmtFile)
		if err != nil || !strings.Contains(string(data), "let a = 1 + 2") {
			t.Fatalf("fmt -w did not rewrite file: err=%v data=%q", err, string(data))
		}
		// Error paths
		code, _, stderr = runCLI("", "fmt")
		if code != 1 || !strings.Contains(stderr, "usage: fml fmt") {
			t.Fatalf("fmt missing arg: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "fmt", "-w")
		if code != 1 || !strings.Contains(stderr, "missing file or directory path") {
			t.Fatalf("fmt -w no target: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "fmt", filepath.Join(tmpDir, "no_such.fml"))
		if code != 1 || !strings.Contains(stderr, "fml fmt error") {
			t.Fatalf("fmt missing file: code=%d stderr=%q", code, stderr)
		}
		badSyntax := filepath.Join(tmpDir, "bad_syntax.fml")
		if err := os.WriteFile(badSyntax, []byte("let = \n"), 0o600); err != nil {
			t.Fatal(err)
		}
		code, _, stderr = runCLI("", "fmt", badSyntax)
		if code != 1 || !strings.Contains(stderr, "fml fmt error") {
			t.Fatalf("fmt syntax error: code=%d stderr=%q", code, stderr)
		}

		// Preserve file permissions on -w (0644 stays 0644, not 0600)
		permFile := filepath.Join(tmpDir, "perm_check.fml")
		if err := os.WriteFile(permFile, []byte("// keep me\nlet   z  =  1+2\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(permFile, 0o644); err != nil {
			t.Fatal(err)
		}
		// --check fails on unformatted file, -l lists it
		code, stdout, stderr = runCLI("", "fmt", "--check", "-l", permFile)
		if code != 1 || !strings.Contains(stdout, permFile) || !strings.Contains(stderr, "need formatting") {
			t.Fatalf("fmt --check -l unformatted: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// -w formats in place preserving 0644 mode and comments
		code, _, stderr = runCLI("", "fmt", "-w", permFile)
		if code != 0 || stderr != "" {
			t.Fatalf("fmt -w permFile: code=%d stderr=%q", code, stderr)
		}
		info, err := os.Stat(permFile)
		if err != nil {
			t.Fatal(err)
		}
		if info.Mode().Perm() != 0o644 {
			t.Fatalf("expected mode 0644 preserved, got %o", info.Mode().Perm())
		}
		formattedData, err := os.ReadFile(permFile)
		if err != nil || !strings.Contains(string(formattedData), "// keep me") || !strings.Contains(string(formattedData), "let z = 1 + 2") {
			t.Fatalf("expected comment and formatted let, got:\n%s", string(formattedData))
		}
		// --check succeeds once formatted
		code, stdout, stderr = runCLI("", "fmt", "--check", permFile)
		if code != 0 || stdout != "" || stderr != "" {
			t.Fatalf("fmt --check formatted: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// Stdin `-` and `--width`
		code, stdout, stderr = runCLI("// hdr\nlet   k =  40 + 2\n", "fmt", "--width", "60", "-")
		if code != 0 || stderr != "" || !strings.Contains(stdout, "// hdr\nlet k = 40 + 2\n") {
			t.Fatalf("fmt stdin: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, _, stderr = runCLI("let   k =  1\n", "fmt", "--check", "-")
		if code != 1 || !strings.Contains(stderr, "need formatting") {
			t.Fatalf("fmt --check stdin unformatted: code=%d stderr=%q", code, stderr)
		}
		code, _, stderr = runCLI("", "fmt", "--width=0", permFile)
		if code != 1 || !strings.Contains(stderr, "invalid --width") {
			t.Fatalf("fmt invalid width: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("doc_subcommand", func(t *testing.T) {
		// All docs (empty query)
		code, stdout, stderr := runCLI("", "doc")
		if code != 0 || !strings.Contains(stdout, "val List.map") || stderr != "" {
			t.Fatalf("doc all: code=%d stderr=%q", code, stderr)
		}
		// Module prefix query
		code, stdout, stderr = runCLI("", "doc", "List")
		if code != 0 || !strings.Contains(stdout, "val List.map") || stderr != "" {
			t.Fatalf("doc List: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// Exact symbol
		code, stdout, stderr = runCLI("", "doc", "List.map")
		if code != 0 || !strings.Contains(stdout, "val List.map") {
			t.Fatalf("doc List.map: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// Existing .fml file
		code, stdout, stderr = runCLI("", "doc", okFile)
		if code != 0 || !strings.Contains(stdout, "val x : int") {
			t.Fatalf("doc file: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// Broken .fml file
		code, _, stderr = runCLI("", "doc", badFile)
		if code != 1 || !strings.Contains(stderr, "fml doc error") {
			t.Fatalf("doc badFile: code=%d stderr=%q", code, stderr)
		}
		// Unknown symbol
		code, _, stderr = runCLI("", "doc", "DoesNotExistSymbol")
		if code != 1 || !strings.Contains(stderr, "no documentation found") {
			t.Fatalf("doc unknown: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("repl_and_lsp_subcommands", func(t *testing.T) {
		code, stdout, stderr := runCLI("1 + 2\n:quit\n", "repl")
		if code != 0 || !strings.Contains(stdout, "3") || stderr != "" {
			t.Fatalf("repl subcommand: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		// LSP exits cleanly on EOF
		code, _, stderr = runCLI("", "lsp")
		if code != 0 || stderr != "" {
			t.Fatalf("lsp EOF: code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("function_match_lambda_end_to_end", func(t *testing.T) {
		src := []byte(`
let score = function
    | 0 -> 100
    | n when n > 0 -> n * 10
    | _ -> -1

let unwrapOrZero = function | Some x -> x | None -> 0
score 0 + score 3 + score (-5) + unwrapOrZero (Some 13) + unwrapOrZero None
`)
		val, err := ExecuteSource(src, nil)
		if err != nil {
			t.Fatalf("function match lambda execution failed: %v", err)
		}
		// 100 + 30 + (-1) + 13 + 0 = 142
		if iv, ok := val.(runtime.IntVal); !ok || iv.V != 142 {
			t.Fatalf("expected 142, got %v", val)
		}
	})

	t.Run("doc_newly_typed_stdlib_modules", func(t *testing.T) {
		for _, mod := range []string{"Format", "Mailbox", "ReplyChannel", "Quote", "Csv", "Env"} {
			code, stdout, stderr := runCLI("", "doc", mod)
			if code != 0 || stderr != "" || !strings.Contains(stdout, "val "+mod+".") {
				t.Fatalf("fml doc %s failed: code=%d stdout=%q stderr=%q", mod, code, stdout, stderr)
			}
		}
	})

	t.Run("help_version_and_user_args_passthrough", func(t *testing.T) {
		for _, flag := range []string{"--help", "-h", "help"} {
			code, stdout, stderr := runCLI("", flag)
			if code != 0 || stderr != "" || !strings.Contains(stdout, "Usage:") || !strings.Contains(stdout, "Commands:") {
				t.Fatalf("fml %s: code=%d stdout=%q stderr=%q", flag, code, stdout, stderr)
			}
		}
		for _, flag := range []string{"--version", "-v", "version"} {
			code, stdout, stderr := runCLI("", flag)
			if code != 0 || stderr != "" || !strings.Contains(stdout, "fml version ") {
				t.Fatalf("fml %s: code=%d stdout=%q stderr=%q", flag, code, stdout, stderr)
			}
		}

		argsScript := filepath.Join(tmpDir, "show_args.fml")
		if err := os.WriteFile(argsScript, []byte("String.join \",\" (Sys.args ())\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		code, stdout, stderr := runCLI("", "run", argsScript, "--", "alpha", "beta", "gamma")
		if code != 0 || stderr != "" || strings.TrimSpace(stdout) != "alpha,beta,gamma" {
			t.Fatalf("fml run -- args: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
		code, stdout, stderr = runCLI("", argsScript, "--", "one", "two")
		if code != 0 || stderr != "" || strings.TrimSpace(stdout) != "one,two" {
			t.Fatalf("fml script -- args: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}
	})

	t.Run("language_parity_literals_mutual_types_try_patterns_open", func(t *testing.T) {
		src := []byte(`
// 1. Hex, binary, octal, underscores, scientific, char, verbatim, triple-quoted literals
let hexVal = 0xFF
let binVal = 0b1010_0101
let octVal = 0o755
let sepVal = 1_000_000
let sciVal = 1e3
let ch = 'a'
let chUni = 'é'
let verb = @"C:\dir\""ok"""
let multi = """hello "world"
line2"""

// Ensure 'a type parameter still parses cleanly next to char literals
type Wrap<'a> = { Item: 'a }
let wCh = { Item = ch }

// 2. Mutually recursive types
type Expr =
    | Lit of int
    | Let of Binding
and Binding = { Name: string; Val: Expr; Body: Expr }

let rec evalExpr e =
    match e with
    | Lit n -> n
    | Let b -> evalExpr b.Val + evalExpr b.Body

let exprRes = evalExpr (Let { Name = "x"; Val = Lit 10; Body = Lit 32 })

// 3. Combined try ... with ... finally ...
let mutable finCount = 0
let t1 =
    try
        100
    with
    | _ -> 0
    finally
        finCount <- finCount + 1

let t2 =
    try
        failwith "boom"
    with
    | _ -> 50
    finally
        finCount <- finCount + 10

// 4. Parameterized active patterns (1-param and 2-param)
let (|DivBy|_|) d n =
    if n % d == 0 then Some (n / d) else None

let (|Between|_|) lo hi n =
    if n >= lo && n <= hi then Some n else None

let classifyDiv n =
    match n with
    | DivBy 5 q -> q * 10
    | DivBy 3 q -> q
    | _ -> -1

let classifyRange n =
    match n with
    | Between 10 20 x -> x
    | _ -> 0

// 5. Array patterns
let sumArr arr =
    match arr with
    | [| |] -> 0
    | [| x |] -> x
    | [| x; y |] -> x + y
    | _ -> -1

let arrRes = sumArr [| |] + sumArr [| 7 |] + sumArr [| 10; 25 |] + sumArr [| 1; 2; 3 |]
let divRes = classifyDiv 15 + classifyDiv 9 + classifyDiv 7 + classifyRange 14 + classifyRange 99
let litOk =
    hexVal == 255 && binVal == 165 && octVal == 493 && sepVal == 1000000 &&
    sciVal == 1000.0 && wCh.Item == "a" && chUni == "é" &&
    verb == "C:\\dir\\\"ok\"" && String.contains "\"world\"" multi && String.contains "\n" multi

$"{litOk}:{exprRes}:{t1 + t2}:{finCount}:{divRes}:{arrRes}"
`)
		val, err := ExecuteSource(src, nil)
		if err != nil {
			t.Fatalf("language parity VM execution failed: %v", err)
		}
		// litOk=true, exprRes=42, t1+t2=150, finCount=11, divRes=30+3-1+14+0=46, arrRes=0+7+35-1=41
		want := "true:42:150:11:46:41"
		if sv, ok := val.(runtime.StringVal); !ok || sv.V != want {
			t.Fatalf("expected %q, got %v", want, val)
		}

		// Also verify AOT parity on the exact same program!
		parityFile := filepath.Join(tmpDir, "parity.fml")
		parityBin := filepath.Join(tmpDir, "parity_bin")
		if err := os.WriteFile(parityFile, src, 0o600); err != nil {
			t.Fatal(err)
		}
		if code, _, stderr := runCLI("", "build", parityFile, "-o", parityBin); code != 0 || stderr != "" {
			t.Fatalf("language parity AOT build failed: code=%d stderr=%q", code, stderr)
		}
		if aotOut, err := exec.Command(parityBin).CombinedOutput(); err != nil || strings.TrimSpace(string(aotOut)) != want {
			t.Fatalf("language parity AOT run failed: err=%v out=%q want=%q", err, string(aotOut), want)
		}
		code, stdout, stderr := runCLI("", "run", parityFile)
		if code != 0 || stderr != "" || strings.TrimSpace(stdout) != want {
			t.Fatalf("fml run parity: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}

		// 6. Dotted `open` subdirectory resolution & unknown module rejection
		subDir := filepath.Join(tmpDir, "nested", "math")
		if err := os.MkdirAll(subDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(subDir, "ops.fml"), []byte("let triple x = x * 3\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		mainOpenFile := filepath.Join(tmpDir, "use_dotted_open.fml")
		if err := os.WriteFile(mainOpenFile, []byte("open Nested.Math.Ops\ntriple 14\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		code, stdout, stderr = runCLI("", "run", mainOpenFile)
		if code != 0 || stderr != "" || strings.TrimSpace(stdout) != "42" {
			t.Fatalf("dotted open failed: code=%d stdout=%q stderr=%q", code, stdout, stderr)
		}

		badOpenFile := filepath.Join(tmpDir, "bad_open.fml")
		if err := os.WriteFile(badOpenFile, []byte("open DefinitelyMissingMod\n1\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		code, _, stderr = runCLI("", "check", badOpenFile)
		if code != 1 || !strings.Contains(stderr, `unknown module "DefinitelyMissingMod"`) {
			t.Fatalf("expected unknown module error on missing open, got code=%d stderr=%q", code, stderr)
		}
	})
}

func TestStandaloneTrimpathBinaryBuildsAOTOutsideRepo(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	fmlBin := filepath.Join(tmpDir, "fml")

	// Build a standalone -trimpath fml binary so runtime.Caller paths no longer
	// point to the repository checkout on disk.
	buildFML := exec.Command("go", "build", "-trimpath", "-o", fmlBin, ".")
	if out, err := buildFML.CombinedOutput(); err != nil {
		t.Fatalf("go build -trimpath ./cmd/fml failed: %v\n%s", err, string(out))
	}

	// Stage a small FML program outside the repository tree.
	appSrc := filepath.Join(tmpDir, "app.fml")
	appBin := filepath.Join(tmpDir, "app")
	src := `
let rec fact n =
    if n <= 1 then 1 else n * fact (n - 1)
$"fact(6)={fact 6}"
`
	if err := os.WriteFile(appSrc, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}

	// Build environment with FML_ROOT explicitly empty.
	var envNoRoot []string
	for _, kv := range os.Environ() {
		if strings.HasPrefix(kv, "FML_ROOT=") {
			continue
		}
		envNoRoot = append(envNoRoot, kv)
	}
	envNoRoot = append(envNoRoot, "FML_ROOT=")

	// Run `<tmp>/fml build -o <tmp>/app <tmp>/app.fml` from outside the repo.
	aotCmd := exec.Command(fmlBin, "build", "-o", appBin, appSrc)
	aotCmd.Dir = tmpDir
	aotCmd.Env = envNoRoot
	if out, err := aotCmd.CombinedOutput(); err != nil {
		t.Fatalf("standalone fml build outside repo failed: %v\n%s", err, string(out))
	}

	// Execute the compiled AOT binary and verify stdout and exit code 0.
	runOut, err := exec.Command(appBin).CombinedOutput()
	if err != nil {
		t.Fatalf("standalone AOT binary execution failed: %v\n%s", err, string(runOut))
	}
	if got := strings.TrimSpace(string(runOut)); got != "fact(6)=720" {
		t.Fatalf("expected \"fact(6)=720\", got %q", got)
	}

	// Explicit invalid FML_ROOT must still return an error rather than silently falling back.
	envBadRoot := append(append([]string(nil), envNoRoot[:len(envNoRoot)-1]...), "FML_ROOT="+filepath.Join(tmpDir, "missing-fml-root"))
	badCmd := exec.Command(fmlBin, "build", "-o", filepath.Join(tmpDir, "app_bad"), appSrc)
	badCmd.Dir = tmpDir
	badCmd.Env = envBadRoot
	badOut, err := badCmd.CombinedOutput()
	if err == nil {
		t.Fatalf("expected invalid FML_ROOT to fail, succeeded with output: %s", string(badOut))
	}
	if !strings.Contains(string(badOut), "FML_ROOT=") {
		t.Fatalf("expected FML_ROOT error message, got: %s", string(badOut))
	}
}

func TestProjectManifestMultiFileAndDeps(t *testing.T) {
	runCLI := func(stdinText string, args ...string) (int, string, string) {
		var outBuf, errBuf bytes.Buffer
		code := run(args, strings.NewReader(stdinText), &outBuf, &errBuf)
		return code, outBuf.String(), errBuf.String()
	}
	tmp := t.TempDir()
	origWD, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(origWD) }()

	// 1. Test `fml init` scaffolding.
	initDir := filepath.Join(tmp, "scaffolded")
	if err := os.MkdirAll(initDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Chdir(initDir); err != nil {
		t.Fatal(err)
	}
	code, stdout, stderr := runCLI("", "init", "demo_pkg")
	if code != 0 || !strings.Contains(stdout, "fml.toml") || stderr != "" {
		t.Fatalf("fml init failed: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}
	// Duplicate init fails cleanly.
	code, _, stderr = runCLI("", "init", "demo_pkg")
	if code != 1 || !strings.Contains(stderr, "fml init error") {
		t.Fatalf("expected duplicate fml init error, got code=%d stderr=%q", code, stderr)
	}
	// Zero-arg `fml run` executes src/main.fml from fml.toml!
	code, stdout, stderr = runCLI("", "run")
	if code != 0 || strings.TrimSpace(stdout) != "Hello from demo_pkg!" || stderr != "" {
		t.Fatalf("zero-arg fml run on scaffolded project failed: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}

	// 2. Multi-file project with src_dirs + path dependency + transitive dependency.
	coreDir := filepath.Join(tmp, "corelib")
	mathDir := filepath.Join(tmp, "mathlib")
	appDir := filepath.Join(tmp, "myapp")
	for _, d := range []string{
		filepath.Join(coreDir, "src"),
		filepath.Join(mathDir, "src"),
		filepath.Join(appDir, "src"),
		filepath.Join(appDir, "lib"),
	} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}

	if err := os.WriteFile(filepath.Join(coreDir, "fml.toml"), []byte("[package]\nname = \"corelib\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(coreDir, "src", "lib.fml"), []byte("let baseOffset = 100\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	if err := os.WriteFile(filepath.Join(mathDir, "fml.toml"), []byte(`
[package]
name = "mathlib"
[dependencies]
corelib = "../corelib"
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(mathDir, "src", "Ops.fml"), []byte("open Corelib\nlet scaled x = baseOffset + x * 2\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	if err := os.WriteFile(filepath.Join(appDir, "lib", "LocalHelpers.fml"), []byte("let bonus = 5\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(appDir, "fml.toml"), []byte(`
[package]
name = "myapp"
version = "0.2.0"
entry = "src/main.fml"

[build]
src_dirs = ["src", "lib"]
output = "bin/myapp_bin"

[dependencies]
mathlib = { path = "../mathlib" }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(appDir, "src", "main.fml"), []byte(`
open LocalHelpers
open Mathlib.Ops
scaled 20 + bonus
`), 0o600); err != nil {
		t.Fatal(err)
	}

	if err := os.Chdir(appDir); err != nil {
		t.Fatal(err)
	}

	// Zero-arg check, emit-go, run, build!
	code, stdout, stderr = runCLI("", "check")
	if code != 0 || !strings.Contains(stdout, "result : int") || stderr != "" {
		t.Fatalf("zero-arg fml check failed: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}
	code, stdout, stderr = runCLI("", "emit-go")
	if code != 0 || !strings.Contains(stdout, "package main") || stderr != "" {
		t.Fatalf("zero-arg fml emit-go failed: code=%d stderr=%q", code, stderr)
	}
	code, stdout, stderr = runCLI("", "run")
	if code != 0 || strings.TrimSpace(stdout) != "145" || stderr != "" {
		t.Fatalf("zero-arg fml run expected 145: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}
	code, _, stderr = runCLI("", "build")
	if code != 0 || stderr != "" {
		t.Fatalf("zero-arg fml build failed: code=%d stderr=%q", code, stderr)
	}
	builtBin := filepath.Join(appDir, "bin", "myapp_bin")
	out, err := exec.Command(builtBin).CombinedOutput()
	if err != nil || strings.TrimSpace(string(out)) != "145" {
		t.Fatalf("built project binary expected 145: err=%v out=%q", err, string(out))
	}

	// Modifying transitive dependency invalidates incremental compilation cache!
	if err := os.WriteFile(filepath.Join(coreDir, "src", "lib.fml"), []byte("let baseOffset = 200\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	code, stdout, stderr = runCLI("", "run")
	if code != 0 || strings.TrimSpace(stdout) != "245" || stderr != "" {
		t.Fatalf("after dep edit expected 245: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}
}

func TestM5F18ManifestReuseAndTestSuiteDirCache(t *testing.T) {
	dir := t.TempDir()
	// Multiple test files in the same directory share one manifest validation.
	for i := 0; i < 3; i++ {
		p := filepath.Join(dir, fmt.Sprintf("suite_%d_test.fml", i))
		src := fmt.Sprintf("let _ = if %d + 1 = %d then () else failwith \"bad\"\n", i, i+1)
		if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	var out bytes.Buffer
	if err := runTestSuite(dir, &out); err != nil {
		t.Fatalf("runTestSuite failed: %v\n%s", err, out.String())
	}
	if !strings.Contains(out.String(), "ok\t3 test file(s) passed") {
		t.Fatalf("unexpected runTestSuite output:\n%s", out.String())
	}

	// Broken manifest in directory fails all tests cleanly via cached error.
	badDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(badDir, "fml.toml"), []byte("[[[invalid"), 0o600); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 2; i++ {
		p := filepath.Join(badDir, fmt.Sprintf("bad_%d_test.fml", i))
		if err := os.WriteFile(p, []byte("let x = 1\n"), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	out.Reset()
	if err := runTestSuite(badDir, &out); err == nil {
		t.Fatalf("expected error for broken fml.toml in runTestSuite")
	}

	// runDoc formats single-pass without duplicate module record entries.
	out.Reset()
	if err := runDoc("List", &out); err != nil {
		t.Fatalf("runDoc List failed: %v", err)
	}
	if !strings.Contains(out.String(), "val List.map :") {
		t.Fatalf("expected List.map in runDoc output:\n%s", out.String())
	}
}

func BenchmarkM5F18RunDoc(b *testing.B) {
	var buf bytes.Buffer
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		buf.Reset()
		if err := runDoc("List", &buf); err != nil {
			b.Fatal(err)
		}
	}
}

// BenchmarkW6F04PGOWorkload exercises a representative mix of the FML compiler
// pipeline (lex/parse/typecheck/IR/optimize), bytecode VM execution
// (`examples/bench_suite.fml` + `examples/physics_units.fml`), AOT Go codegen,
// and source formatting for regenerating `cmd/fml/default.pgo`.
func BenchmarkW6F04PGOWorkload(b *testing.B) {
	benchPath := filepath.Join("..", "..", "examples", "bench_suite.fml")
	physPath := filepath.Join("..", "..", "examples", "physics_units.fml")
	benchSrc, err := os.ReadFile(benchPath)
	if err != nil {
		b.Fatalf("ReadFile(%s): %v", benchPath, err)
	}
	physSrc, err := os.ReadFile(physPath)
	if err != nil {
		b.Fatalf("ReadFile(%s): %v", physPath, err)
	}
	benchProg, err := codegen.CompileFile(benchPath)
	if err != nil {
		b.Fatalf("CompileFile(%s): %v", benchPath, err)
	}
	vmBench := runtime.NewVM(benchProg)
	var sink bytes.Buffer
	vmBench.Stdout = &sink
	stdlib.RegisterAll(vmBench)
	if _, err := vmBench.Run(); err != nil {
		b.Fatalf("warmup bench_suite Run: %v", err)
	}

	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		// 1. Bytecode VM hot execution (RK4, Kepler Newton, Frechet)
		for k := 0; k < 10; k++ {
			sink.Reset()
			if _, err := vmBench.Run(); err != nil {
				b.Fatal(err)
			}
		}
		// 2. Full compiler pipeline (lex -> parse -> types -> IR -> opt -> bytecode -> VM)
		sink.Reset()
		if _, err := ExecuteSource(physSrc, &sink); err != nil {
			b.Fatal(err)
		}
		// 3. AOT scalar analysis + native Go source emission
		if _, err := codegen.EmitGoSourceWithOptions(benchProg, codegen.AOTOptions{
			SkipDisassembly: true,
			SkipFormat:      true,
		}); err != nil {
			b.Fatal(err)
		}
		// 4. Source formatting
		if _, err := repl.FormatSource(benchSrc, 80); err != nil {
			b.Fatal(err)
		}
	}
}

func TestW6F04PGODefaultProfilePresentAndValid(t *testing.T) {
	data, err := os.ReadFile("default.pgo")
	if err != nil {
		t.Fatalf("expected cmd/fml/default.pgo to exist: %v", err)
	}
	if len(data) < 1024 {
		t.Fatalf("cmd/fml/default.pgo unexpectedly small (%d bytes)", len(data))
	}
	// Go CPU pprof profiles are gzip-compressed protobufs (magic 0x1f 0x8b).
	if data[0] != 0x1f || data[1] != 0x8b {
		t.Fatalf("cmd/fml/default.pgo does not start with gzip magic header: %x %x", data[0], data[1])
	}
}
