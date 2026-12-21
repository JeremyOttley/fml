package codegen

import (
	"bytes"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"testing/fstest"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/token"
	"fml/internal/types"
)

// compileFileUnoptimized lowers srcPath to IR without running ir.Optimize so
// white-box AOT codegen marker tests can inspect un-inlined function synthesis
// while BuildBinary still exercises the full optimized compilation pipeline.
func compileFileUnoptimized(srcPath string) (*ir.Program, error) {
	p, root, err := parser.ParseFile(srcPath, nil)
	if err != nil {
		return nil, err
	}
	baseDir := filepath.Dir(srcPath)
	chk := types.NewChecker(p.Arena, nil)
	chk.BaseDir = baseDir
	chk.AttachSource(p.Source(), p.Tokens())
	if _, err := chk.Infer(root); err != nil {
		return nil, err
	}
	return ir.LowerInDir(p.Arena, chk.Types, root, baseDir), nil
}

func TestAOTBuildAndRunNativeBinary(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "aot_app.fml")
	binPath := filepath.Join(tmpDir, "aot_app_bin")

	src := `
[<Measure>] type km
[<Measure>] type hr

let speed (d: float<km>) (t: float<hr>) = d / t

let safeDiv a b =
    if b == 0 then Error "div_by_zero" else Ok (a / b)

let calc = result {
    let! x = safeDiv 100 5
    let! y = safeDiv x 2
    return y + 7
}

let q = <@ 10 + 32 @>
let qVal = Quote.eval q

match calc with
| Ok v -> printfn (v + qVal)
| Error e -> printfn e
`
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}

	info, err := os.Stat(binPath)
	if err != nil || info.Size() == 0 {
		t.Fatalf("expected non-empty compiled binary at %s", binPath)
	}

	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}

	// calc = Ok ((100 / 5) / 2 + 7) = Ok 17; qVal = 42; 17 + 42 = 59
	got := strings.TrimSpace(string(out))
	if got != "59" {
		t.Fatalf("expected native binary output '59', got %q", got)
	}
}

func TestAOTZeroVMEvalFallbackAndFullOpcodeCoverage(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "full_aot.fml")
	binPath := filepath.Join(tmpDir, "full_aot_bin")

	src := `
type Shape = Circle of int | Rect of int * int | Point

let area s =
    match s with
    | Circle r when r > 0 -> r * r * 3
    | Circle _ -> 0
    | Rect (w, h) -> w * h
    | Point -> 1

let rec sumDown n acc =
    if n <= 0 then acc
    else sumDown (n - 1) (acc + n)

let makeAdder base =
    fn x -> x + base

let add10 = makeAdder 10

let mutable mutTotal = 0
for x in [Circle 2; Rect (4, 5); Point] do
    mutTotal <- mutTotal + (area x)

type Config = { Base: int; Scale: int }
let c0 = { Base = mutTotal; Scale = 2 }
let c1 = { c0 with Base = c0.Base + 7 }

let mapped = List.map add10 [1; 2; 3]
let listSum = List.sum mapped

let actor = Mailbox.Start (fn inbox ->
    let req = Mailbox.Receive inbox
    let v = fst req
    let reply = snd req
    reply (v + c1.Base)
)
let actorRes = Mailbox.PostAndAsyncReply actor listSum

let tcoRes = sumDown 1000 0
printfn (actorRes + tcoRes)
`
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	if strings.Contains(goSrc, "vm.Eval(") {
		t.Fatalf("expected zero vm.Eval fallback calls in AOT Go source, got:\n%s", goSrc)
	}
	if strings.Contains(goSrc, "[]ir.IRInstr") {
		t.Fatalf("expected zero interpreted IRInstr slice in AOT Go source, got:\n%s", goSrc)
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}

	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}

	// mutTotal = (2*2*3) + (4*5) + 1 = 12 + 20 + 1 = 33
	// c1.Base = 33 + 7 = 40
	// listSum = 11 + 12 + 13 = 36
	// actorRes = 36 + 40 = 76
	// tcoRes = 1000 * 1001 / 2 = 500500
	// total = 500576
	got := strings.TrimSpace(string(out))
	if got != "500576" {
		t.Fatalf("expected native binary output '500576', got %q", got)
	}
}

func TestIncrementalCompilationQueryCache(t *testing.T) {
	InvalidateCache()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "cached_mod.fml")

	if err := os.WriteFile(srcPath, []byte("let x = 20 + 22\nx\n"), 0600); err != nil {
		t.Fatalf("write failed: %v", err)
	}

	if _, err := CompileFile(srcPath); err != nil {
		t.Fatalf("first CompileFile failed: %v", err)
	}
	if hits := CacheHits(srcPath); hits != 0 {
		t.Fatalf("expected 0 cache hits on initial compile, got %d", hits)
	}

	// Second compilation of unmodified file must hit DefaultCache
	if _, err := CompileFile(srcPath); err != nil {
		t.Fatalf("second CompileFile failed: %v", err)
	}
	if hits := CacheHits(srcPath); hits != 1 {
		t.Fatalf("expected 1 cache hit on unchanged file, got %d", hits)
	}

	// Modifying source bytes must invalidate digest and recompile cleanly
	if err := os.WriteFile(srcPath, []byte("let x = 100\nx\n"), 0600); err != nil {
		t.Fatalf("write update failed: %v", err)
	}
	if _, err := CompileFile(srcPath); err != nil {
		t.Fatalf("re-compile after edit failed: %v", err)
	}
	if hits := CacheHits(srcPath); hits != 0 {
		t.Fatalf("expected cache hit counter reset to 0 after content change, got %d", hits)
	}
}

func TestAOTSelfRecursiveMultiArgTailCallLoopLowering(t *testing.T) {
	t.Parallel()
	src := `
let rec sumRange (lo: int) (hi: int) (acc: int) =
    if lo > hi then acc
    else sumRange (lo + 1) hi (acc + lo)

let rec gcd (a: int) (b: int) =
    if b == 0 then a
    else gcd b (a % b)

let s = sumRange 1 10000 0
let g = gcd 1071 462
s + g
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "tco_multi.fml")
	binPath := filepath.Join(tmpDir, "tco_multi_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)
	if !strings.Contains(goSrc, "Direct self-recursive tail-call loop lowering") {
		t.Fatalf("expected AOT self-recursive tail-call loop lowering in generated Go source, got:\n%s", goSrc)
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	// sumRange 1 10000 0 = 50005000, gcd 1071 462 = 21 -> 50005021
	got := strings.TrimSpace(string(out))
	if got != "50005021" {
		t.Fatalf("expected '50005021', got %q", got)
	}
}

func TestAOTUnboxedScalarTypeSpecialization(t *testing.T) {
	t.Parallel()
	src := `
[<Measure>] type kg
[<Measure>] type m
[<Measure>] type s

let kineticEnergy (mass: float<kg>) (vel: float<m/s>) =
    0.5 * mass * (vel * vel)

let avgForce (energy: float<kg*m^2/s^2>) (dist: float<m>) =
    energy / dist

let rec fibIter (n: int) (a: int) (b: int) =
    if n <= 0 then a
    else fibIter (n - 1) b (a + b)

let mutable countdown = 5
let mutable accum = 0
while countdown > 0 do
    accum <- accum + (countdown * 2)
    countdown <- countdown - 1

let ke = kineticEnergy 4.0<kg> 10.0<m/s>
let f = avgForce ke 8.0<m>
let fib10 = fibIter 10 0 1
printfn f
printfn (fib10 + accum)
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "scalar_spec.fml")
	binPath := filepath.Join(tmpDir, "scalar_spec_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := compileFileUnoptimized(srcPath)
	if err != nil {
		t.Fatalf("compileFileUnoptimized failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	requiredMarkers := []string{
		"Unboxed int64 specialization",
		"Unboxed float64 specialization",
		"Unboxed float64 division specialization",
		"Unboxed boolean branch specialization",
		"Unboxed while-loop condition specialization",
		"aotLoadInt(vm, env,",
		"aotLoadFloat(vm, env,",
	}
	for _, marker := range requiredMarkers {
		if !strings.Contains(goSrc, marker) {
			t.Fatalf("expected %q in AOT Go source, got:\n%s", marker, goSrc)
		}
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	// ke = 0.5 * 4 * 100 = 200.0; f = 200.0 / 8.0 = 25
	// fib10 = 55; accum = 10 + 8 + 6 + 4 + 2 = 30 -> 55 + 30 = 85
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	if len(lines) != 2 || strings.TrimSpace(lines[0]) != "25" || strings.TrimSpace(lines[1]) != "85" {
		t.Fatalf("expected output lines ['25', '85'], got %v", lines)
	}
}

func TestAOTNativeGoFunctionSynthesis(t *testing.T) {
	t.Parallel()
	src := `
let rec fib (n: int) =
    if n <= 1 then n
    else fib (n - 1) + fib (n - 2)

let hypotenuseSq (a: float) (b: float) =
    (a * a) + (b * b)

let f20 = fib 20
let h = hypotenuseSq 3.0 4.0
printfn h
printfn f20
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "native_fn.fml")
	binPath := filepath.Join(tmpDir, "native_fn_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := compileFileUnoptimized(srcPath)
	if err != nil {
		t.Fatalf("compileFileUnoptimized failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	required := []string{
		"// Native unboxed Go function for fib",
		"// Native unboxed Go function for hypotenuseSq",
		"func aotFn_",
		"(p_0 int64) int64",
		"(p_0 float64, p_1 float64) float64",
	}
	for _, marker := range required {
		if !strings.Contains(goSrc, marker) {
			t.Fatalf("expected %q in synthesized AOT Go source, got:\n%s", marker, goSrc)
		}
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	if len(lines) != 2 || strings.TrimSpace(lines[0]) != "25" || strings.TrimSpace(lines[1]) != "6765" {
		t.Fatalf("expected output lines ['25', '6765'], got %v", lines)
	}
}

func TestAOTNativeTailCallLoopLowering(t *testing.T) {
	t.Parallel()
	src := `
let rec gcd (a: int) (b: int) =
    if b == 0 then a
    else gcd b (a % b)

let rec sumTo (n: int) (acc: int) =
    if n <= 0 then acc
    else sumTo (n - 1) (acc + n)

printfn (gcd 1071 462)
printfn (sumTo 1000000 0)
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "native_tco.fml")
	binPath := filepath.Join(tmpDir, "native_tco_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	required := []string{
		"// Native unboxed Go function for gcd",
		"// Native unboxed Go function for sumTo",
		"aotTailLoop:",
		"// Native tail-call loop step (zero-allocation TCO)",
		"p_0, p_1 =",
		"continue aotTailLoop",
	}
	for _, marker := range required {
		if !strings.Contains(goSrc, marker) {
			t.Fatalf("expected %q in synthesized AOT Go source, got:\n%s", marker, goSrc)
		}
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	if len(lines) != 2 || strings.TrimSpace(lines[0]) != "21" || strings.TrimSpace(lines[1]) != "500000500000" {
		t.Fatalf("expected output lines ['21', '500000500000'], got %v", lines)
	}
}

func TestAOTNativeFloat64BoolAndMathSpecialization(t *testing.T) {
	t.Parallel()
	src := `
let isClose (a: float) (b: float) (eps: float) =
    Math.abs (a - b) < eps

let rec approxSqrt (guess: float) (x: float) (steps: int) =
    if steps <= 0 || isClose (guess * guess) x 0.000001 then
        guess
    else
        approxSqrt ((guess + (x / guess)) / 2.0) x (steps - 1)

let hyp (a: float) (b: float) =
    Math.sqrt (Math.pow a 2.0 + Math.pow b 2.0)

let s144 = Math.round (approxSqrt 10.0 144.0 20)
let h34 = hyp 3.0 4.0
printfn (s144 + h34)
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "native_float_math.fml")
	binPath := filepath.Join(tmpDir, "native_float_math_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := compileFileUnoptimized(srcPath)
	if err != nil {
		t.Fatalf("compileFileUnoptimized failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	required := []string{
		"// Native unboxed Go function for isClose",
		"(p_0 float64, p_1 float64, p_2 float64) bool",
		"// Native unboxed Go function for approxSqrt",
		"(p_0 float64, p_1 float64, p_2 int64) float64",
		"// Native unboxed Go function for hyp",
		"math.Sqrt(",
		"math.Pow(",
		"math.Abs(",
		"continue aotTailLoop",
	}
	for _, marker := range required {
		if !strings.Contains(goSrc, marker) {
			t.Fatalf("expected %q in synthesized AOT Go source, got:\n%s", marker, goSrc)
		}
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "17" {
		t.Fatalf("expected '17' (12 + 5), got %q", got)
	}
}

func TestAOTNativeStringAndComparisonSpecialization(t *testing.T) {
	t.Parallel()
	src := `
let normalizeSlug (raw: string) (prefix: string) =
    let cleaned = String.toLower (String.trim raw)
    let replaced = String.replace " " "_" cleaned
    if String.startsWith prefix replaced then
        replaced
    else
        prefix + "_" + replaced

let matchesTarget (candidate: string) (target: string) =
    let sub = String.substring 0 (String.length target) candidate
    sub == target && String.contains "_" candidate && String.indexOf "_" candidate > 0

let slug = normalizeSlug "  Compiler Engine  " "fml"
let okMatch = matchesTarget slug "fml_compiler"
if okMatch && String.endsWith "_engine" slug then
    printfn (slug + ":ok")
else
    printfn "mismatch"
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "native_string.fml")
	binPath := filepath.Join(tmpDir, "native_string_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	required := []string{
		"// Native unboxed Go function for normalizeSlug",
		"(p_0 string, p_1 string) string",
		"// Native unboxed Go function for matchesTarget",
		"(p_0 string, p_1 string) bool",
		"strings.ToLower(",
		"strings.TrimSpace(",
		"strings.ReplaceAll(",
		"strings.HasPrefix(",
		"strings.Contains(",
		"strings.Index(",
		"aotSubstring(",
	}
	for _, marker := range required {
		if !strings.Contains(goSrc, marker) {
			t.Fatalf("expected %q in synthesized AOT Go source, got:\n%s", marker, goSrc)
		}
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "fml_compiler_engine:ok" {
		t.Fatalf("expected 'fml_compiler_engine:ok', got %q", got)
	}
}

func TestAOTTupleRecordOptionAndResultUnboxing(t *testing.T) {
	t.Parallel()
	src := `
type Vec2 = { X: int; Y: int }

let divModPair (a: int) (b: int) =
    (a / b, a % b)

let shiftVec (dx: int) (dy: int) =
    { X = dx + 10; Y = dy + 20 }

let safeDivOpt (a: int) (b: int) =
    if b == 0 then
        None
    else
        Some (a / b)

let safeDivRes (a: int) (b: int) =
    if b == 0 then
        Error "div_zero"
    else
        Ok (a / b)

let computeComposite (x: int) (y: int) =
    let (q, r) = divModPair x y
    let v = shiftVec q r
    let opt = safeDivOpt (v.X + v.Y) 2
    let base =
        match opt with
        | Some n -> n + Option.defaultValue 0 opt
        | None -> -1
    let res = safeDivRes base 2
    let extra =
        match res with
        | Ok k ->
            if Result.isOk res && Option.isSome opt then
                k + Result.defaultValue 0 res
            else
                0
        | Error _ -> -100
    base + extra

printfn (computeComposite 23 5)
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "native_composite_unbox.fml")
	binPath := filepath.Join(tmpDir, "native_composite_unbox_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := compileFileUnoptimized(srcPath)
	if err != nil {
		t.Fatalf("compileFileUnoptimized failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	required := []string{
		"// Native unboxed Go function for divModPair",
		"(p_0 int64, p_1 int64) (int64, int64)",
		"// Native unboxed Go function for shiftVec",
		"// Native unboxed Go function for safeDivOpt",
		"// Native unboxed Go function for safeDivRes",
		"(p_0 int64, p_1 int64) (int64, int64, string)",
		"// Native unboxed Go function for computeComposite",
		"switch uint32(",
	}
	for _, marker := range required {
		if !strings.Contains(goSrc, marker) {
			t.Fatalf("expected %q in synthesized AOT Go source, got:\n%s", marker, goSrc)
		}
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	// divModPair 23 5 -> (4, 3)
	// shiftVec 4 3 -> { X = 14; Y = 23 }
	// v.X + v.Y = 37; safeDivOpt 37 2 -> Some 18
	// base = 18 + 18 = 36
	// safeDivRes 36 2 -> Ok 18
	// extra = 18 + 18 = 36
	// base + extra = 72
	if got := strings.TrimSpace(string(out)); got != "72" {
		t.Fatalf("expected '72', got %q", got)
	}
}

func TestAOTNativeListAndArraySliceAndLoopSpecialization(t *testing.T) {
	t.Parallel()
	src := `
let buildScaledList (n: int) (scale: int) =
    let raw = List.init n (fn i -> i + 1)
    let mapped = List.map (fn x -> x * scale) raw
    List.filter (fn x -> x >= 20) mapped

let computeSlicePipeline (n: int) (scale: int) =
    let xs = buildScaledList n scale
    let sumVal = List.sum xs
    let foldVal = List.fold (fn acc x -> acc + (x / 2)) 0 xs
    let has40 = List.exists (fn x -> x == 40) xs
    let allPos = List.forall (fn x -> x > 0) xs
    let arr = [| 5; 10; 15; 20 |]
    let arrMapped = Array.map (fn x -> x + 1) arr
    let arrFolded = Array.fold (fn acc x -> acc + x) 0 arrMapped
    let firstElem = Array.get arrMapped 0
    if has40 && allPos then
        sumVal + foldVal + arrFolded + firstElem + (List.length xs)
    else
        0

printfn (computeSlicePipeline 5 10)
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "native_slice_loops.fml")
	binPath := filepath.Join(tmpDir, "native_slice_loops_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}

	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	required := []string{
		"// Native unboxed Go function for buildScaledList",
		"(p_0 int64, p_1 int64) []int64",
		"// Native unboxed Go function for computeSlicePipeline",
		"make([]int64,",
		"for _, ",
	}
	for _, marker := range required {
		if !strings.Contains(goSrc, marker) {
			t.Fatalf("expected %q in synthesized AOT Go source, got:\n%s", marker, goSrc)
		}
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	// buildScaledList 5 10 -> raw=[1;2;3;4;5] -> mapped=[10;20;30;40;50] -> xs=[20;30;40;50]
	// sumVal = 140
	// foldVal = 10 + 15 + 20 + 25 = 70
	// arrMapped = [| 6; 11; 16; 21 |] -> arrFolded = 54, firstElem = 6
	// List.length xs = 4
	// Total = 140 + 70 + 54 + 6 + 4 = 274
	if got := strings.TrimSpace(string(out)); got != "274" {
		t.Fatalf("expected '274', got %q", got)
	}
}

func TestAOTTypedExceptionsAndTryWith(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "exn_aot.fml")
	binPath := filepath.Join(tmpDir, "exn_aot_bin")

	src := `
exception NotFound of string
exception HttpError of int * string

let safeCall code =
    try
        try
            if code == 1 then raise (NotFound "acct-1")
            elif code == 2 then raise (HttpError (404, "gone"))
            elif code == 3 then raise (HttpError (500, "err"))
            else "ok"
        with
        | NotFound msg -> "nf:" ^ msg
    with
    | HttpError (status, body) when status == 404 -> "404:" ^ body
    | HttpError (status, _) -> "http:" ^ string status
    | _ -> "other"

printfn (safeCall 1 ^ "|" ^ safeCall 2 ^ "|" ^ safeCall 3 ^ "|" ^ safeCall 0)
`
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "nf:acct-1|404:gone|http:500|ok" {
		t.Fatalf("expected 'nf:acct-1|404:gone|http:500|ok', got %q", got)
	}
}

func TestAOTStringInterpolationSprintfSpecialization(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "interp_aot.fml")
	binPath := filepath.Join(tmpDir, "interp_aot_bin")

	src := `
let formatReceipt (id: int) (customer: string) (amount: float) (paid: bool) =
    $"Order #{id} for {customer}: ${amount:0.00} ({if paid then "PAID" else "PENDING"}) 100%"

let jsonMsg = $"{{\"ok\": true, \"id\": {7:0000}}}"
printfn ($"{formatReceipt 42 "Alice" 19.5 true} | {jsonMsg}")
`
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}

	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)
	if !strings.Contains(goSrc, "fmt.Sprintf(") {
		t.Fatalf("expected specialized fmt.Sprintf in synthesized AOT Go source, got:\n%s", goSrc)
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	want := `Order #42 for Alice: $19.50 (PAID) 100% | {"ok": true, "id": 0007}`
	if got := strings.TrimSpace(string(out)); got != want {
		t.Fatalf("expected %q, got %q", want, got)
	}
}

func TestAOTNegativeAsAndPatternsAndStructModule(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "patterns_struct_aot.fml")
	binPath := filepath.Join(tmpDir, "patterns_struct_aot_bin")

	src := `
module PatLib = struct
    let negSign x =
        match x with
        | -1 -> "neg1"
        | -99 -> "neg99"
        | _ -> "other"

    let bothPair p =
        match p with
        | (a, _) & (_, b) -> a * 10 + b

    let aliasHead xs =
        match xs with
        | (h :: _) as whole -> h + List.length whole
        | [] -> 0
end

let tag = PatLib.negSign (-1) ^ ":" ^ PatLib.negSign (-99)
let total = PatLib.bothPair (4, 2) + PatLib.aliasHead [10; 20; 30]
printfn ($"{tag}={total}")
`
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	// bothPair (4, 2) = 42, aliasHead [10;20;30] = 10 + 3 = 13 -> 55
	if got := strings.TrimSpace(string(out)); got != "neg1:neg99=55" {
		t.Fatalf("expected 'neg1:neg99=55', got %q", got)
	}
}

func TestAOTPhase3DictStringBuilderAndChannels(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "phase3_aot.fml")
	binPath := filepath.Join(tmpDir, "phase3_aot_bin")

	src := `
let d = Dict.create 8
for w in ["a"; "b"; "a"; "c"; "a"] do
    let n = Dict.tryFind d w |> Option.defaultValue 0
    Dict.add d w (n + 1)

let sb = StringBuilder.create ()
StringBuilder.append sb ($"a={Dict.get d "a"}")
StringBuilder.append sb ($",count={Dict.count d}")

let jobs = Chan.create 4
let results = Chan.create 4
Async.Start (async {
    let x = Chan.receive jobs
    Chan.send results (x * 10)
})
Chan.send jobs 7
let reply =
    Chan.select [
        Chan.onReceive results (fn r -> $"res={r}");
        Chan.onTimeout 2000 (fn () -> "timeout")
    ]
StringBuilder.append sb ($",{reply}")
printfn (StringBuilder.toString sb)
`
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "a=3,count=3,res=70" {
		t.Fatalf("expected 'a=3,count=3,res=70', got %q", got)
	}
}

func TestAOTPhase4ModuleSignaturesAndEncapsulation(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "phase4_sig_aot.fml")
	binPath := filepath.Join(tmpDir, "phase4_sig_aot_bin")

	src := `
module type COUNTER = sig
    type t
    val create : unit -> t
    val increment : t -> int -> t
    val read : t -> int
end

module Counter : COUNTER =
    type t = { count: int }
    let validateStep step = if step <= 0 then 1 else step
    let create () = { count = 0 }
    let increment c step = { count = c.count + (validateStep step) }
    let read c = c.count

module type ACCUM = sig
    val add : int -> unit
    val total : unit -> int
end

module Accum : ACCUM = struct
    let mutable sum = 0
    let normalize x = if x < 0 then 0 else x
    let add x = sum <- sum + (normalize x)
    let total () = sum
end

module type COMPARABLE = sig
    type t
    val compare : t -> t -> int
end

module type EQ = sig
    type item
    val wrap : int -> item
    val eq : item -> item -> bool
end

module IntOrd = struct
    type t = int
    let compare a b = a - b
end

module MakeEq (Ord: COMPARABLE) : EQ = struct
    type item = Ord.t
    let diff a b = Ord.compare a b
    let wrap x = x
    let eq a b = (diff a b) == 0
end

module IntEq = MakeEq(IntOrd)

let c = Counter.create () |> (fn x -> Counter.increment x (-3)) |> (fn x -> Counter.increment x 9)
Accum.add (-4)
Accum.add 12
let same = IntEq.eq (IntEq.wrap 7) (IntEq.wrap 7)
printfn ($"counter={Counter.read c},accum={Accum.total ()},eq={same}")
`
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "counter=10,accum=12,eq=true" {
		t.Fatalf("expected 'counter=10,accum=12,eq=true', got %q", got)
	}
}

func TestAOTMutableRecordFields(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	srcPath := filepath.Join(dir, "mut_record.fml")
	binPath := filepath.Join(dir, "mut_record_bin")
	src := `
type Counter = { mutable count: int; name: string }

let bump c delta = c.count <- c.count + delta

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

let c = { count = 0; name = "hits" }
c.count <- 5
bump c 7
let snap = { c with count = 99 }
let inc = fn () -> c.count <- c.count + 2
inc ()
inc ()

let ec = EncapCounter.create ()
EncapCounter.increment ec (-3)
EncapCounter.increment ec 9

printfn ($"c={c.count},snap={snap.count},ec={EncapCounter.read ec}")
`
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "c=16,snap=99,ec=10" {
		t.Fatalf("expected 'c=16,snap=99,ec=10', got %q", got)
	}
}

func TestAOTRefutableLetDestructuringAndWarnings(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	srcPath := filepath.Join(dir, "refutable_let.fml")
	binPath := filepath.Join(dir, "refutable_let_bin")
	src := `
let runCase f =
    try
        let res = f ()
        "ok"
    with
    | Failure msg -> msg

let m1 = runCase (fn () ->
    let [a] = [1; 2]
    a)
let m2 = runCase (fn () ->
    let [a; b] = [1]
    a + b)
let m3 = runCase (fn () ->
    let Some x = None
    x)
printfn ($"{m1}|{m2}|{m3}")
`
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}

	var warnBuf bytes.Buffer
	if err := BuildBinaryWithOptions(srcPath, binPath, AOTOptions{WarningWriter: &warnBuf}); err != nil {
		t.Fatalf("BuildBinaryWithOptions failed: %v", err)
	}
	warnStr := warnBuf.String()
	if !strings.Contains(warnStr, "warning: refutable pattern in let binding") || !strings.Contains(warnStr, "line 10") {
		t.Fatalf("expected BuildBinary to emit refutable let warnings with line/col, got %q", warnStr)
	}

	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	got := strings.TrimSpace(string(out))
	for _, want := range []string{
		"match failure in let binding at line 10",
		"match failure in let binding at line 13",
		"match failure in let binding at line 16",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected AOT output to contain %q, got %q", want, got)
		}
	}
}

func TestAOTP1Features(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	srcPath := filepath.Join(dir, "p1_aot.fml")
	binPath := filepath.Join(dir, "p1_aot_bin")

	src := `
namespace P1.AOT

exception NotFound of string
exception Timeout of int

module type S = sig
    type t
end

module IntMod = struct
    type t = int
end

module MakeBox = functor (X: S) -> struct
    type Alias = X.t
    let wrap (v: Alias) : Alias = v
end

module IntBox = MakeBox(IntMod)

let bump (?step: int) x =
    match step with
    | Some s -> x + s
    | None -> x + 1

type IRender =
    abstract member Render : int -> string

type Base(seed: int) =
    member _.Seed = seed

type Tally(init: int) =
    inherit Base(init)
    val mutable count : int
    member this.Add n = this.count <- this.count + n
    member this.Total () = this.Seed + this.count

type System.Int32 with
    member this.IsEven = this % 2 == 0

let caught =
    try
        raise (Timeout 77)
    with
    | :? NotFound -> "nf"
    | :? Timeout as ex ->
        match ex with
        | Timeout ms -> $"to={ms}"
        | _ -> "bad"
    | :? System.Exception -> "any"

let v : IntBox.Alias = IntBox.wrap 10
let optSum = (bump () v) + (bump 5 v) + (bump (Some 2) v) + (bump None v)
let renderer = { new IRender with member _.Render n = $"r={n}" }
let tally = Tally 3
tally.Add 4
tally.Add 5
printfn ($"{caught}|{optSum}|{renderer.Render (tally.Total ())}|{(6).IsEven}")
`
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "to=77|49|r=12|true" {
		t.Fatalf("expected 'to=77|49|r=12|true', got %q", got)
	}
}

func TestAOTExecutionGuardParity(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	spinPath := filepath.Join(dir, "spin.fml")
	spinBin := filepath.Join(dir, "spin_bin")
	spinBakedBin := filepath.Join(dir, "spin_baked_bin")

	// Specialized unboxed tail-recursive infinite loop wrapped in try...with
	// to verify both native aotFn_* guard enforcement and non-catchable fatal errors.
	spinSrc := `
let rec spin n = if n < 0 then n else spin (n + 1)

let res =
    try
        spin 0
    with
    | _ -> 999
printfn ($"{res}")
`
	if err := os.WriteFile(spinPath, []byte(spinSrc), 0o644); err != nil {
		t.Fatalf("write spin.fml failed: %v", err)
	}

	t.Run("emit_wires_aotCheckLimits", func(t *testing.T) {
		prog, err := CompileFile(spinPath)
		if err != nil {
			t.Fatalf("CompileFile failed: %v", err)
		}
		goSrc, err := EmitGoSourceWithOptions(prog, AOTOptions{MaxSteps: 250, Timeout: 50 * time.Millisecond})
		if err != nil {
			t.Fatalf("EmitGoSourceWithOptions failed: %v", err)
		}
		goText := string(goSrc)
		for _, want := range []string{"aotCheckLimits()", "parseAOTGuardFlags", "vm.SetStepLimit", "vm.SetTimeout"} {
			if !strings.Contains(goText, want) {
				t.Fatalf("expected emitted Go source to contain %q", want)
			}
		}
	})

	t.Run("runtime_flags_abort_and_bypass_try_with", func(t *testing.T) {
		if err := BuildBinary(spinPath, spinBin); err != nil {
			t.Fatalf("BuildBinary failed: %v", err)
		}
		out, err := exec.Command(spinBin, "--max-steps", "500").CombinedOutput()
		if err == nil {
			t.Fatalf("expected --max-steps abort, binary succeeded with output: %s", string(out))
		}
		if !strings.Contains(string(out), "vm instruction step limit exceeded") {
			t.Fatalf("expected step limit error, got: %s", string(out))
		}

		start := time.Now()
		out, err = exec.Command(spinBin, "--timeout=40ms").CombinedOutput()
		if err == nil {
			t.Fatalf("expected --timeout abort, binary succeeded with output: %s", string(out))
		}
		if !strings.Contains(string(out), "vm execution cancelled") {
			t.Fatalf("expected cancellation/timeout error, got: %s", string(out))
		}
		if elapsed := time.Since(start); elapsed > 3*time.Second {
			t.Fatalf("AOT --timeout took too long to cancel: %v", elapsed)
		}
	})

	t.Run("baked_defaults_enforce_limits", func(t *testing.T) {
		if err := BuildBinaryWithOptions(spinPath, spinBakedBin, AOTOptions{MaxSteps: 300}); err != nil {
			t.Fatalf("BuildBinaryWithOptions failed: %v", err)
		}
		out, err := exec.Command(spinBakedBin).CombinedOutput()
		if err == nil {
			t.Fatalf("expected baked --max-steps abort, binary succeeded with output: %s", string(out))
		}
		if !strings.Contains(string(out), "vm instruction step limit exceeded (limit: 300)") {
			t.Fatalf("expected baked step limit 300 error, got: %s", string(out))
		}
	})

	t.Run("runtime_override_of_tight_baked_limit", func(t *testing.T) {
		sumPath := filepath.Join(dir, "sum.fml")
		sumBin := filepath.Join(dir, "sum_bin")
		sumSrc := `
let rec sumTo n acc =
    if n <= 0 then acc else sumTo (n - 1) (acc + n)
printfn ($"{sumTo 200 0}")
`
		if err := os.WriteFile(sumPath, []byte(sumSrc), 0o644); err != nil {
			t.Fatalf("write sum.fml failed: %v", err)
		}
		if err := BuildBinaryWithOptions(sumPath, sumBin, AOTOptions{MaxSteps: 20}); err != nil {
			t.Fatalf("BuildBinaryWithOptions(sum) failed: %v", err)
		}
		if out, err := exec.Command(sumBin).CombinedOutput(); err == nil || !strings.Contains(string(out), "vm instruction step limit exceeded") {
			t.Fatalf("expected tight baked limit to abort sum, err=%v out=%s", err, string(out))
		}
		out, err := exec.Command(sumBin, "--max-steps=10000").CombinedOutput()
		if err != nil {
			t.Fatalf("expected runtime --max-steps override to succeed, err=%v out=%s", err, string(out))
		}
		if got := strings.TrimSpace(string(out)); got != "20100" {
			t.Fatalf("expected 20100, got %q", got)
		}
	})
}

func buildAndRunEmittedIR(t *testing.T, prog *ir.Program) ([]byte, error) {
	t.Helper()
	goSrc, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	modRoot := findModuleRoot()
	dir, err := os.MkdirTemp(modRoot, ".fml-aot-irtest-*")
	if err != nil {
		t.Fatalf("MkdirTemp failed: %v", err)
	}
	t.Cleanup(func() { _ = os.RemoveAll(dir) })
	mainPath := filepath.Join(dir, "main.go")
	binPath := filepath.Join(dir, "ir_bin")
	if err := os.WriteFile(mainPath, goSrc, 0o600); err != nil {
		t.Fatalf("write main.go failed: %v", err)
	}
	cmd := exec.Command("go", "build", "-o", binPath, mainPath)
	cmd.Dir = modRoot
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build failed: %v\n%s", err, string(out))
	}
	return exec.Command(binPath).CombinedOutput()
}

func TestAOTStoreArrayElemBoxedFallbacksAndSprintf(t *testing.T) {
	t.Parallel()
	t.Run("StoreArrayElemInBoundsAndOutOfBounds", func(t *testing.T) {
		buildArrayStoreProg := func(storeIdx int64) *ir.Program {
			st := token.NewStringTable(256, 32)
			prog := ir.NewProgram(64, st)
			arrSym := st.InternString("arr")
			printfnSym := st.InternString("printfn")

			c10 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 10})
			c20 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 20})
			eStart, eCount := prog.AddExtra([]ir.InstrID{c10, c20})
			allocArr := prog.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocArray, Arg0: eStart, Arg1: eCount})
			letArr := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Arg0: uint32(allocArr), Arg1: uint32(ir.NoInstr), Data: uint64(arrSym)})

			arrVar1 := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(arrSym)})
			idxConst := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: uint64(storeIdx)})
			val99 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 99})
			storeIns := prog.Emit(ir.IRInstr{
				Kind:  ir.IRStore,
				SubOp: ir.StoreArrayElem,
				Arg0:  uint32(arrVar1),
				Arg1:  uint32(val99),
				Aux:   uint32(idxConst),
			})

			arrVar2 := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(arrSym)})
			printVar := prog.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(printfnSym)})
			printApp := prog.Emit(ir.IRInstr{Kind: ir.IRApp, Arg0: uint32(printVar), Arg1: uint32(arrVar2)})

			bStart, bCount := prog.AddExtra([]ir.InstrID{letArr, storeIns, printApp})
			prog.Root = prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqBlock, Arg0: bStart, Arg1: bCount})
			return prog
		}

		// In-bounds array element store succeeds and mutates element 1 -> 99.
		out, err := buildAndRunEmittedIR(t, buildArrayStoreProg(1))
		if err != nil {
			t.Fatalf("in-bounds StoreArrayElem failed: %v\n%s", err, string(out))
		}
		if got := strings.TrimSpace(string(out)); got != "[|10; 99|]" {
			t.Fatalf("expected [|10; 99|], got %q", got)
		}

		// Out-of-bounds array element store aborts with descriptive error.
		out, err = buildAndRunEmittedIR(t, buildArrayStoreProg(5))
		if err == nil {
			t.Fatalf("expected OOB StoreArrayElem error, binary succeeded: %s", string(out))
		}
		if !strings.Contains(string(out), "out of bounds") {
			t.Fatalf("expected 'out of bounds' error, got: %s", string(out))
		}
	})

	t.Run("BoxedFallbacksCompositeAssignAndAllSprintfSpecifiers", func(t *testing.T) {
		dir := t.TempDir()
		srcPath := filepath.Join(dir, "fallbacks.fml")
		binPath := filepath.Join(dir, "fallbacks_bin")

		src := `
// Native composite-assign with nested if / let / seq-block branches
let choosePair (flag: bool) (base: int) =
    let pair =
        if flag then
            let a = base + 1
            let b = base + 2
            (a, b)
        else
            (base * 2, base * 3)
    fst pair + snd pair

// Boxed fallbacks for PrimWhile, PrimNeg, PrimNot via dynamic/higher-order values
let idBox x = x
let mutable steps = 0
let mutable keep = [true]
while List.head keep do
    steps <- steps + 1
    keep <- [steps < 3]

let boxedNeg = -(idBox 7)
let boxedNegF = -(idBox 2.5)
let boxedNot = not (idBox false)

// Comprehensive AOT sprintf format specifiers across int, float, bool, string
let fmtAll (n: int) (f: float) (b: bool) (s: string) =
    $"{n:0.0}|{f:0.00}|{n:0000}|{n:.1f}|{f:.3f}|{n:f1}|{f:F2}|{n:P0}|{f:P1}|{n:d}|{n:D4}|{n:x}|{n:x4}|{n:X}|{n:X4}|{b}|{s}"

let pairSum = choosePair true 10 + choosePair false 10
let formatted = fmtAll 15 0.5 true "ok"
printfn ($"{pairSum}|{steps}|{boxedNeg}|{boxedNegF:0.0}|{boxedNot}|{formatted}")
`
		if err := os.WriteFile(srcPath, []byte(src), 0o600); err != nil {
			t.Fatalf("write failed: %v", err)
		}
		if err := BuildBinary(srcPath, binPath); err != nil {
			t.Fatalf("BuildBinary failed: %v", err)
		}
		out, err := exec.Command(binPath).CombinedOutput()
		if err != nil {
			t.Fatalf("run failed: %v\n%s", err, string(out))
		}
		// choosePair true 10 = 11+12=23; choosePair false 10 = 20+30=50 => pairSum=73
		want := "73|3|-7|-2.5|true|15.0|0.50|0015|15.0|0.500|15.0|0.50|1500%|50.0%|15|0015|f|000f|F|000F|true|ok"
		if got := strings.TrimSpace(string(out)); got != want {
			t.Fatalf("got  %q\nwant %q", got, want)
		}
	})
}

func TestAOTRuntimeAndCompileErrorParity(t *testing.T) {
	t.Parallel()
	t.Run("RuntimeErrors", func(t *testing.T) {
		cases := []struct {
			name    string
			src     string
			wantErr string
		}{
			{
				name:    "DivisionByZero",
				src:     "let f x = 10 / x\nprintfn (f 0)\n",
				wantErr: "division by zero",
			},
			{
				name:    "ModuloByZero",
				src:     "let f x = 10 % x\nprintfn (f 0)\n",
				wantErr: "division by zero",
			},
			{
				name:    "UnhandledCustomException",
				src:     "exception Boom of string\nraise (Boom \"kapow\")\n",
				wantErr: "kapow",
			},
			{
				name:    "RefutableLetMismatch",
				src:     "let opt : int option = None\nlet Some x = opt\nprintfn x\n",
				wantErr: "match failure in let binding",
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				dir := t.TempDir()
				srcPath := filepath.Join(dir, tc.name+".fml")
				binPath := filepath.Join(dir, tc.name+"_bin")
				if err := os.WriteFile(srcPath, []byte(tc.src), 0o600); err != nil {
					t.Fatalf("write failed: %v", err)
				}
				if err := BuildBinary(srcPath, binPath); err != nil {
					t.Fatalf("BuildBinary failed: %v", err)
				}
				out, err := exec.Command(binPath).CombinedOutput()
				if err == nil {
					t.Fatalf("expected non-zero exit for %s, got success: %s", tc.name, string(out))
				}
				if !strings.Contains(strings.ToLower(string(out)), tc.wantErr) {
					t.Fatalf("expected stderr containing %q, got: %s", tc.wantErr, string(out))
				}
			})
		}
	})

	t.Run("CompileAndBuildErrors", func(t *testing.T) {
		dir := t.TempDir()
		if err := BuildBinary(filepath.Join(dir, "does_not_exist.fml"), filepath.Join(dir, "out")); err == nil {
			t.Fatalf("expected error for missing source file")
		}
		synPath := filepath.Join(dir, "bad_syntax.fml")
		if err := os.WriteFile(synPath, []byte("let = 123\n"), 0o600); err != nil {
			t.Fatalf("write failed: %v", err)
		}
		if err := BuildBinary(synPath, filepath.Join(dir, "syn_out")); err == nil {
			t.Fatalf("expected parse error from BuildBinary")
		}
		tyPath := filepath.Join(dir, "bad_type.fml")
		if err := os.WriteFile(tyPath, []byte("let x : int = \"not_an_int\"\n"), 0o600); err != nil {
			t.Fatalf("write failed: %v", err)
		}
		if err := BuildBinary(tyPath, filepath.Join(dir, "ty_out")); err == nil {
			t.Fatalf("expected type error from BuildBinary")
		}
	})
}

func TestAOTHelpersUnitCoverage(t *testing.T) {
	t.Parallel()
	// Exercise zeroLiteralForScalar, zeroLiteralForCompositeComponent, boxScalarExpr.
	for _, k := range []scalarKind{scalarInt, scalarFloat, scalarBool, scalarString, scalarUnknown} {
		if zeroLiteralForScalar(k) == "" {
			t.Fatalf("empty zero literal for %v", k)
		}
		if boxScalarExpr(k, "x") == "" {
			t.Fatalf("empty boxed expr for %v", k)
		}
	}
	listSh := &aotCompositeShape{kind: compList, components: []scalarKind{scalarInt}}
	if got := zeroLiteralForCompositeComponent(listSh, 0); got != "[]int64(nil)" {
		t.Fatalf("got %q, want []int64(nil)", got)
	}
	tupSh := &aotCompositeShape{kind: compTuple, components: []scalarKind{scalarInt, scalarString}}
	if got := zeroLiteralForCompositeComponent(tupSh, 1); got != "\"\"" {
		t.Fatalf("got %q, want empty string literal", got)
	}

	// Exercise aotGoSprintfVerb edge/invalid cases.
	if _, _, ok := aotGoSprintfVerb("", scalarUnknown, "x"); ok {
		t.Fatalf("expected ok=false for scalarUnknown")
	}
	if _, _, ok := aotGoSprintfVerb("fbad", scalarFloat, "x"); ok {
		t.Fatalf("expected ok=false for invalid precision")
	}
	if _, _, ok := aotGoSprintfVerb("z", scalarInt, "x"); ok {
		t.Fatalf("expected ok=false for unsupported specifier")
	}
	if _, _, ok := aotGoSprintfVerb("0.0a", scalarFloat, "x"); ok {
		t.Fatalf("expected ok=false for non-zero decimal spec")
	}
	if _, _, ok := aotGoSprintfVerb("00a", scalarInt, "x"); ok {
		t.Fatalf("expected ok=false for non-zero padded spec")
	}
}

func TestAOTParityUTF8StringsAndSeqYield(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "utf8_seq.fml")
	binPath := filepath.Join(tmpDir, "utf8_seq_bin")

	src := `
let s = "héllo"
let n = String.length s
let sub = String.substring 0 2 s
let idx = String.indexOf "ll" s
let xs = seq {
  for i in [1; 2; 3] do
    yield (i * 10)
  yield! [40; 50]
}
let total = Seq.sum xs
printfn $"{n}:{sub}:{idx}:{total}"
`
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("AOT binary execution failed: %v\n%s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "5:hé:2:150" {
		t.Fatalf("expected AOT output \"5:hé:2:150\", got %q", got)
	}
}

func TestAOTBackendOptimizationsInvariants(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "be_opts.fml")
	binPath := filepath.Join(tmpDir, "be_opts_bin")

	src := `
let sumFor (n: int) =
    let mutable acc = 0
    for i = 1 to n do
        acc <- acc + i
    acc

let sumDown (n: int) =
    let mutable acc = 0
    for i = n downto 1 do
        acc <- acc + i
    acc

let sumWhile (n: int) =
    let mutable acc = 0
    let mutable k = n
    while k > 0 do
        acc <- acc + k
        k <- k - 1
    acc

let capturedCounter (n: int) =
    let mutable c = 0
    let bump = fn d ->
        c <- c + d
        c
    let first = bump n
    first + bump 5 - first

let rec isEven (n: int) =
    if n == 0 then true else isOdd (n - 1)
and isOdd (n: int) =
    if n == 0 then false else isEven (n - 1)

type Box = { V: int }
let readBox (b: Box) = b.V

let r1 = readBox { V = sumFor 1000 }
let r2 = sumDown 100
let r3 = sumWhile 50
let r4 = capturedCounter 10
let r5 = isEven 20000
printfn $"{r1}:{r2}:{r3}:{r4}:{r5}"
`
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source: %v", err)
	}

	prog, err := compileFileUnoptimized(srcPath)
	if err != nil {
		t.Fatalf("compileFileUnoptimized failed: %v", err)
	}
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)

	required := []string{
		"func evalAOTInner(",
		"aotCheckLimitsBatch(",
		"context.AfterFunc(",
		"// Native unboxed Go function for sumFor",
		"// Native unboxed Go function for sumDown",
		"// Native unboxed Go function for sumWhile",
		"*runtime.Env",
		"rec.GetFieldByID(",
	}
	for _, marker := range required {
		if !strings.Contains(goSrc, marker) {
			t.Fatalf("expected %q in generated AOT Go source", marker)
		}
	}
	// capturedCounter captures mutable c in inner lambda, so it MUST NOT be unboxed into aotNativeFn
	if strings.Contains(goSrc, "// Native unboxed Go function for capturedCounter") {
		t.Fatalf("capturedCounter captures mutable local c and must not be unboxed into aotNativeFn")
	}

	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("AOT binary execution failed: %v\n%s", err, string(out))
	}
	// sumFor 1000 = 500500, sumDown 100 = 5050, sumWhile 50 = 1275, capturedCounter 10 = 15, isEven 20000 = true
	if got := strings.TrimSpace(string(out)); got != "500500:5050:1275:15:true" {
		t.Fatalf("expected \"500500:5050:1275:15:true\", got %q", got)
	}
}

func TestAOTCacheInvalidatesCsvAndEnvAndUserArgs(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	csvPath := filepath.Join(dir, "data.csv")
	envPath := filepath.Join(dir, ".env")
	srcPath := filepath.Join(dir, "app.fml")

	if err := os.WriteFile(csvPath, []byte("name,val\na,1\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(envPath, []byte("PORT=8080\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	src := `
type Data = CsvProvider<"data.csv">
type Cfg = EnvProvider<".env">
let rows = Data.Sample
let cfg = Cfg.Sample
String.join ":" (Sys.args ())
`
	if err := os.WriteFile(srcPath, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}

	d1, err := computeCompilationDigest(srcPath)
	if err != nil {
		t.Fatalf("digest 1 failed: %v", err)
	}
	if err := os.WriteFile(csvPath, []byte("name,val\na,2\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	d2, err := computeCompilationDigest(srcPath)
	if err != nil {
		t.Fatalf("digest 2 failed: %v", err)
	}
	if d1 == d2 {
		t.Fatalf("expected compilation digest to change when .csv schema changes")
	}
	if err := os.WriteFile(envPath, []byte("PORT=9090\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	d3, err := computeCompilationDigest(srcPath)
	if err != nil {
		t.Fatalf("digest 3 failed: %v", err)
	}
	if d2 == d3 {
		t.Fatalf("expected compilation digest to change when .env schema changes")
	}

	// Build AOT binary (staged outside repo tree) and verify `--` user args passthrough
	binPath := filepath.Join(dir, "app_bin")
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath, "--", "x", "y", "z").CombinedOutput()
	if err != nil {
		t.Fatalf("AOT binary run failed: %v\n%s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "x:y:z" {
		t.Fatalf("expected \"x:y:z\", got %q", got)
	}
}

func TestResolveModuleRootAndDisassembleCoverage(t *testing.T) {
	// Exercise FML_ROOT env lookup (valid and invalid)
	validRoot := findModuleRoot()
	t.Setenv("FML_ROOT", validRoot)
	got, err := resolveModuleRoot()
	if err != nil || got == "" {
		t.Fatalf("expected valid FML_ROOT to resolve, got (%q, %v)", got, err)
	}
	t.Setenv("FML_ROOT", t.TempDir())
	if _, err := resolveModuleRoot(); err == nil {
		t.Fatalf("expected invalid FML_ROOT to return error")
	}

	// Exercise Disassemble across diverse IR instructions
	src := []byte(`
type Pt = { mutable X: int; Y: int }
let p = { X = 1; Y = 2 }
p.X <- 10
let mutable s = 0
for i = 1 to 3 do s <- s + i
let msg = $"x={p.X:d}"
(s, msg)
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	dis := Disassemble(prog)
	if !strings.Contains(dis, "IRStore") || !strings.Contains(dis, "IRPrim") {
		t.Fatalf("unexpected Disassemble output:\n%s", dis)
	}

	// Cover EmitGoSource native composite/scalar/prim/loop codegen paths (no slow go build needed)
	richSrc := []byte(`
type Rec = { mutable A: int; B: float; C: string }
type Sum = | TagA of int | TagB
let rec nativeAll (n: int) (x: float) (b: bool) (s: string) =
    let mutable acc = 0
    let mutable fl = x + 1.0 - 0.5 * 2.0 / 1.0
    let negF = -fl
    let cmpF = (fl < 10.0) && (fl <= 10.0) && (fl > -10.0) && (fl >= -10.0) && (fl == fl) && (fl != 0.0)
    let cmpI = (n < 10) || (n <= 10) || (n > 0) || (n >= 0) || (n == 0) || (n != 1)
    let inv = not b
    let m = Math.sqrt 4.0 + Math.abs (-1.5) + Math.floor 2.7 + Math.ceil 2.1 + Math.round 2.5 + Math.sin 0.0 + Math.cos 0.0 + Math.pow 2.0 3.0
    let tup = (n, fl)
    let t0 = fst tup
    let t1 = snd tup
    let rec1 = { A = n; B = fl; C = s }
    rec1.A <- rec1.A + 1
    let rec2 = { rec1 with B = 9.0 }
    let arr = [| 1; 2; 3 |]
    Array.set arr 1 20
    let aLen = Array.length arr
    let aGet = Array.get arr 1
    let lst = [1; 2; 3]
    let lLen = List.length lst
    let lEmpty = List.isEmpty lst
    let lHd = List.head lst
    let lTl = List.tail lst
    let sLen = String.length (s ^ "!")
    let opt = Some n
    let res = Ok n
    let errV = Error "e"
    for i = 1 to 3 do
        acc <- acc + i
    for j = 3 downto 1 do
        acc <- acc + j
    for v in lst do
        acc <- acc + v
    while acc < 50 do
        acc <- acc + 1
    let rng = 1 .. 3
    let appended = lst @ lst
    let caught =
        try
            if n < 0 then failwith "neg" else acc
        with
        | _ -> 0
        finally
            acc <- acc + 1
    let sq = seq {
        yield 1
        yield! [2; 3]
    }
    let du =
        match TagA n with
        | TagA k -> k
        | TagB -> 0
    (acc, negF, cmpF, cmpI, inv, m, t0, t1, rec2.A, aLen, aGet, lLen, lEmpty, lHd, lTl, sLen, opt, res, errV, appended, caught, sq, du)

nativeAll 5 2.0 true "hi"
`)
	rp, rroot, err := parser.ParseSource(richSrc, nil)
	if err != nil {
		t.Fatalf("parse richSrc failed: %v", err)
	}
	rchk := types.NewChecker(rp.Arena, nil)
	if _, err := rchk.Infer(rroot); err != nil {
		t.Fatalf("infer richSrc failed: %v", err)
	}
	rprog := ir.Lower(rp.Arena, rchk.Types, rroot)
	ir.Optimize(rprog)
	goOut, err := EmitGoSource(rprog)
	if err != nil {
		t.Fatalf("EmitGoSource richSrc failed: %v", err)
	}
	if !strings.Contains(string(goOut), "func evalAOT(") {
		t.Fatalf("expected evalAOT in emitted Go source")
	}

	// Pure native functions designed to pass analyzeAOTScalars so emitNativeCompositeAssign,
	// nativeCompositeExprs, emitNativeStmt, and emitNativeBlock are all exercised!
	nativeCompSrc := []byte(`
type PairRec = { X: int; Y: float }

let mkPairSwitch (n: int) =
    let base = n + 1
    match n with
    | 0 -> (base, 1.0)
    | 1 -> (base + 1, 2.0)
    | _ ->
        let doubled = base * 2
        (doubled, 3.0)

let mkPairIf (b: bool) (n: int) =
    if b then
        let a = n + 10
        (a, 1.5)
    else
        (n, 2.5)

let mkRecBranch (n: int) =
    let p = mkPairSwitch n
    let q = mkPairIf (n > 0) n
    if n > 5 then
        let x = fst p + fst q
        { X = x; Y = snd p + snd q }
    else
        { X = fst p; Y = snd q }

let mkOptBranch (n: int) =
    match n with
    | 0 -> None
    | 1 -> Some (n + 10)
    | _ ->
        let v = n * 2
        Some v

let mkResBranch (n: int) =
    if n >= 0 then
        let v = n + 1
        Ok v
    else
        Error "neg"

let useAll (n: int) =
    let r = mkRecBranch n
    let o = mkOptBranch n
    let res = mkResBranch n
    let mutable s = r.X
    for i = 1 to n do
        let step = i * 2
        if step > 2 then
            s <- s + step
        else
            s <- s + 1
    for j = n downto 1 do
        match j with
        | 1 -> s <- s + 1
        | 2 -> s <- s + 2
        | _ -> ()
    while s < 100 do
        let d = 3
        s <- s + d
    let ov = match o with | Some k -> k | None -> 0
    let rv = match res with | Ok k -> k | Error _ -> -1
    s + ov + rv

let unitMut (n: int) =
    let mutable k = 0
    for i = 1 to n do
        let inc = i + 1 in k <- k + inc
    while k < 20 do
        if k % 2 == 0 then k <- k + 1 else k <- k + 3

let consumePair (p: int * float) =
    let a = fst p
    let b = snd p
    if a > 0 then (a + 1, b + 1.0) else (0, 0.0)

let copyRec (r: PairRec) =
    let r2 = { r with X = r.X + 1 }
    if r2.X > 0 then r2 else r

let mkListNative (n: int) =
    let xs = [1; 2; n]
    if n > 0 then xs else [0]

let mkArrNative (n: int) =
    let a = [| 1; 2; n |]
    if n > 0 then a else [| 0 |]

let passRes (r: Result<int, string>) =
    match r with
    | Ok v -> Ok (v + 1)
    | Error e -> Error e

let boxedLoops (fnBound: int -> int) (xs: int list) =
    let mutable acc = 0
    for i = fnBound 1 to fnBound 3 do
        acc <- acc + i
    let mutable k = 0
    while (fnBound k) < 3 do
        k <- k + 1
    let useRes =
        let use res = "r"
        acc + k + String.length res
    useRes

(useAll 4, unitMut 3, consumePair (2, 1.5), copyRec { X = 1; Y = 2.0 }, mkListNative 3, mkArrNative 3, passRes (Ok 1), boxedLoops (fn z -> z) [1; 2])
`)
	np, nroot, err := parser.ParseSource(nativeCompSrc, nil)
	if err != nil {
		t.Fatalf("parse nativeCompSrc failed: %v", err)
	}
	nchk := types.NewChecker(np.Arena, nil)
	if _, err := nchk.Infer(nroot); err != nil {
		t.Fatalf("infer nativeCompSrc failed: %v", err)
	}
	nprog := ir.Lower(np.Arena, nchk.Types, nroot)
	ir.Optimize(nprog)
	ngoOut, err := EmitGoSource(nprog)
	if err != nil {
		t.Fatalf("EmitGoSource nativeCompSrc failed: %v", err)
	}
	if !strings.Contains(string(ngoOut), "func evalAOT(") || !strings.Contains(string(ngoOut), "// Native unboxed Go function for") {
		t.Fatalf("expected native unboxed Go synthesis in emitted source")
	}

	// Direct-IR EmitGoSource coverage for fallback PrimForTo (non-Range List/Array) and boxed PrimNeg/PrimNot
	fbProg := ir.NewProgram(16, token.NewStringTable(256, 32))
	one := fbProg.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
	st, cnt := fbProg.AddExtra([]ir.InstrID{one})
	lst := fbProg.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocList, Arg0: st, Arg1: cnt})
	xSym := fbProg.Strings.InternString("x")
	unit := fbProg.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstUnit})
	forNonRange := fbProg.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimForTo, Arg0: uint32(lst), Arg1: uint32(unit), Data: uint64(xSym)})
	dynSym := fbProg.Strings.InternString("dyn")
	dynLoad := fbProg.Emit(ir.IRInstr{Kind: ir.IRVar, Data: uint64(dynSym)})
	boxedNeg := fbProg.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimNeg, Arg0: uint32(dynLoad)})
	boxedNot := fbProg.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimNot, Arg0: uint32(dynLoad)})
	seqSt, seqCnt := fbProg.AddExtra([]ir.InstrID{forNonRange, boxedNeg, boxedNot})
	fbProg.Root = fbProg.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqBlock, Arg0: seqSt, Arg1: seqCnt})
	fbOut, err := EmitGoSource(fbProg)
	if err != nil {
		t.Fatalf("EmitGoSource fallback IR failed: %v", err)
	}
	fbStr := string(fbOut)
	if !strings.Contains(fbStr, "unary negation requires numeric value") || !strings.Contains(fbStr, "not requires bool") {
		t.Fatalf("expected boxed PrimNeg/PrimNot emission in fallback IR")
	}
}

func TestCompileCacheInvalidatesSubdirectoryModuleAndGuards(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	subDir := filepath.Join(dir, "Sub")
	if err := os.MkdirAll(subDir, 0o755); err != nil {
		t.Fatal(err)
	}
	helperPath := filepath.Join(subDir, "Helper.fml")
	if err := os.WriteFile(helperPath, []byte("let value = 10\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	srcPath := filepath.Join(dir, "app.fml")
	if err := os.WriteFile(srcPath, []byte("open Sub.Helper\nvalue + 1\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	evalProg := func(prog *ir.Program) int64 {
		t.Helper()
		vm := runtime.NewVM(prog)
		v, err := vm.Run()
		if err != nil {
			t.Fatalf("vm.Run failed: %v", err)
		}
		iv, ok := v.(runtime.IntVal)
		if !ok {
			t.Fatalf("expected IntVal, got %T (%v)", v, v)
		}
		return iv.V
	}

	prog1, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile initial failed: %v", err)
	}
	if got := evalProg(prog1); got != 11 {
		t.Fatalf("expected initial result 11, got %d", got)
	}
	if hits := CacheHits(srcPath); hits != 0 {
		t.Fatalf("expected 0 cache hits after first compile, got %d", hits)
	}

	// Second compile with unchanged files must hit CompileCache.
	prog2, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile cached failed: %v", err)
	}
	if got := evalProg(prog2); got != 11 {
		t.Fatalf("expected cached result 11, got %d", got)
	}
	if hits := CacheHits(srcPath); hits != 1 {
		t.Fatalf("expected 1 cache hit on unchanged subdirectory module, got %d", hits)
	}

	d1, err := computeCompilationDigest(srcPath)
	if err != nil {
		t.Fatalf("digest 1 failed: %v", err)
	}

	// Modify Sub/Helper.fml: digest must change and CompileCache must invalidate.
	if err := os.WriteFile(helperPath, []byte("let value = 41\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	d2, err := computeCompilationDigest(srcPath)
	if err != nil {
		t.Fatalf("digest 2 failed: %v", err)
	}
	if d1 == d2 {
		t.Fatalf("expected compilation digest to change when Sub/Helper.fml changes")
	}

	prog3, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile after Sub/Helper edit failed: %v", err)
	}
	if got := evalProg(prog3); got != 42 {
		t.Fatalf("expected invalidated recompile result 42, got %d", got)
	}
	if hits := CacheHits(srcPath); hits != 0 {
		t.Fatalf("expected cache entry reset (0 hits) after subdirectory invalidation, got %d", hits)
	}

	// Nested schema files (.json, .env.*) in subdirectories also invalidate digest.
	nestedEnv := filepath.Join(subDir, ".env.local")
	if err := os.WriteFile(nestedEnv, []byte("MODE=dev\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	d3, err := computeCompilationDigest(srcPath)
	if err != nil {
		t.Fatalf("digest 3 failed: %v", err)
	}
	if d2 == d3 {
		t.Fatalf("expected compilation digest to change when Sub/.env.local is added")
	}

	// Guard checks: hidden dirs (.git), node_modules, symlinks (including loops),
	// and files deeper than maxDigestWalkDepth must be skipped safely.
	for _, skipDir := range []string{filepath.Join(dir, ".git"), filepath.Join(dir, "node_modules")} {
		if err := os.MkdirAll(skipDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(skipDir, "ignored.fml"), []byte("let x = 1\n"), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Symlink(dir, filepath.Join(dir, "loop_link")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(helperPath, filepath.Join(dir, "file_link.fml")); err != nil {
		t.Fatal(err)
	}
	deepDir := dir
	for i := 0; i <= maxDigestWalkDepth; i++ {
		deepDir = filepath.Join(deepDir, fmt.Sprintf("d%d", i+1))
	}
	if err := os.MkdirAll(deepDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(deepDir, "too_deep.fml"), []byte("let deep = 9\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	d4, err := computeCompilationDigest(srcPath)
	if err != nil {
		t.Fatalf("digest 4 failed: %v", err)
	}
	if d3 != d4 {
		t.Fatalf("expected hidden dirs, node_modules, symlinks, and depth>%d files to be skipped", maxDigestWalkDepth)
	}
}

func TestEmbeddedRuntimeWorkspaceExtractionAndAOTBuild(t *testing.T) {
	modRoot, err := resolveModuleRoot()
	if err != nil {
		t.Fatalf("resolveModuleRoot failed: %v", err)
	}

	// Build an in-memory fs.FS mirroring root embed.go (go.mod + the 6 runtime packages,
	// including *_test.go files so extraction filtering is exercised).
	mapFS := make(fstest.MapFS)
	goModBytes, err := os.ReadFile(filepath.Join(modRoot, "go.mod"))
	if err != nil {
		t.Fatal(err)
	}
	mapFS["go.mod"] = &fstest.MapFile{Data: goModBytes, Mode: 0o644}

	pkgDirs := []string{
		"internal/token",
		"internal/ast",
		"internal/types",
		"internal/ir",
		"internal/runtime",
		"internal/stdlib",
	}
	for _, relDir := range pkgDirs {
		absDir := filepath.Join(modRoot, filepath.FromSlash(relDir))
		err := filepath.WalkDir(absDir, func(path string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			rel, err := filepath.Rel(modRoot, path)
			if err != nil {
				return err
			}
			relSlash := filepath.ToSlash(rel)
			if d.IsDir() {
				mapFS[relSlash] = &fstest.MapFile{Mode: fs.ModeDir | 0o755}
				return nil
			}
			data, err := os.ReadFile(path)
			if err != nil {
				return err
			}
			mapFS[relSlash] = &fstest.MapFile{Data: data, Mode: 0o644}
			return nil
		})
		if err != nil {
			t.Fatalf("collect %s: %v", relDir, err)
		}
	}

	// Verify SetEmbeddedRuntime / getEmbeddedRuntime round-trip.
	prevFS := getEmbeddedRuntime()
	t.Cleanup(func() { SetEmbeddedRuntime(prevFS) })
	SetEmbeddedRuntime(mapFS)
	if getEmbeddedRuntime() == nil {
		t.Fatalf("expected getEmbeddedRuntime to return registered FS")
	}

	// Verify stageEmbeddedRuntimeWorkspace writes go.mod + non-test .go files and skips *_test.go.
	extractDir := t.TempDir()
	if err := stageEmbeddedRuntimeWorkspace(extractDir, mapFS); err != nil {
		t.Fatalf("stageEmbeddedRuntimeWorkspace failed: %v", err)
	}
	if _, err := os.Stat(filepath.Join(extractDir, "go.mod")); err != nil {
		t.Fatalf("expected extracted go.mod: %v", err)
	}
	if _, err := os.Stat(filepath.Join(extractDir, "internal", "runtime", "vm.go")); err != nil {
		t.Fatalf("expected extracted internal/runtime/vm.go: %v", err)
	}
	if _, err := os.Stat(filepath.Join(extractDir, "internal", "runtime", "vm_test.go")); !os.IsNotExist(err) {
		t.Fatalf("expected *_test.go files to be skipped during extraction, stat err=%v", err)
	}

	// Compile a small program to Go source and build via the embedded fallback path.
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "embed_app.fml")
	if err := os.WriteFile(srcPath, []byte("let rec sum n acc = if n <= 0 then acc else sum (n - 1) (acc + n)\nsum 10 0\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	goSrc, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}

	// 1. Missing module root + embedded FS present -> must build and run via embedded fallback.
	outBin := filepath.Join(tmpDir, "embed_bin")
	notFoundErr := fmt.Errorf("%w; test fallback", errModuleRootNotFound)
	if err := buildGoBinary(goSrc, outBin, "", notFoundErr, mapFS); err != nil {
		t.Fatalf("buildGoBinary embedded fallback failed: %v", err)
	}
	out, err := exec.Command(outBin).CombinedOutput()
	if err != nil {
		t.Fatalf("running embedded-built AOT binary failed: %v\n%s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "55" {
		t.Fatalf("expected \"55\", got %q", got)
	}

	// 2. Explicit invalid FML_ROOT error -> must return error instead of falling back.
	explicitErr := errors.New(`FML_ROOT="/bad/path" does not contain the fml go.mod module`)
	if err := buildGoBinary(goSrc, filepath.Join(tmpDir, "bad_root_bin"), "", explicitErr, mapFS); !errors.Is(err, explicitErr) {
		t.Fatalf("expected explicit FML_ROOT error to be returned, got %v", err)
	}

	// 3. Missing module root + nil embedded FS -> must return errModuleRootNotFound.
	if err := buildGoBinary(goSrc, filepath.Join(tmpDir, "no_embed_bin"), "", notFoundErr, nil); !errors.Is(err, errModuleRootNotFound) {
		t.Fatalf("expected errModuleRootNotFound when embedded FS is nil, got %v", err)
	}
}

func BenchmarkEmitGoSource(b *testing.B) {
	src := []byte(`
let rec sumTo n acc =
    if n <= 0 then acc else sumTo (n - 1) (acc + n)
let xs = [1; 2; 3; 4; 5] |> List.map (fn x -> x * 2) |> List.sum
sumTo 100 0 + xs
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		b.Fatal(err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		b.Fatal(err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	ir.Optimize(prog)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := EmitGoSource(prog); err != nil {
			b.Fatal(err)
		}
	}
}
