package codegen

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"fml/internal/runtime"
	"fml/internal/stdlib"
)

func runVMSourceForWP05(t *testing.T, src string) string {
	t.Helper()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "vm.fml")
	if err := os.WriteFile(srcPath, []byte(src), 0o600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}
	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	vm := runtime.NewVM(prog)
	stdlib.RegisterAll(vm)
	val, err := vm.Run()
	if err != nil {
		t.Fatalf("VM run failed: %v", err)
	}
	return strings.TrimSpace(val.String())
}

// TestWP05_AOTNativeGuardsAndFloatPrecision covers BE-05:
// - Native AOT int div/mod-by-zero caught as Failure by try..with (no uncaught Go panic)
// - Native AOT List.head [], List.tail [], Array.get out-of-bounds caught as Failure
// - try..finally cleanup runs when native AOT helper raises
// - ConstFloat emitted via math.Float64frombits preserves full IEEE-754 precision, -0.0, NaN, ±Inf
// - Float 1.0 / 0.0 yields +Inf in both boxed and unboxed AOT matching VM
func TestWP05_AOTNativeGuardsAndFloatPrecision(t *testing.T) {
	t.Parallel()
	src := `
// 1. Native int div/mod by zero caught by try..with
let rec divRec n a b = if n == 0 then a / b else divRec (n - 1) a b
let rec modRec n a b = if n == 0 then a % b else modRec (n - 1) a b
let divCaught =
    try divRec 1 10 0 with
    | _ -> -1
let divMsg =
    try
        ignore (divRec 1 10 0)
        "ok"
    with
    | Failure msg -> msg
let modCaught =
    try modRec 1 10 0 with
    | _ -> -2
let modMsg =
    try
        ignore (modRec 1 10 0)
        "ok"
    with
    | Failure msg -> msg

// 2. Native List.head [], List.tail [], and Array.get out-of-bounds caught by try..with
let rec headRec n (xs: int list) = if n == 0 then List.head xs else headRec (n - 1) xs
let rec tailRec n (xs: int list) = if n == 0 then List.tail xs else tailRec (n - 1) xs
let rec arrGetRec n (arr: int array) i = if n == 0 then Array.get arr i else arrGetRec (n - 1) arr i

let headCaught =
    try headRec 1 [] with
    | Failure _ -> -3
let tailCaught =
    try List.length (tailRec 1 []) with
    | Failure _ -> -4
let arrCaught =
    try arrGetRec 1 [| 10; 20 |] 5 with
    | Failure _ -> -5

// 3. try..finally runs cleanup when native helper raises
let mutable finRan = 0
let finCaught =
    try
        try
            divRec 1 10 0
        finally
            finRan <- finRan + 1
    with
    | Failure _ -> finRan

// 4. Full IEEE-754 precision for ConstFloat (no %g truncation to 6 digits)
let pi16 = 3.141592653589793
let preciseDiff = pi16 - 3.14159
let preciseOk = preciseDiff > 0.00000265 && preciseDiff < 0.00000266
let exactPi = pi16 == Math.pi

// 5. Constant-folded NaN, +Inf, -Inf, and -0.0 build cleanly and match VM
let posInfFolded = 1e308 * 10.0
let negInfFolded = (-1e308) * 10.0
let nanFolded = posInfFolded - posInfFolded
let negZero = -0.0
let invNegZero = 1.0 / negZero

// 6. Float division by zero yields +Inf / -Inf / NaN in both boxed & unboxed AOT
let rec fdivRec n (a: float) (b: float) = if n == 0 then a / b else fdivRec (n - 1) a b
let mutable zeroF = 0.0
let fdivTopConst = 1.0 / 0.0
let fdivTopVar = 1.0 / zeroF
let fdivNative = fdivRec 1 1.0 0.0
let fdivNan = fdivRec 1 0.0 0.0

let floatChecks = (
    preciseOk,
    exactPi,
    posInfFolded == fdivTopConst,
    negInfFolded == invNegZero,
    fdivTopConst == fdivTopVar,
    fdivTopConst == fdivNative,
    nanFolded <> nanFolded,
    fdivNan <> fdivNan
)

(divCaught, divMsg, modCaught, modMsg, headCaught, tailCaught, arrCaught, finCaught, floatChecks)
`
	vmOut := runVMSourceForWP05(t, src)
	aotOut := runAOTSource(t, "wp05_be05", src)

	want := "(-1, division by zero, -2, modulo by zero, -3, -4, -5, 1, (true, true, true, true, true, true, true, true))"
	if vmOut != want {
		t.Fatalf("VM output mismatch:\n got: %s\nwant: %s", vmOut, want)
	}
	if aotOut != vmOut {
		t.Fatalf("AOT output mismatch vs VM:\n aot: %s\n  vm: %s", aotOut, vmOut)
	}
}

// TestWP05_AOTFatalStepLimitNotCaughtByTryWith verifies that fatal step-limit
// aborts remain uncatchable by try..with after evalAOT catches aotGuardAbort.
func TestWP05_AOTFatalStepLimitNotCaughtByTryWith(t *testing.T) {
	t.Parallel()
	src := `
let rec spin n = if n == 0 then 0 else spin (n + 1)
try spin 1 with
| _ -> -99
`
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "fatal_step.fml")
	binPath := filepath.Join(tmpDir, "fatal_step_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0o600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath, "--max-steps", "500").CombinedOutput()
	if err == nil {
		t.Fatalf("expected non-zero exit when step limit exceeded inside try..with, got output: %s", string(out))
	}
	if !strings.Contains(string(out), "step limit exceeded") {
		t.Fatalf("expected step limit exceeded error, got: %s", string(out))
	}
}
