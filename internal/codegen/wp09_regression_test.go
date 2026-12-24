package codegen

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/types"
)

func TestWP09_BE12_AOTPositionalArgsAndUnifiedSteps(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()

	// 1. Positional CLI args before `--` must be preserved in Sys.args ()
	srcArgs := `
let args = Sys.args ()
printfn (String.join "," args)
`
	srcPath := filepath.Join(dir, "args.fml")
	binPath := filepath.Join(dir, "args_bin")
	if err := os.WriteFile(srcPath, []byte(srcArgs), 0o600); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath, "foo", "bar").CombinedOutput()
	if err != nil {
		t.Fatalf("run failed: %v\n%s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "foo,bar" {
		t.Fatalf("BE-12: expected Sys.args() == 'foo,bar', got %q", got)
	}
	// Positional args before `--` AND after `--` alongside guard flags
	out2, err := exec.Command(binPath, "--max-steps", "100000", "a", "--", "--max-steps", "b").CombinedOutput()
	if err != nil {
		t.Fatalf("run with flags + -- failed: %v\n%s", err, string(out2))
	}
	if got := strings.TrimSpace(string(out2)); got != "a,--max-steps,b" {
		t.Fatalf("BE-12: expected Sys.args() == 'a,--max-steps,b', got %q", got)
	}

	// 2. Generated AOT source must unify step counting on vm (no separate aotSteps counter)
	srcProg := `
let rec spin n acc =
    if n <= 0 then acc else spin (n - 1) (acc + 1)
spin 100 0
`
	p, root, err := parser.ParseSource([]byte(srcProg), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	ir.Optimize(prog)
	goSrc, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	if strings.Contains(string(goSrc), "aotSteps") {
		t.Fatalf("BE-12: generated AOT code still uses split aotSteps counter instead of unifying on vm")
	}
}

func TestWP09_BE17_SkipUnreachableDeadIRInEvalAOTInner(t *testing.T) {
	t.Parallel()

	src := `
let dead1 = 10 + 20
let dead2 = dead1 * 30
let dead3 = dead2 + 40
42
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
	ir.Optimize(prog)

	goSrc, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	code := string(goSrc)
	start := strings.Index(code, "func evalAOTInner(")
	if start < 0 {
		t.Fatalf("missing evalAOTInner in generated Go source")
	}
	end := strings.Index(code[start:], "\nfunc buildProgram(")
	if end < 0 {
		t.Fatalf("missing buildProgram after evalAOTInner")
	}
	inner := code[start : start+end]
	caseCount := strings.Count(inner, "\t\tcase ")
	if caseCount > 2 {
		t.Fatalf("BE-17: expected dead IR instructions to be skipped in evalAOTInner, got %d cases (total Instrs=%d)", caseCount, len(prog.Instrs))
	}
}

func TestWP09_AOTParityShadowingAndEquality(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()

	src := `
let a = 100
let x = (let a = 1 in a + 1)
let List = { length = 42 }
let arr = [|1; 2; 3|]
let arr2 = Array.rev (Array.rev arr)
Array.set arr2 0 99
let nan = 0.0 / 0.0
printfn ($"{a}|{x}|{List.length}|{Array.get arr 0}|{[|1; 2|] = [|1; 2|]}|{(10, 0) < (2, 0)}|{nan <= 1.0}")
`
	srcPath := filepath.Join(dir, "parity.fml")
	binPath := filepath.Join(dir, "parity_bin")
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
	want := "100|2|42|1|true|false|false"
	if got := strings.TrimSpace(string(out)); got != want {
		t.Fatalf("WP-09 AOT parity: got %q, want %q", got, want)
	}
}

func TestWP09_BE17_SymlinkFailureFallback(t *testing.T) {
	// Not parallel: temporarily injects failing symlinkFunc to simulate Windows without symlink privilege.
	origSymlink := symlinkFunc
	symlinkFunc = func(_, _ string) error {
		return errors.New("simulated symlink privilege error")
	}
	defer func() { symlinkFunc = origSymlink }()

	dir := t.TempDir()
	srcPath := filepath.Join(dir, "hello.fml")
	if err := os.WriteFile(srcPath, []byte("printfn \"symlink-fallback-ok\"\n"), 0o600); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	prog, err := CompileFile(srcPath)
	if err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	goSrc, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	modRoot, modErr := resolveModuleRoot()
	if modErr != nil {
		t.Fatalf("resolveModuleRoot failed: %v", modErr)
	}

	// 1. Fallback to copyModuleRootWorkspace when embeddedFS == nil
	binCopy := filepath.Join(dir, "hello_copy_bin")
	if err := buildGoBinary(goSrc, binCopy, modRoot, nil, nil); err != nil {
		t.Fatalf("BE-17: buildGoBinary copy fallback failed: %v", err)
	}
	out1, err := exec.Command(binCopy).CombinedOutput()
	if err != nil || strings.TrimSpace(string(out1)) != "symlink-fallback-ok" {
		t.Fatalf("BE-17: copy fallback binary failed: out=%q err=%v", string(out1), err)
	}

	// 2. Fallback to stageEmbeddedRuntimeWorkspace when embeddedFS != nil
	binEmb := filepath.Join(dir, "hello_emb_bin")
	if err := buildGoBinary(goSrc, binEmb, modRoot, nil, os.DirFS(modRoot)); err != nil {
		t.Fatalf("BE-17: buildGoBinary embedded fallback failed: %v", err)
	}
	out2, err := exec.Command(binEmb).CombinedOutput()
	if err != nil || strings.TrimSpace(string(out2)) != "symlink-fallback-ok" {
		t.Fatalf("BE-17: embedded fallback binary failed: out=%q err=%v", string(out2), err)
	}
}
