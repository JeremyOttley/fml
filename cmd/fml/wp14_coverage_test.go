package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// TestWP14_ExecOptionsTimeoutMaxStepsAndErrors covers ExecuteSourceWithOptions and
// ExecuteFileWithOptions step limits, timeouts, args, warnings, and error paths.
func TestWP14_ExecOptionsTimeoutMaxStepsAndErrors(t *testing.T) {
	t.Parallel()

	// Parse error & type error in ExecuteSourceWithOptions
	if _, err := ExecuteSourceWithOptions([]byte("let = ("), nil, ExecOptions{}); err == nil {
		t.Errorf("expected parse error")
	}
	if _, err := ExecuteSourceWithOptions([]byte("1 + \"x\""), nil, ExecOptions{}); err == nil {
		t.Errorf("expected type error")
	}

	// MaxSteps limit exceeded in ExecuteSourceWithOptions
	loopSrc := []byte("let rec spin n = spin (n + 1)\nspin 0\n")
	if _, err := ExecuteSourceWithOptions(loopSrc, nil, ExecOptions{MaxSteps: 200}); err == nil {
		t.Errorf("expected step limit error from ExecuteSourceWithOptions")
	}

	// Timeout exceeded in ExecuteSourceWithOptions
	if _, err := ExecuteSourceWithOptions(loopSrc, nil, ExecOptions{Timeout: 15 * time.Millisecond}); err == nil {
		t.Errorf("expected timeout error from ExecuteSourceWithOptions")
	}

	// Args passed to ExecuteSourceWithOptions
	var out bytes.Buffer
	if _, err := ExecuteSourceWithOptions([]byte("let a = Sys.args ()\nprintfn (string (List.length a))\n"), &out, ExecOptions{Args: []string{"one", "two"}}); err != nil {
		t.Fatalf("ExecuteSourceWithOptions with Args failed: %v", err)
	}
	if strings.TrimSpace(out.String()) != "2" {
		t.Errorf("expected 2 args, got %q", out.String())
	}

	// ExecuteFileWithOptions: step limit, timeout, args, and malformed manifest error
	dir := t.TempDir()
	loopFile := filepath.Join(dir, "loop.fml")
	if err := os.WriteFile(loopFile, loopSrc, 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := ExecuteFileWithOptions(loopFile, nil, ExecOptions{MaxSteps: 200}); err == nil {
		t.Errorf("expected step limit error from ExecuteFileWithOptions")
	}
	if _, err := ExecuteFileWithOptions(loopFile, nil, ExecOptions{Timeout: 15 * time.Millisecond}); err == nil {
		t.Errorf("expected timeout error from ExecuteFileWithOptions")
	}

	badProj := t.TempDir()
	if err := os.WriteFile(filepath.Join(badProj, "fml.toml"), []byte("[broken"), 0o644); err != nil {
		t.Fatal(err)
	}
	badEntry := filepath.Join(badProj, "main.fml")
	if err := os.WriteFile(badEntry, []byte("1 + 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := ExecuteFileWithOptions(badEntry, nil, ExecOptions{}); err == nil {
		t.Errorf("expected manifest validation error in ExecuteFileWithOptions")
	}
}

// TestWP14_CLIFlagAndErrorExitPaths tests CLI subcommand flags, error exits,
// timeout/max-steps via CLI, fmt/doc/test/bench/build/emit-go/check/lsp/repl, and writeFileAtomic.
func TestWP14_CLIFlagAndErrorExitPaths(t *testing.T) {
	dir := t.TempDir()
	validFile := filepath.Join(dir, "ok.fml")
	loopFile := filepath.Join(dir, "loop.fml")
	brokenFile := filepath.Join(dir, "broken.fml")
	unfmtFile := filepath.Join(dir, "unfmt.fml")
	_ = os.WriteFile(validFile, []byte("let x = 1 + 2\nx\n"), 0o644)
	_ = os.WriteFile(loopFile, []byte("let rec spin n = spin (n + 1)\nspin 0\n"), 0o644)
	_ = os.WriteFile(brokenFile, []byte("let = (\n"), 0o644)
	_ = os.WriteFile(unfmtFile, []byte("let   x=1+2\n"), 0o644)

	runCmd := func(stdin string, args ...string) (int, string, string) {
		var out, errBuf bytes.Buffer
		code := run(args, strings.NewReader(stdin), &out, &errBuf)
		return code, out.String(), errBuf.String()
	}

	// Basic usage & unknown flag exits
	errorCmds := [][]string{
		{},
		{"test", "--unknown"},
		{"test", filepath.Join(dir, "missing_dir")},
		{"bench", "--unknown"},
		{"bench", filepath.Join(dir, "missing_dir")},
		{"fmt"},
		{"fmt", "--width"},
		{"fmt", "--width", "0", validFile},
		{"fmt", "--width=abc", validFile},
		{"fmt", "--unknown", validFile},
		{"fmt", "-w"},
		{"fmt", "-w", "-"},
		{"fmt", filepath.Join(dir, "missing.fml")},
		{"fmt", brokenFile},
		{"fmt", "--check", unfmtFile},
		{"doc", "--unknown"},
		{"doc", "NoSuchSymbolAnywhere"},
		{"doc", brokenFile},
		{"init", "--unknown"},
		{"check", "--unknown"},
		{"check", validFile, validFile},
		{"check", brokenFile},
		{"build", "-o"},
		{"build", "-o="},
		{"build", "--unknown", validFile},
		{"build", brokenFile},
		{"emit-go", "--unknown", validFile},
		{"emit-go", brokenFile},
		{"run", "--unknown", validFile},
		{"run", "--max-steps", "100", loopFile},
		{"run", "--timeout", "15ms", loopFile},
		{"--unknown"},
	}
	for _, argv := range errorCmds {
		code, _, _ := runCmd("", argv...)
		if code != 1 {
			t.Errorf("run(%v) exit code = %d, want 1", argv, code)
		}
	}

	// LSP error exit (malformed Content-Length header) and REPL normal exit
	if code, _, _ := runCmd("Content-Length: notanumber\r\n\r\n", "lsp"); code != 1 {
		t.Errorf("expected exit 1 for malformed LSP stream, got %d", code)
	}
	if code, _, _ := runCmd(":quit\n", "repl"); code != 0 {
		t.Errorf("expected exit 0 for repl :quit, got %d", code)
	}

	// fmt stdin with --check, -l, --width=40, parse error, and `--` separator + directory walk with hidden dir
	if code, _, _ := runCmd("let x=1+2\n", "fmt", "--check", "-"); code != 1 {
		t.Errorf("fmt --check - on unformatted stdin = %d, want 1", code)
	}
	if code, out, _ := runCmd("let x=1+2\n", "fmt", "-l", "-"); code != 0 || !strings.Contains(out, "<stdin>") {
		t.Errorf("fmt -l - = (%d, %q)", code, out)
	}
	if code, _, _ := runCmd("let = (", "fmt", "-"); code != 1 {
		t.Errorf("fmt - on syntax error = %d, want 1", code)
	}
	if code, out, _ := runCmd("", "fmt", "--width=40", "--", unfmtFile); code != 0 || !strings.Contains(out, "let x = 1 + 2") {
		t.Errorf("fmt --width=40 -- = (%d, %q)", code, out)
	}

	// Directory walks with hidden dir skipped for fmt, test, and bench
	walkDir := t.TempDir()
	hiddenDir := filepath.Join(walkDir, ".hidden")
	_ = os.MkdirAll(hiddenDir, 0o755)
	_ = os.WriteFile(filepath.Join(hiddenDir, "bad_test.fml"), []byte("let = (\n"), 0o644)
	_ = os.WriteFile(filepath.Join(walkDir, "ok_test.fml"), []byte("Test.assert \"ok\" true\n"), 0o644)
	_ = os.WriteFile(filepath.Join(walkDir, "b.fml"), []byte("let bench_one () = 1 + 1\n"), 0o644)
	if code, _, stderr := runCmd("", "fmt", "-w", walkDir+"/..."); code != 0 {
		t.Errorf("fmt -w dir/... failed (%d): %s", code, stderr)
	}
	if code, out, stderr := runCmd("", "test", walkDir+"/..."); code != 0 || !strings.Contains(out, "PASS") {
		t.Errorf("test dir/... = (%d, %q, %q)", code, out, stderr)
	}
	if code, out, stderr := runCmd("", "bench", walkDir+"/..."); code != 0 || !strings.Contains(out, "BENCH") {
		t.Errorf("bench dir/... = (%d, %q, %q)", code, out, stderr)
	}
	// Non-recursive bench directory & failing bench file
	if code, _, stderr := runCmd("", "bench", walkDir); code != 0 {
		t.Errorf("bench dir failed (%d): %s", code, stderr)
	}
	badBench := filepath.Join(dir, "bad_bench.fml")
	_ = os.WriteFile(badBench, []byte("let bench_boom () = 1 / 0\n"), 0o644)
	if code, _, _ := runCmd("", "bench", badBench); code != 1 {
		t.Errorf("bench bad_bench = %d, want 1", code)
	}

	// doc: all symbols (empty query), module query (`List`), and single builtin (`print`)
	if code, out, _ := runCmd("", "doc"); code != 0 || !strings.Contains(out, "val ") {
		t.Errorf("doc empty = (%d, len=%d)", code, len(out))
	}
	if code, out, _ := runCmd("", "doc", "List"); code != 0 || !strings.Contains(out, "List.") {
		t.Errorf("doc List = (%d, %q)", code, out)
	}
	if code, out, _ := runCmd("", "doc", "print"); code != 0 || !strings.Contains(out, "val print") {
		t.Errorf("doc print = (%d, %q)", code, out)
	}

	// parseBuildArgs with `--` and `-o=out` and `--max-steps` / `--timeout`
	srcP, outB, aot, err := parseBuildArgs([]string{"--max-steps", "500", "--timeout", "2s", "-o=mybin", validFile, "--", "arg1"})
	if err != nil || srcP != validFile || outB != "mybin" || aot.MaxSteps != 500 || aot.Timeout != 2*time.Second {
		t.Errorf("parseBuildArgs = (%q, %q, %+v, %v)", srcP, outB, aot, err)
	}

	// Build with unwritable outDir (file blocking parent directory)
	blocker := filepath.Join(dir, "blocker_file")
	_ = os.WriteFile(blocker, []byte("x"), 0o644)
	if code, _, _ := runCmd("", "build", validFile, "-o", filepath.Join(blocker, "nested", "bin")); code != 1 {
		t.Errorf("expected exit 1 when build -o parent is a file, got %d", code)
	}

	// Manifest-based CLI error paths (broken fml.toml and missing entry in cwd)
	origWD, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(origWD) }()

	brokenProj := t.TempDir()
	_ = os.WriteFile(filepath.Join(brokenProj, "fml.toml"), []byte("[unclosed"), 0o644)
	if err := os.Chdir(brokenProj); err != nil {
		t.Fatal(err)
	}
	for _, sub := range [][]string{{"check"}, {"build"}, {"emit-go"}, {"run"}} {
		if code, _, _ := runCmd("", sub...); code != 1 {
			t.Errorf("run(%v) in broken fml.toml dir = %d, want 1", sub, code)
		}
	}

	noEntryProj := t.TempDir()
	_ = os.WriteFile(filepath.Join(noEntryProj, "fml.toml"), []byte("[package]\nname = \"empty\"\n"), 0o644)
	if err := os.Chdir(noEntryProj); err != nil {
		t.Fatal(err)
	}
	if code, _, _ := runCmd("", "check"); code != 1 {
		t.Errorf("check in manifest without entry = %d, want 1", code)
	}
	if code, _, _ := runCmd("", "run"); code != 1 {
		t.Errorf("run in manifest without entry = %d, want 1", code)
	}

	// Also test writeFileAtomic error paths: nonexistent dir & rename onto non-empty dir
	if err := writeFileAtomic(filepath.Join(dir, "no_such_dir", "f.fml"), []byte("x"), 0o644); err == nil {
		t.Errorf("expected error for writeFileAtomic in missing dir")
	}
	targetDir := filepath.Join(dir, "nonempty_target_dir")
	_ = os.MkdirAll(targetDir, 0o755)
	_ = os.WriteFile(filepath.Join(targetDir, "keep"), []byte("x"), 0o644)
	if err := writeFileAtomic(targetDir, []byte("x"), 0o644); err == nil {
		t.Errorf("expected error when writeFileAtomic renames over non-empty directory")
	}
}
