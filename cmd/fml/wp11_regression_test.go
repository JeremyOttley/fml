package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"
)

func runCLIForWP11(stdin string, args ...string) (int, string, string) {
	var out, errBuf bytes.Buffer
	code := run(args, strings.NewReader(stdin), &out, &errBuf)
	return code, out.String(), errBuf.String()
}

func TestST21UsageIncludesInit(t *testing.T) {
	code, _, stderr := runCLIForWP11("")
	if code != 1 {
		t.Fatalf("expected exit 1 with no args, got %d", code)
	}
	if !strings.Contains(stderr, "init") {
		t.Fatalf("expected usage text to include 'init', got: %q", stderr)
	}
}

func TestST21RejectsUnknownFlags(t *testing.T) {
	origWD, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(origWD) }()

	tmpDir := t.TempDir()
	if err := os.Chdir(tmpDir); err != nil {
		t.Fatal(err)
	}
	okFile := filepath.Join(tmpDir, "ok.fml")
	if err := os.WriteFile(okFile, []byte("1 + 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	cases := []struct {
		name string
		args []string
	}{
		{"top_level_long_flag", []string{"--nonexistent"}},
		{"top_level_short_flag", []string{"-z"}},
		{"run_unknown_flag", []string{"run", "--bogus", okFile}},
		{"run_unknown_short", []string{"run", "-x", okFile}},
		{"build_unknown_flag", []string{"build", "--bogus", okFile}},
		{"emit_go_unknown_flag", []string{"emit-go", "--bogus", okFile}},
		{"check_unknown_flag", []string{"check", "--bogus"}},
		{"fmt_unknown_long_flag", []string{"fmt", "--bogus", okFile}},
		{"fmt_unknown_short_flag", []string{"fmt", "-z", okFile}},
		{"test_unknown_flag", []string{"test", "--bogus"}},
		{"bench_unknown_flag", []string{"bench", "--bogus"}},
		{"doc_unknown_flag", []string{"doc", "--bogus"}},
		{"init_unknown_flag", []string{"init", "--bogus"}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			code, _, stderr := runCLIForWP11("", tc.args...)
			if code != 1 {
				t.Fatalf("args=%v: expected exit 1, got %d (stderr=%q)", tc.args, code, stderr)
			}
			if !strings.Contains(strings.ToLower(stderr), "unknown flag") {
				t.Fatalf("args=%v: expected 'unknown flag' error, got stderr=%q", tc.args, stderr)
			}
		})
	}

	// Ensure flags after `--` still pass through to Sys.args () cleanly.
	argsFile := filepath.Join(tmpDir, "args.fml")
	if err := os.WriteFile(argsFile, []byte("Sys.args () |> List.length\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	code, stdout, stderr := runCLIForWP11("", "run", argsFile, "--", "--custom-flag", "-z")
	if code != 0 || strings.TrimSpace(stdout) != "2" || stderr != "" {
		t.Fatalf("expected `--` passthrough to succeed with 2 args, got code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}
}

func TestST21ParseBuildArgsWithFlagsAndManifestOutputPath(t *testing.T) {
	origWD, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(origWD) }()

	projDir := t.TempDir()
	if err := os.MkdirAll(filepath.Join(projDir, "src"), 0o755); err != nil {
		t.Fatal(err)
	}
	manifest := `
[package]
name = "rocket"
entry = "src/main.fml"

[build]
output = "bin/rocket_bin"
`
	if err := os.WriteFile(filepath.Join(projDir, "fml.toml"), []byte(manifest), 0o644); err != nil {
		t.Fatal(err)
	}
	mainPath := filepath.Join(projDir, "src", "main.fml")
	if err := os.WriteFile(mainPath, []byte("42\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	if err := os.Chdir(projDir); err != nil {
		t.Fatal(err)
	}
	// Resolve real path in case /tmp is symlinked on the host OS.
	realWD, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	wantEntry := filepath.Join(realWD, "src", "main.fml")
	wantOut := filepath.Join(realWD, "bin", "rocket_bin")

	// `fml build --max-steps 100` must NOT treat "100" as a filename and must honor fml.toml OutputPath.
	src, outBin, opts, err := parseBuildArgs([]string{"--max-steps", "100"})
	if err != nil {
		t.Fatalf("parseBuildArgs(--max-steps 100) failed: %v", err)
	}
	if src != wantEntry {
		t.Fatalf("expected src=%q, got %q", wantEntry, src)
	}
	if outBin != wantOut {
		t.Fatalf("expected manifest OutputPath %q, got %q", wantOut, outBin)
	}
	if opts.MaxSteps != 100 {
		t.Fatalf("expected MaxSteps=100, got %d", opts.MaxSteps)
	}

	// `fml build --timeout 5s` must also preserve manifest OutputPath.
	src, outBin, opts, err = parseBuildArgs([]string{"--timeout", "5s"})
	if err != nil {
		t.Fatalf("parseBuildArgs(--timeout 5s) failed: %v", err)
	}
	if src != wantEntry || outBin != wantOut || opts.Timeout != 5*time.Second {
		t.Fatalf("unexpected result for --timeout 5s: src=%q out=%q opts=%+v", src, outBin, opts)
	}

	// Explicit `-o` overrides manifest OutputPath even with flags.
	src, outBin, opts, err = parseBuildArgs([]string{"--max-steps", "250", "-o", "custom/out"})
	if err != nil {
		t.Fatalf("parseBuildArgs with -o failed: %v", err)
	}
	if src != wantEntry || outBin != "custom/out" || opts.MaxSteps != 250 {
		t.Fatalf("unexpected result with -o: src=%q out=%q opts=%+v", src, outBin, opts)
	}

	// Explicit `-o=...` syntax also works.
	src, outBin, opts, err = parseBuildArgs([]string{"-o=custom/eq_out", "--max-steps=75"})
	if err != nil {
		t.Fatalf("parseBuildArgs with -o= failed: %v", err)
	}
	if src != wantEntry || outBin != "custom/eq_out" || opts.MaxSteps != 75 {
		t.Fatalf("unexpected result with -o=: src=%q out=%q opts=%+v", src, outBin, opts)
	}

	// Explicit file after `--max-steps 100` uses file basename, not manifest output.
	src, outBin, opts, err = parseBuildArgs([]string{"--max-steps", "100", "other.fml"})
	if err != nil {
		t.Fatalf("parseBuildArgs with explicit file failed: %v", err)
	}
	if src != "other.fml" || outBin != "other" || opts.MaxSteps != 100 {
		t.Fatalf("unexpected result with explicit file: src=%q out=%q opts=%+v", src, outBin, opts)
	}

	// Unknown flag must fail.
	if _, _, _, err := parseBuildArgs([]string{"--unknown-opt"}); err == nil {
		t.Fatalf("expected parseBuildArgs(--unknown-opt) to fail")
	}
}

func TestST21TestSuiteRunsAllFilesBeforeFailing(t *testing.T) {
	tmpDir := t.TempDir()
	files := map[string]string{
		"a_first_test.fml":  "failwith \"first boom\"\n",
		"b_middle_test.fml": "printfn \"middle_executed\"\n1 + 1\n",
		"c_last_test.fml":   "failwith \"last boom\"\n",
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(tmpDir, name), []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	code, stdout, stderr := runCLIForWP11("", "test", tmpDir)
	if code != 1 {
		t.Fatalf("expected non-zero exit code when tests fail, got %d (stdout=%q stderr=%q)", code, stdout, stderr)
	}
	for _, want := range []string{
		"FAIL\t" + filepath.Join(tmpDir, "a_first_test.fml"),
		"middle_executed",
		"PASS\t" + filepath.Join(tmpDir, "b_middle_test.fml"),
		"FAIL\t" + filepath.Join(tmpDir, "c_last_test.fml"),
	} {
		if !strings.Contains(stdout, want) {
			t.Fatalf("expected stdout to contain %q (all test files must run); got:\n%s", want, stdout)
		}
	}
	if strings.Contains(stdout, "test file(s) passed") {
		t.Fatalf("did not expect passing summary when failures occurred; stdout:\n%s", stdout)
	}
}

func TestST21FmtWriteAtomicAndPreservesMode(t *testing.T) {
	tmpDir := t.TempDir()
	target := filepath.Join(tmpDir, "messy.fml")
	if err := os.WriteFile(target, []byte("let   x  =  1+2\n"), 0o640); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(target, 0o640); err != nil {
		t.Fatal(err)
	}
	beforeInfo, err := os.Stat(target)
	if err != nil {
		t.Fatal(err)
	}
	beforeSys, hasUnixStat := beforeInfo.Sys().(*syscall.Stat_t)

	code, _, stderr := runCLIForWP11("", "fmt", "-w", target)
	if code != 0 || stderr != "" {
		t.Fatalf("fmt -w failed: code=%d stderr=%q", code, stderr)
	}

	afterInfo, err := os.Stat(target)
	if err != nil {
		t.Fatal(err)
	}
	if afterInfo.Mode().Perm() != 0o640 {
		t.Fatalf("expected mode 0640 preserved, got %o", afterInfo.Mode().Perm())
	}
	if hasUnixStat {
		afterSys, ok := afterInfo.Sys().(*syscall.Stat_t)
		if ok && afterSys.Ino == beforeSys.Ino {
			t.Fatalf("expected atomic rename to replace file with a new temp file inode, but inode remained %d", afterSys.Ino)
		}
	}

	data, err := os.ReadFile(target)
	if err != nil {
		t.Fatal(err)
	}
	if string(data) != "let x = 1 + 2\n" {
		t.Fatalf("unexpected formatted content: %q", string(data))
	}

	// Ensure no temporary files were left behind in tmpDir.
	entries, err := os.ReadDir(tmpDir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 1 || entries[0].Name() != "messy.fml" {
		t.Fatalf("unexpected leftover entries in directory after atomic fmt -w: %v", entries)
	}
}

func TestFE19CLISurfacesManifestErrors(t *testing.T) {
	origWD, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(origWD) }()

	projDir := t.TempDir()
	if err := os.MkdirAll(filepath.Join(projDir, "src"), 0o755); err != nil {
		t.Fatal(err)
	}
	// Broken fml.toml with duplicate key.
	if err := os.WriteFile(filepath.Join(projDir, "fml.toml"), []byte("[package]\nname = \"a\"\nname = \"b\"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	mainFile := filepath.Join(projDir, "src", "main.fml")
	if err := os.WriteFile(mainFile, []byte("42\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	if err := os.Chdir(projDir); err != nil {
		t.Fatal(err)
	}

	for _, args := range [][]string{
		{"check"},
		{"run"},
		{"build"},
		{"emit-go"},
		{"run", mainFile},
		{"check", mainFile},
		{"emit-go", mainFile},
		{"build", mainFile, "-o", filepath.Join(projDir, "out_bin")},
	} {
		code, _, stderr := runCLIForWP11("", args...)
		if code != 1 {
			t.Fatalf("args=%v: expected exit 1 on broken fml.toml, got %d (stderr=%q)", args, code, stderr)
		}
		if strings.Contains(stderr, "usage: fml") {
			t.Fatalf("args=%v: manifest parse error was swallowed into usage message: %q", args, stderr)
		}
		if !strings.Contains(stderr, "fml.toml") && !strings.Contains(strings.ToLower(stderr), "duplicate") {
			t.Fatalf("args=%v: expected manifest error details in stderr, got: %q", args, stderr)
		}
	}
}
