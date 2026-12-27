// Package main is the command-line entry point for the FML compiler and runtime.
// It reads source bytes, builds the AST arena, infers types, lowers to 10-opcode
// IR, binds the Go runtime primitives, and runs the program.
package main

import (
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"time"

	"fml"
	"fml/internal/ast"
	"fml/internal/codegen"
	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/project"
	"fml/internal/repl"
	"fml/internal/runtime"
	"fml/internal/stdlib"
	"fml/internal/token"
	"fml/internal/types"
)

// Version is the semantic version reported by `fml --version`.
var Version = "0.1.0"

func init() {
	codegen.SetEmbeddedRuntime(fml.RuntimeFS)
}

// ExecOptions configures optional VM runtime safety limits, program arguments,
// and diagnostic output.
type ExecOptions struct {
	MaxSteps int64
	Timeout  time.Duration
	Args     []string
	Stderr   io.Writer
}

func emitWarnings(w io.Writer, warnings []string) {
	if w == nil {
		return
	}
	for _, msg := range warnings {
		fmt.Fprintln(w, msg)
	}
}

// ExecuteSource compiles, type-checks, lowers, and evaluates an FML source buffer.
func ExecuteSource(src []byte, stdout io.Writer) (runtime.Value, error) {
	return ExecuteSourceWithOptions(src, stdout, ExecOptions{})
}

// ExecuteSourceWithOptions compiles and evaluates an FML source buffer with
// optional step-limit and timeout guards.
func ExecuteSourceWithOptions(src []byte, stdout io.Writer, opts ExecOptions) (runtime.Value, error) {
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		return nil, err
	}
	chk := types.NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	if _, err := chk.Infer(root); err != nil {
		return nil, err
	}
	emitWarnings(opts.Stderr, chk.Warnings)
	prog := ir.Lower(p.Arena, chk.Types, root)
	ir.Optimize(prog)
	vm := runtime.NewVM(prog)
	if stdout != nil {
		vm.Stdout = stdout
	}
	if opts.Args != nil {
		vm.Args = opts.Args
	}
	if opts.MaxSteps > 0 {
		vm.SetStepLimit(opts.MaxSteps)
	}
	if opts.Timeout > 0 {
		cancel := vm.SetTimeout(opts.Timeout)
		defer cancel()
	}
	stdlib.RegisterAll(vm)
	return vm.Run()
}

// ExecuteFile compiles, type-checks (with multi-file open and relative schema resolution),
// lowers, and evaluates a `.fml` file from disk.
func ExecuteFile(path string, stdout io.Writer) (runtime.Value, error) {
	return ExecuteFileWithOptions(path, stdout, ExecOptions{})
}

// ExecuteFileWithOptions compiles and evaluates a `.fml` file with optional
// VM step-limit and timeout guards.
func ExecuteFileWithOptions(path string, stdout io.Writer, opts ExecOptions) (runtime.Value, error) {
	return executeFileWithOptions(path, stdout, opts, false)
}

func executeFileWithOptions(path string, stdout io.Writer, opts ExecOptions, manifestValidated bool) (runtime.Value, error) {
	if !manifestValidated {
		if err := validateProjectManifest(path); err != nil {
			return nil, err
		}
	}
	prog, err := codegen.CompileFile(path)
	if err != nil {
		return nil, err
	}
	emitWarnings(opts.Stderr, prog.Warnings)
	vm := runtime.NewVM(prog)
	if stdout != nil {
		vm.Stdout = stdout
	}
	if opts.Args != nil {
		vm.Args = opts.Args
	}
	if opts.MaxSteps > 0 {
		vm.SetStepLimit(opts.MaxSteps)
	}
	if opts.Timeout > 0 {
		cancel := vm.SetTimeout(opts.Timeout)
		defer cancel()
	}
	stdlib.RegisterAll(vm)
	return vm.Run()
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	if len(args) < 1 {
		fmt.Fprintln(stderr, "usage: fml [init|run|build|emit-go|check|fmt|doc|lsp|test|bench|repl] [file.fml] [-o <binary>]")
		return 1
	}

	switch args[0] {
	case "-h", "--help", "help":
		printHelp(stdout)
		return 0

	case "-v", "--version", "version":
		fmt.Fprintf(stdout, "fml version %s\n", Version)
		return 0

	case "test":
		target := "."
		for _, a := range args[1:] {
			if strings.HasPrefix(a, "-") {
				fmt.Fprintf(stderr, "fml test failed: unknown flag %q\n", a)
				return 1
			}
		}
		if len(args) >= 2 {
			target = args[1]
		}
		if err := runTestSuite(target, stdout); err != nil {
			fmt.Fprintf(stderr, "fml test failed: %v\n", err)
			return 1
		}

	case "bench":
		target := "."
		for _, a := range args[1:] {
			if strings.HasPrefix(a, "-") {
				fmt.Fprintf(stderr, "fml bench failed: unknown flag %q\n", a)
				return 1
			}
		}
		if len(args) >= 2 {
			target = args[1]
		}
		if err := runBenchSuite(target, stdout); err != nil {
			fmt.Fprintf(stderr, "fml bench failed: %v\n", err)
			return 1
		}

	case "lsp":
		if err := repl.RunLSP(stdin, stdout); err != nil {
			fmt.Fprintf(stderr, "fml lsp error: %v\n", err)
			return 1
		}

	case "repl":
		if err := repl.RunInteractive(stdin, stdout); err != nil {
			fmt.Fprintf(stderr, "fml repl error: %v\n", err)
			return 1
		}

	case "fmt":
		if len(args) < 2 {
			fmt.Fprintln(stderr, "usage: fml fmt [-w] [--check] [-l] [--width N] <file_or_dir|->")
			return 1
		}
		if err := runFmtWithStdin(args[1:], stdin, stdout); err != nil {
			fmt.Fprintf(stderr, "fml fmt error: %v\n", err)
			return 1
		}

	case "doc":
		query := ""
		for _, a := range args[1:] {
			if strings.HasPrefix(a, "-") {
				fmt.Fprintf(stderr, "fml doc error: unknown flag %q\n", a)
				return 1
			}
		}
		if len(args) >= 2 {
			query = args[1]
		}
		if err := runDoc(query, stdout); err != nil {
			fmt.Fprintf(stderr, "fml doc error: %v\n", err)
			return 1
		}

	case "init":
		name := ""
		for _, a := range args[1:] {
			if strings.HasPrefix(a, "-") {
				fmt.Fprintf(stderr, "fml init error: unknown flag %q\n", a)
				return 1
			}
		}
		if len(args) >= 2 {
			name = args[1]
		}
		manifestPath, err := project.InitProject(".", name)
		if err != nil {
			fmt.Fprintf(stderr, "fml init error: %v\n", err)
			return 1
		}
		fmt.Fprintf(stdout, "initialized FML project: %s\n", manifestPath)

	case "check":
		targetPath := ""
		var discoveredManifest *project.Manifest
		if len(args) >= 2 {
			for _, a := range args[1:] {
				if strings.HasPrefix(a, "-") {
					fmt.Fprintf(stderr, "fml check error: unknown flag %q\n", a)
					return 1
				}
			}
			if len(args) > 2 {
				fmt.Fprintf(stderr, "fml check error: unexpected extra argument %q\n", args[2])
				return 1
			}
			targetPath = args[1]
		} else {
			m, err := project.Discover(".")
			if err != nil {
				fmt.Fprintf(stderr, "fml check error: %v\n", err)
				return 1
			}
			if m == nil {
				fmt.Fprintln(stderr, "usage: fml check [file.fml]")
				return 1
			}
			p, err := m.EntryPath()
			if err != nil {
				fmt.Fprintf(stderr, "fml check error: %v\n", err)
				return 1
			}
			targetPath = p
			discoveredManifest = m
		}
		if err := validateManifestOrPath(discoveredManifest, targetPath); err != nil {
			fmt.Fprintf(stderr, "fml check error: %v\n", err)
			return 1
		}
		summary, err := repl.CheckFile(targetPath)
		if err != nil {
			fmt.Fprintf(stderr, "fml check error: %v\n", err)
			return 1
		}
		fmt.Fprint(stdout, summary)

	case "build":
		var cwdManifest *project.Manifest
		if len(args) < 2 {
			var mErr error
			cwdManifest, mErr = project.Discover(".")
			if mErr != nil {
				fmt.Fprintf(stderr, "fml build error: %v\n", mErr)
				return 1
			}
			if cwdManifest == nil {
				fmt.Fprintln(stderr, "usage: fml build [--max-steps N] [--timeout 5s] [file.fml] [-o <binary>]")
				return 1
			}
		}
		srcPath, outBin, resolvedManifest, aotOpts, err := parseBuildArgsWithManifest(args[1:], cwdManifest)
		if err != nil {
			fmt.Fprintf(stderr, "fml build error: %v\n", err)
			return 1
		}
		if err := validateManifestOrPath(resolvedManifest, srcPath); err != nil {
			fmt.Fprintf(stderr, "fml build error: %v\n", err)
			return 1
		}
		if outDir := filepath.Dir(outBin); outDir != "" && outDir != "." {
			if mkErr := os.MkdirAll(outDir, 0o755); mkErr != nil {
				fmt.Fprintf(stderr, "fml build error: %v\n", mkErr)
				return 1
			}
		}
		aotOpts.WarningWriter = stderr
		if err := codegen.BuildBinaryWithOptions(srcPath, outBin, aotOpts); err != nil {
			fmt.Fprintf(stderr, "fml build error: %v\n", err)
			return 1
		}

	case "emit-go":
		var cwdManifest *project.Manifest
		if len(args) < 2 {
			var mErr error
			cwdManifest, mErr = project.Discover(".")
			if mErr != nil {
				fmt.Fprintf(stderr, "fml emit-go error: %v\n", mErr)
				return 1
			}
			if cwdManifest == nil {
				fmt.Fprintln(stderr, "usage: fml emit-go [--max-steps N] [--timeout 5s] [file.fml]")
				return 1
			}
		}
		srcPath, _, resolvedManifest, opts, err := parseRunArgsInternal(args[1:], cwdManifest)
		if err != nil {
			fmt.Fprintf(stderr, "fml emit-go error: %v\n", err)
			return 1
		}
		if err := validateManifestOrPath(resolvedManifest, srcPath); err != nil {
			fmt.Fprintf(stderr, "fml emit-go error: %v\n", err)
			return 1
		}
		prog, err := codegen.CompileFile(srcPath)
		if err != nil {
			fmt.Fprintf(stderr, "fml error: %v\n", err)
			return 1
		}
		emitWarnings(stderr, prog.Warnings)
		goSrc, err := codegen.EmitGoSourceWithOptions(prog, codegen.AOTOptions{
			MaxSteps: opts.MaxSteps,
			Timeout:  opts.Timeout,
		})
		if err != nil {
			fmt.Fprintf(stderr, "fml emit-go error: %v\n", err)
			return 1
		}
		_, _ = stdout.Write(goSrc)

	case "run":
		var cwdManifest *project.Manifest
		if len(args) < 2 {
			var mErr error
			cwdManifest, mErr = project.Discover(".")
			if mErr != nil {
				fmt.Fprintf(stderr, "fml run error: %v\n", mErr)
				return 1
			}
			if cwdManifest == nil {
				fmt.Fprintln(stderr, "usage: fml run [--max-steps N] [--timeout 5s] [file.fml] [-- args...]")
				return 1
			}
		}
		path, _, resolvedManifest, opts, err := parseRunArgsInternal(args[1:], cwdManifest)
		if err != nil {
			fmt.Fprintf(stderr, "fml run error: %v\n", err)
			return 1
		}
		return runCLIFileWithManifest(path, resolvedManifest, stdout, stderr, opts)

	default:
		path, _, resolvedManifest, opts, err := parseRunArgsInternal(args, nil)
		if err != nil {
			fmt.Fprintf(stderr, "fml error: %v\n", err)
			return 1
		}
		return runCLIFileWithManifest(path, resolvedManifest, stdout, stderr, opts)
	}
	return 0
}

func printHelp(out io.Writer) {
	fmt.Fprint(out, `fml - Functional ML compiler, VM, and AOT toolchain

Usage:
  fml <file.fml> [-- args...]
  fml <command> [flags] [args]

Commands:
  init     Scaffold a new FML project with fml.toml and src/main.fml
  run      Type-check and execute an FML file (or fml.toml entry) on the VM
  build    Compile an FML file (or fml.toml entry) to a native binary (-o <binary>)
  emit-go  Emit generated AOT Go source for an FML file (or fml.toml entry)
  check    Type-check an FML file (or fml.toml entry) without executing it
  fmt      Format FML source files (-w, --check, -l, --width N, or '-' for stdin)
  doc      Show stdlib or file type signatures
  test     Run *_test.fml test suites
  bench    Run FML benchmark suites
  repl     Start the interactive multiline REPL
  lsp      Start the JSON-RPC 2.0 Language Server

Flags:
  -h, --help      Show this help message
  -v, --version   Show fml version
  --max-steps N   Abort execution after N VM/AOT steps
  --timeout DUR   Abort execution after duration (e.g. 5s)
  --              Pass remaining arguments to Sys.args ()
`)
}

func validateProjectManifest(startPath string) error {
	m, err := project.Discover(startPath)
	if err != nil {
		return err
	}
	if m != nil {
		if _, err := m.ResolvePaths(); err != nil {
			return err
		}
	}
	return nil
}

func validateManifestOrPath(m *project.Manifest, startPath string) error {
	if m != nil {
		_, err := m.ResolvePaths()
		return err
	}
	return validateProjectManifest(startPath)
}

func resolveManifestEntry(cached *project.Manifest) (string, *project.Manifest, error) {
	m := cached
	if m == nil {
		var err error
		m, err = project.Discover(".")
		if err != nil {
			return "", nil, err
		}
	}
	if m == nil {
		return "", nil, fmt.Errorf("missing source file path (and no %s found)", project.ManifestFilename)
	}
	entry, err := m.EntryPath()
	return entry, m, err
}

func parseRunArgs(args []string) (string, ExecOptions, error) {
	path, _, _, opts, err := parseRunArgsInternal(args, nil)
	return path, opts, err
}

func parseRunArgsInternal(args []string, cachedManifest *project.Manifest) (string, bool, *project.Manifest, ExecOptions, error) {
	var opts ExecOptions
	var filePath string
	for i := 0; i < len(args); i++ {
		arg := args[i]
		if arg == "--" {
			opts.Args = append([]string{}, args[i+1:]...)
			break
		}
		switch {
		case arg == "--max-steps":
			if i+1 >= len(args) {
				return "", false, nil, opts, fmt.Errorf("missing value for --max-steps")
			}
			n, err := strconv.ParseInt(args[i+1], 10, 64)
			if err != nil || n < 0 {
				return "", false, nil, opts, fmt.Errorf("invalid --max-steps value %q", args[i+1])
			}
			opts.MaxSteps = n
			i++
		case strings.HasPrefix(arg, "--max-steps="):
			raw := strings.TrimPrefix(arg, "--max-steps=")
			n, err := strconv.ParseInt(raw, 10, 64)
			if err != nil || n < 0 {
				return "", false, nil, opts, fmt.Errorf("invalid --max-steps value %q", raw)
			}
			opts.MaxSteps = n
		case arg == "--timeout":
			if i+1 >= len(args) {
				return "", false, nil, opts, fmt.Errorf("missing value for --timeout")
			}
			d, err := time.ParseDuration(args[i+1])
			if err != nil || d < 0 {
				return "", false, nil, opts, fmt.Errorf("invalid --timeout value %q", args[i+1])
			}
			opts.Timeout = d
			i++
		case strings.HasPrefix(arg, "--timeout="):
			raw := strings.TrimPrefix(arg, "--timeout=")
			d, err := time.ParseDuration(raw)
			if err != nil || d < 0 {
				return "", false, nil, opts, fmt.Errorf("invalid --timeout value %q", raw)
			}
			opts.Timeout = d
		case strings.HasPrefix(arg, "-"):
			return "", false, nil, opts, fmt.Errorf("unknown flag %q", arg)
		default:
			if filePath != "" {
				return "", false, nil, opts, fmt.Errorf("unexpected extra argument %q (use '--' to pass program arguments)", arg)
			}
			filePath = arg
		}
	}
	if filePath == "" {
		entry, m, err := resolveManifestEntry(cachedManifest)
		if err != nil {
			return "", false, nil, opts, err
		}
		return entry, false, m, opts, nil
	}
	return filePath, true, nil, opts, nil
}

func parseBuildArgs(args []string) (string, string, codegen.AOTOptions, error) {
	srcPath, outBin, _, aotOpts, err := parseBuildArgsWithManifest(args, nil)
	return srcPath, outBin, aotOpts, err
}

func parseBuildArgsWithManifest(args []string, cachedManifest *project.Manifest) (string, string, *project.Manifest, codegen.AOTOptions, error) {
	var outBin string
	filtered := make([]string, 0, len(args))
	for i := 0; i < len(args); i++ {
		arg := args[i]
		if arg == "--" {
			filtered = append(filtered, args[i:]...)
			break
		}
		if arg == "-o" {
			if i+1 >= len(args) {
				return "", "", nil, codegen.AOTOptions{}, fmt.Errorf("missing value for -o")
			}
			outBin = args[i+1]
			i++
			continue
		}
		if strings.HasPrefix(arg, "-o=") {
			outBin = strings.TrimPrefix(arg, "-o=")
			if outBin == "" {
				return "", "", nil, codegen.AOTOptions{}, fmt.Errorf("missing value for -o")
			}
			continue
		}
		if arg == "--max-steps" || arg == "--timeout" {
			filtered = append(filtered, arg)
			if i+1 < len(args) {
				i++
				filtered = append(filtered, args[i])
			}
			continue
		}
		filtered = append(filtered, arg)
	}
	srcPath, explicitFile, resolvedManifest, execOpts, err := parseRunArgsInternal(filtered, cachedManifest)
	if err != nil {
		return "", "", nil, codegen.AOTOptions{}, err
	}
	if outBin == "" {
		if !explicitFile && resolvedManifest != nil {
			outBin = resolvedManifest.OutputPath()
		}
		if outBin == "" {
			outBin = strings.TrimSuffix(filepath.Base(srcPath), filepath.Ext(srcPath))
		}
	}
	return srcPath, outBin, resolvedManifest, codegen.AOTOptions{
		MaxSteps: execOpts.MaxSteps,
		Timeout:  execOpts.Timeout,
	}, nil
}

func runCLIFile(path string, stdout, stderr io.Writer, opts ExecOptions) int {
	return runCLIFileWithManifest(path, nil, stdout, stderr, opts)
}

func runCLIFileWithManifest(path string, m *project.Manifest, stdout, stderr io.Writer, opts ExecOptions) int {
	if opts.Stderr == nil {
		opts.Stderr = stderr
	}
	if m != nil {
		if _, err := m.ResolvePaths(); err != nil {
			fmt.Fprintf(stderr, "fml error: %v\n", err)
			return 1
		}
	}
	val, err := executeFileWithOptions(path, stdout, opts, m != nil)
	if err != nil {
		fmt.Fprintf(stderr, "fml error: %v\n", err)
		return 1
	}
	if val != nil && val != runtime.Unit {
		fmt.Fprintln(stdout, val.String())
	}
	return 0
}

func runTestSuite(target string, out io.Writer) error {
	recursive := false
	cleanTarget := target
	if cleanTarget == "./..." || cleanTarget == "..." {
		recursive = true
		cleanTarget = "."
	} else if strings.HasSuffix(cleanTarget, "/...") {
		recursive = true
		cleanTarget = strings.TrimSuffix(cleanTarget, "/...")
		if cleanTarget == "" {
			cleanTarget = "."
		}
	}

	info, err := os.Stat(cleanTarget)
	if err != nil {
		return err
	}
	var files []string
	if !info.IsDir() {
		files = append(files, cleanTarget)
	} else if recursive {
		err = filepath.WalkDir(cleanTarget, func(path string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if d.IsDir() {
				if d.Name() != "." && strings.HasPrefix(d.Name(), ".") {
					return filepath.SkipDir
				}
				return nil
			}
			if strings.HasSuffix(d.Name(), "_test.fml") {
				files = append(files, path)
			}
			return nil
		})
		if err != nil {
			return err
		}
	} else {
		entries, err := os.ReadDir(cleanTarget)
		if err != nil {
			return err
		}
		for _, e := range entries {
			if !e.IsDir() && strings.HasSuffix(e.Name(), "_test.fml") {
				files = append(files, filepath.Join(cleanTarget, e.Name()))
			}
		}
	}
	sort.Strings(files)
	passed := 0
	failed := 0
	var firstErr error
	dirManifestErr := make(map[string]error)
	for _, f := range files {
		start := time.Now()
		dir := filepath.Dir(f)
		mErr, checked := dirManifestErr[dir]
		if !checked {
			mErr = validateProjectManifest(f)
			dirManifestErr[dir] = mErr
		}
		var err error
		if mErr != nil {
			err = mErr
		} else {
			_, err = executeFileWithOptions(f, out, ExecOptions{}, true)
		}
		if err != nil {
			fmt.Fprintf(out, "FAIL\t%s: %v\n", f, err)
			failed++
			if firstErr == nil {
				firstErr = err
			}
			continue
		}
		passed++
		fmt.Fprintf(out, "PASS\t%s\t(%dms)\n", f, time.Since(start).Milliseconds())
	}
	if failed > 0 {
		fmt.Fprintf(out, "FAIL\t%d of %d test file(s) failed\n", failed, len(files))
		return fmt.Errorf("%d of %d test file(s) failed (first: %w)", failed, len(files), firstErr)
	}
	if len(files) > 0 {
		fmt.Fprintf(out, "ok\t%d test file(s) passed\n", passed)
	}
	return nil
}

func runBenchSuite(target string, out io.Writer) error {
	recursive := false
	cleanTarget := target
	if cleanTarget == "./..." || cleanTarget == "..." {
		recursive = true
		cleanTarget = "."
	} else if strings.HasSuffix(cleanTarget, "/...") {
		recursive = true
		cleanTarget = strings.TrimSuffix(cleanTarget, "/...")
		if cleanTarget == "" {
			cleanTarget = "."
		}
	}

	info, err := os.Stat(cleanTarget)
	if err != nil {
		return err
	}
	var files []string
	if !info.IsDir() {
		files = append(files, cleanTarget)
	} else if recursive {
		err = filepath.WalkDir(cleanTarget, func(path string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if d.IsDir() {
				if d.Name() != "." && strings.HasPrefix(d.Name(), ".") {
					return filepath.SkipDir
				}
				return nil
			}
			if strings.HasSuffix(d.Name(), ".fml") {
				files = append(files, path)
			}
			return nil
		})
		if err != nil {
			return err
		}
	} else {
		entries, err := os.ReadDir(cleanTarget)
		if err != nil {
			return err
		}
		for _, e := range entries {
			if !e.IsDir() && strings.HasSuffix(e.Name(), ".fml") {
				files = append(files, filepath.Join(cleanTarget, e.Name()))
			}
		}
	}
	sort.Strings(files)
	totalRan := 0
	for _, f := range files {
		ran, err := repl.BenchFile(f, out)
		if err != nil {
			return err
		}
		totalRan += ran
	}
	fmt.Fprintf(out, "ok\t%d benchmark(s) completed\n", totalRan)
	return nil
}

func runFmt(args []string, out io.Writer) error {
	return runFmtWithStdin(args, os.Stdin, out)
}

func runFmtWithStdin(args []string, in io.Reader, out io.Writer) error {
	writeInPlace := false
	checkOnly := false
	listDiff := false
	width := 80
	var targets []string

	for i := 0; i < len(args); i++ {
		a := args[i]
		if a == "--" {
			targets = append(targets, args[i+1:]...)
			break
		}
		switch {
		case a == "-w":
			writeInPlace = true
		case a == "--check":
			checkOnly = true
		case a == "-l" || a == "--list":
			listDiff = true
		case a == "--width":
			if i+1 >= len(args) {
				return fmt.Errorf("--width requires a positive integer argument")
			}
			i++
			n, err := strconv.Atoi(args[i])
			if err != nil || n <= 0 {
				return fmt.Errorf("invalid --width %q: must be a positive integer", args[i])
			}
			width = n
		case strings.HasPrefix(a, "--width="):
			val := strings.TrimPrefix(a, "--width=")
			n, err := strconv.Atoi(val)
			if err != nil || n <= 0 {
				return fmt.Errorf("invalid --width %q: must be a positive integer", val)
			}
			width = n
		case strings.HasPrefix(a, "-") && a != "-":
			return fmt.Errorf("unknown flag %q", a)
		default:
			targets = append(targets, a)
		}
	}
	if len(targets) == 0 {
		return fmt.Errorf("missing file or directory path")
	}

	var files []string
	for _, t := range targets {
		if t == "-" {
			files = append(files, "-")
			continue
		}
		clean := strings.TrimSuffix(t, "/...")
		if clean == "" || clean == "." && strings.HasSuffix(t, "...") {
			clean = "."
		}
		info, err := os.Stat(clean)
		if err != nil {
			return err
		}
		if !info.IsDir() {
			files = append(files, clean)
			continue
		}
		err = filepath.WalkDir(clean, func(path string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if d.IsDir() {
				if d.Name() != "." && strings.HasPrefix(d.Name(), ".") {
					return filepath.SkipDir
				}
				return nil
			}
			if strings.HasSuffix(d.Name(), ".fml") {
				files = append(files, path)
			}
			return nil
		})
		if err != nil {
			return err
		}
	}

	var unformatted []string
	for _, f := range files {
		if f == "-" {
			if writeInPlace {
				return fmt.Errorf("cannot use -w with stdin '-'")
			}
			src, err := io.ReadAll(in)
			if err != nil {
				return err
			}
			formatted, err := repl.FormatSource(src, width)
			if err != nil {
				return err
			}
			if string(src) != formatted {
				unformatted = append(unformatted, "<stdin>")
				if listDiff {
					fmt.Fprintln(out, "<stdin>")
				}
			}
			if !checkOnly && !listDiff {
				fmt.Fprint(out, formatted)
			}
			continue
		}

		info, err := os.Stat(f)
		if err != nil {
			return err
		}
		origBytes, err := os.ReadFile(f)
		if err != nil {
			return err
		}
		formatted, err := repl.FormatSource(origBytes, width)
		if err != nil {
			return err
		}
		changed := string(origBytes) != formatted
		if changed {
			unformatted = append(unformatted, f)
			if listDiff {
				fmt.Fprintln(out, f)
			}
		}
		if writeInPlace {
			if changed {
				perm := info.Mode().Perm()
				if perm == 0 {
					perm = 0o644
				}
				if err := writeFileAtomic(f, []byte(formatted), perm); err != nil {
					return err
				}
			}
		} else if !checkOnly && !listDiff {
			fmt.Fprint(out, formatted)
		}
	}
	if checkOnly && len(unformatted) > 0 {
		return fmt.Errorf("%d file(s) need formatting: %s", len(unformatted), strings.Join(unformatted, ", "))
	}
	return nil
}

func writeFileAtomic(path string, data []byte, perm fs.FileMode) error {
	dir := filepath.Dir(path)
	base := filepath.Base(path)
	tmp, err := os.CreateTemp(dir, "."+base+".fmlfmt-*.tmp")
	if err != nil {
		return err
	}
	tmpPath := tmp.Name()
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.Remove(tmpPath)
		}
	}()
	if err := tmp.Chmod(perm); err != nil {
		_ = tmp.Close()
		return err
	}
	if _, err := tmp.Write(data); err != nil {
		_ = tmp.Close()
		return err
	}
	if err := tmp.Sync(); err != nil {
		_ = tmp.Close()
		return err
	}
	if err := tmp.Close(); err != nil {
		return err
	}
	if err := os.Rename(tmpPath, path); err != nil {
		return err
	}
	cleanup = false
	return nil
}

func runDoc(query string, out io.Writer) error {
	if strings.HasSuffix(query, ".fml") {
		if _, err := os.Stat(query); err == nil {
			summary, err := repl.CheckFile(query)
			if err != nil {
				return err
			}
			fmt.Fprint(out, summary)
			return nil
		}
	}

	arena := ast.NewArena(32, 32, nil)
	chk := types.NewChecker(arena, nil)
	scope := chk.Scopes[0]

	type docEntry struct {
		name string
		sig  string
	}
	var matches []docEntry
	prefix := query + "."

	for symID, b := range scope {
		name := arena.Strings.String(symID)
		if name == "" {
			continue
		}
		if query == "" {
			matches = append(matches, docEntry{name: name, sig: chk.Types.Format(b.Scheme.Body)})
		} else if name == query || strings.HasPrefix(name, prefix) {
			sig := chk.Types.Format(b.Scheme.Body)
			if name == query && strings.Contains(sig, "{ ") && !strings.Contains(query, ".") {
				// Skip module record entries because individual "Module.fn" entries are clearer.
				continue
			}
			matches = append(matches, docEntry{name: name, sig: sig})
		}
	}

	if len(matches) == 0 && query != "" {
		symID := token.StringID(arena.Strings.InternString(query))
		if b, ok := scope[symID]; ok {
			matches = append(matches, docEntry{name: query, sig: chk.Types.Format(b.Scheme.Body)})
		}
	}

	if len(matches) == 0 {
		return fmt.Errorf("no documentation found for %q", query)
	}

	sort.Slice(matches, func(i, j int) bool {
		return matches[i].name < matches[j].name
	})
	for _, m := range matches {
		fmt.Fprintf(out, "val %s : %s\n", m.name, m.sig)
	}
	return nil
}
