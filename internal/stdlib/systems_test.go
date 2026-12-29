package stdlib

import (
	"strings"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/types"
)

func evalStdlibProgram(t *testing.T, src string) (runtime.Value, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, types.NewTypeArena(64, p.Arena.Strings))
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("typecheck failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	ir.Optimize(prog)
	ir.ConvertClosures(prog)
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	return vm.Run()
}

func TestSystemsStdlibEdgeCases(t *testing.T) {
	// Process timeout + cwd
	tmp := t.TempDir()
	res, err := evalStdlibProgram(t, `
let cwdRes = match Process.runWithCwd "`+tmp+`" "pwd" [] with
    | Ok r -> String.trim r.stdout
    | Error e -> "ERR:" + e
let timeoutRes = match Process.runWithTimeout 40 "sleep" ["2"] with
    | Ok _ -> "unexpected-ok"
    | Error e -> if String.contains "deadline" e then "timed-out" else e
let badTimeout = match Process.runWithTimeout 0 "sh" ["-c"; "true"] with
    | Ok _ -> "unexpected-ok"
    | Error _ -> "bad-timeout"
cwdRes + "|" + timeoutRes + "|" + badTimeout
`)
	if err != nil {
		t.Fatalf("eval failed: %v", err)
	}
	got := res.String()
	if !strings.HasSuffix(got, "|timed-out|bad-timeout") || !strings.Contains(got, tmp) {
		t.Fatalf("unexpected process result: %q", got)
	}

	// Path.abs, Path.isAbs, Path.clean, Url.pathEscape/Unescape, Url.decode error
	res2, err := evalStdlibProgram(t, `
let absOk = match Path.abs "." with | Ok p -> Path.isAbs p | Error _ -> false
let cl = Path.clean "a/./b/../c"
let pe = Url.pathEscape "a b/c"
let pu = match Url.pathUnescape pe with | Ok s -> s | Error _ -> ""
let badDec = match Url.decode "%ZZ" with | Ok _ -> "ok" | Error _ -> "err"
$"{absOk}|{cl}|{pe}|{pu}|{badDec}"
`)
	if err != nil {
		t.Fatalf("eval failed: %v", err)
	}
	if res2.String() != "true|a/c|a%20b%2Fc|a b/c|err" {
		t.Fatalf("unexpected path/url result: %q", res2.String())
	}

	// Rand bounds errors
	if _, err := evalStdlibProgram(t, `Rand.int 0`); err == nil || !strings.Contains(err.Error(), "> 0") {
		t.Fatalf("expected Rand.int 0 error, got: %v", err)
	}
	if _, err := evalStdlibProgram(t, `Rand.intRange 5 5`); err == nil || !strings.Contains(err.Error(), "< upper bound") {
		t.Fatalf("expected Rand.intRange 5 5 error, got: %v", err)
	}

	// Concurrent Rand safety under -race
	res3, err := evalStdlibProgram(t, `
let workers = [
    async { return Rand.int 1000 + Rand.intRange 1 10 };
    async { return Rand.int 1000 + Rand.intRange 1 10 };
    async { return Rand.int 1000 + Rand.intRange 1 10 };
    async { return Rand.int 1000 + Rand.intRange 1 10 }
]
let out = Async.RunSynchronously (Async.Parallel workers)
List.length out
`)
	if err != nil {
		t.Fatalf("concurrent Rand failed: %v", err)
	}
	if res3.String() != "4" {
		t.Fatalf("expected 4 results, got %q", res3.String())
	}
}
