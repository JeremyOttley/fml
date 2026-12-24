package repl

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"fml/internal/token"
)

func wp14MarshalRPC(t *testing.T, id any, method string, params any) []byte {
	t.Helper()
	msg := map[string]any{
		"jsonrpc": "2.0",
		"method":  method,
	}
	if id != nil {
		msg["id"] = id
	}
	if params != nil {
		msg["params"] = params
	}
	b, err := json.Marshal(msg)
	if err != nil {
		t.Fatalf("marshal RPC %s: %v", method, err)
	}
	return b
}

func wp14ParseFrames(raw []byte) []rpcMessage {
	var out []rpcMessage
	rest := raw
	for len(rest) > 0 {
		idx := bytes.Index(rest, []byte("\r\n\r\n"))
		if idx < 0 {
			break
		}
		header := string(rest[:idx])
		var length int
		for _, line := range strings.Split(header, "\r\n") {
			if strings.HasPrefix(strings.ToLower(line), "content-length:") {
				fmt.Sscanf(strings.TrimSpace(line[len("content-length:"):]), "%d", &length)
			}
		}
		bodyStart := idx + 4
		if length <= 0 || bodyStart+length > len(rest) {
			break
		}
		var m rpcMessage
		if json.Unmarshal(rest[bodyStart:bodyStart+length], &m) == nil {
			out = append(out, m)
		}
		rest = rest[bodyStart+length:]
	}
	return out
}

// TestWP14_LSPConcurrentRace exercises parallel HandleJSONRPC calls (didChange,
// hover, completion, definition, semanticTokens, references, documentSymbol,
// documentHighlight, inlayHint, codeLens, foldingRange) under -race.
func TestWP14_LSPConcurrentRace(t *testing.T) {
	t.Parallel()

	srv := NewLSPServer(io.Discard)
	dir := t.TempDir()
	helperURI := localPathToURI(filepath.Join(dir, "math_helpers.fml"))
	mainURI := localPathToURI(filepath.Join(dir, "main.fml"))

	srv.HandleJSONRPC(wp14MarshalRPC(t, 1, "initialize", map[string]any{
		"rootUri": localPathToURI(dir),
	}))
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{
			"uri":     helperURI,
			"version": 1,
			"text":    "let double x = x + x\nlet triple x = x + x + x\n",
		},
	}))
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{
			"uri":     mainURI,
			"version": 1,
			"text":    "open MathHelpers\nlet res = MathHelpers.double 21\nlet out = triple res\n",
		},
	}))

	const workers = 6
	const iters = 25
	var wg sync.WaitGroup

	// Writer goroutines sending concurrent didChange updates
	for w := 0; w < 2; w++ {
		w := w
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				text := fmt.Sprintf("open MathHelpers\nlet res = MathHelpers.double %d\nlet out = triple res\n", w*100+i)
				payload := wp14MarshalRPC(t, nil, "textDocument/didChange", map[string]any{
					"textDocument": map[string]any{
						"uri":     mainURI,
						"version": i + 2,
					},
					"contentChanges": []map[string]any{
						{"text": text},
					},
				})
				srv.HandleJSONRPC(payload)
			}
		}()
	}

	// Reader goroutines sending parallel LSP queries
	queries := []func(id int) []byte{
		func(id int) []byte {
			return wp14MarshalRPC(t, id, "textDocument/hover", map[string]any{
				"textDocument": map[string]any{"uri": mainURI},
				"position":     map[string]any{"line": 1, "character": 4},
			})
		},
		func(id int) []byte {
			return wp14MarshalRPC(t, id, "textDocument/completion", map[string]any{
				"textDocument": map[string]any{"uri": mainURI},
				"position":     map[string]any{"line": 1, "character": 24},
			})
		},
		func(id int) []byte {
			return wp14MarshalRPC(t, id, "textDocument/definition", map[string]any{
				"textDocument": map[string]any{"uri": mainURI},
				"position":     map[string]any{"line": 1, "character": 24},
			})
		},
		func(id int) []byte {
			return wp14MarshalRPC(t, id, "textDocument/semanticTokens/full", map[string]any{
				"textDocument": map[string]any{"uri": mainURI},
			})
		},
	}

	for qIdx, makeReq := range queries {
		qIdx, makeReq := qIdx, makeReq
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				srv.HandleJSONRPC(makeReq(1000 + qIdx*iters + i))
			}
		}()
	}

	// Extra workers hitting references/symbols/highlights/inlayHints
	for extra := 0; extra < workers-4; extra++ {
		extra := extra
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				id := 5000 + extra*iters + i
				srv.HandleJSONRPC(wp14MarshalRPC(t, id, "textDocument/references", map[string]any{
					"textDocument": map[string]any{"uri": mainURI},
					"position":     map[string]any{"line": 1, "character": 4},
					"context":      map[string]any{"includeDeclaration": true},
				}))
				srv.HandleJSONRPC(wp14MarshalRPC(t, id+1, "textDocument/documentSymbol", map[string]any{
					"textDocument": map[string]any{"uri": mainURI},
				}))
				srv.HandleJSONRPC(wp14MarshalRPC(t, id+2, "textDocument/documentHighlight", map[string]any{
					"textDocument": map[string]any{"uri": mainURI},
					"position":     map[string]any{"line": 1, "character": 4},
				}))
			}
		}()
	}

	wg.Wait()
}

// TestWP14_LSPToSnakeCaseAndCrossFileLookup covers lspToSnakeCase, CamelCase->snake_case
// cross-file resolution (open docs and disk-backed), resolveCrossFileDecl, and cache invalidation.
func TestWP14_LSPToSnakeCaseAndCrossFileLookup(t *testing.T) {
	t.Parallel()

	cases := []struct {
		in   string
		want string
	}{
		{"", ""},
		{"Math", "math"},
		{"MathHelpers", "math_helpers"},
		{"StringUtilsV2", "string_utils_v2"},
		{"already_snake", "already_snake"},
		{"Foo.BarBaz", "foo.bar_baz"},
		{"My_MixedCase", "my_mixed_case"},
	}
	for _, tc := range cases {
		if got := lspToSnakeCase(tc.in); got != tc.want {
			t.Errorf("lspToSnakeCase(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}

	// Open-doc CamelCase -> snake_case cross-file resolution & cache invalidation
	dir := t.TempDir()
	helperPath := filepath.Join(dir, "math_helpers.fml")
	mainPath := filepath.Join(dir, "main.fml")
	helperURI := localPathToURI(helperPath)
	mainURI := localPathToURI(mainPath)

	var out bytes.Buffer
	srv := NewLSPServer(&out)
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{
			"uri":     helperURI,
			"version": 1,
			"text":    "let double x = x + x\nlet helper_only y = y * 3\n",
		},
	}))
	mainSrc := "open MathHelpers\nlet a = MathHelpers.double 10\nlet b = helper_only a\n"
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{
			"uri":     mainURI,
			"version": 1,
			"text":    mainSrc,
		},
	}))

	// Go to definition on qualified MathHelpers.double (line 1, col 22)
	loc := srv.computeDefinition(mainURI, lspPosition{Line: 1, Character: 22})
	if loc == nil || loc.URI != helperURI {
		t.Fatalf("expected definition in %s for MathHelpers.double, got %+v", helperURI, loc)
	}

	// Go to definition on opened helper_only (line 2, col 10)
	loc2 := srv.computeDefinition(mainURI, lspPosition{Line: 2, Character: 10})
	if loc2 == nil || loc2.URI != helperURI {
		t.Fatalf("expected definition in %s for opened helper_only, got %+v", helperURI, loc2)
	}

	// Go to definition on `open MathHelpers` (line 0, col 7)
	locOpen := srv.computeDefinition(mainURI, lspPosition{Line: 0, Character: 7})
	if locOpen == nil || locOpen.URI != helperURI {
		t.Fatalf("expected definition in %s for open MathHelpers, got %+v", helperURI, locOpen)
	}

	// Editing math_helpers.fml must invalidate main.fml's cache via moduleMatchesStemOrDecls -> lspToSnakeCase
	if srv.cache[mainURI] == nil {
		t.Fatalf("expected mainURI to be cached before didChange")
	}
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didChange", map[string]any{
		"textDocument": map[string]any{"uri": helperURI, "version": 2},
		"contentChanges": []map[string]any{
			{"text": "let double x = x * 2\nlet helper_only y = y * 4\n"},
		},
	}))
	if _, stillCached := srv.cache[mainURI]; stillCached {
		t.Fatalf("expected mainURI cache entry to be invalidated when math_helpers.fml changed")
	}

	// Also verify qualified-only cache invalidation path (without `open`)
	qualOnlyURI := localPathToURI(filepath.Join(dir, "qual_only.fml"))
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{
			"uri":     qualOnlyURI,
			"version": 1,
			"text":    "let q = MathHelpers.double 5\n",
		},
	}))
	_ = srv.getDocAnalysis(qualOnlyURI)
	srv.invalidateCache(helperURI)
	if _, stillCached := srv.cache[qualOnlyURI]; stillCached {
		t.Fatalf("expected qualOnlyURI cache entry to be invalidated via qualRefs")
	}

	// Disk-backed cross-file lookup with explicit module decl and top-level decl
	diskDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(diskDir, "fml.toml"), []byte("[package]\nname = \"demo\"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	modFile := filepath.Join(diskDir, "string_utils.fml")
	if err := os.WriteFile(modFile, []byte("module StringUtils = struct\n  let shout s = s\nend\nlet plain x = x\n"), 0644); err != nil {
		t.Fatal(err)
	}
	appFile := filepath.Join(diskDir, "app.fml")
	appSrc := "module LocalMod = struct\n  let inner v = v\nend\nopen LocalMod\nopen StringUtils\nlet x = LocalMod.inner 1\nlet y = inner 2\nlet z = StringUtils.shout \"hi\"\nlet w = shout \"yo\"\nlet p = plain 3\n"
	if err := os.WriteFile(appFile, []byte(appSrc), 0644); err != nil {
		t.Fatal(err)
	}
	appURI := localPathToURI(appFile)
	modURI := localPathToURI(modFile)

	srv2 := NewLSPServer(io.Discard)
	srv2.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": appURI, "version": 1, "text": appSrc},
	}))

	// Local qualified LocalMod.inner (line 5, col 18)
	if l := srv2.computeDefinition(appURI, lspPosition{Line: 5, Character: 18}); l == nil || l.URI != appURI {
		t.Errorf("expected local mod def for LocalMod.inner, got %+v", l)
	}
	// Local opened inner (line 6, col 9)
	if l := srv2.computeDefinition(appURI, lspPosition{Line: 6, Character: 9}); l == nil || l.URI != appURI {
		t.Errorf("expected local opened def for inner, got %+v", l)
	}
	// Disk qualified StringUtils.shout (line 7, col 21) -> cache miss then hit
	if l := srv2.computeDefinition(appURI, lspPosition{Line: 7, Character: 21}); l == nil || l.URI != modURI {
		t.Errorf("expected disk mod def for StringUtils.shout, got %+v", l)
	}
	// Disk opened shout (line 8, col 9) -> hits diskDocCache
	if l := srv2.computeDefinition(appURI, lspPosition{Line: 8, Character: 9}); l == nil || l.URI != modURI {
		t.Errorf("expected disk opened mod def for shout, got %+v", l)
	}
	// Disk opened top-level plain (line 9, col 9)
	if l := srv2.computeDefinition(appURI, lspPosition{Line: 9, Character: 9}); l == nil || l.URI != modURI {
		t.Errorf("expected disk top-level def for plain, got %+v", l)
	}
	// Nil entry guard on resolveCrossFileDecl & moduleMatchesStemOrDecls empty name
	if u, d, e := srv2.resolveCrossFileDecl(appURI, nil, 0, "x"); u != "" || d != nil || e != nil {
		t.Errorf("expected empty result for nil entry")
	}
	if moduleMatchesStemOrDecls("", "foo", nil) {
		t.Errorf("expected false for empty modName")
	}
	if !moduleMatchesStemOrDecls("Other", "stem", map[string]bool{"other": true}) {
		t.Errorf("expected true when modDecls contains lower(modName)")
	}
	if uriToLocalPath("untitled:1") != "" {
		t.Errorf("expected empty path for non-file URI")
	}
}

// TestWP14_FormatFileAndFormatterBranches tests FormatFile directly and exercises
// formatter branches for commented tuples/arrays, string/interp escapes, and char literals.
func TestWP14_FormatFileAndFormatterBranches(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	srcPath := filepath.Join(dir, "sample.fml")
	src := strings.Join([]string{
		"let tup = (",
		"  // first elem",
		"  1, // trailing one",
		"  (* block before closing *)",
		"  2",
		"  (* end tuple *)",
		")",
		"let arr = [|",
		"  // arr elem",
		"  10; // trailing ten",
		"  20",
		"  (* end arr *)",
		"|]",
		"let lst = [",
		"  // list elem",
		"  1; // trail",
		"  2",
		"  (* end list *)",
		"]",
		"let esc = \"a\\nb\\tc\\r\\\"\\\\\"",
		"let name = \"world\"",
		"let interp = $\"hi\\n\\t\\r\\\"\\\\{{}}{name}\"",
		"let ch1 = 'a'",
		"let ch2 = '\\n'",
		"let empty_arr = [||]",
		"let single_tup = (42,)",
		"let f x = (x + 1) * (x - 2)",
		"",
	}, "\n")
	if err := os.WriteFile(srcPath, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}

	formatted, err := FormatFile(srcPath, 80)
	if err != nil {
		t.Fatalf("FormatFile valid failed: %v", err)
	}
	if !strings.Contains(formatted, "let tup =") || !strings.Contains(formatted, "let arr =") {
		t.Fatalf("unexpected formatted output:\n%s", formatted)
	}
	// Idempotency check
	formatted2, err := FormatSource([]byte(formatted), 80)
	if err != nil {
		t.Fatalf("FormatSource second pass failed: %v", err)
	}
	if formatted2 != formatted {
		t.Errorf("FormatSource not idempotent:\n--- pass1 ---\n%s\n--- pass2 ---\n%s", formatted, formatted2)
	}

	// Missing file error
	if _, err := FormatFile(filepath.Join(dir, "missing.fml"), 80); err == nil {
		t.Errorf("expected error for missing file in FormatFile")
	}

	// Parse error file
	badPath := filepath.Join(dir, "bad.fml")
	if err := os.WriteFile(badPath, []byte("let = ("), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := FormatFile(badPath, 80); err == nil {
		t.Errorf("expected parse error from FormatFile")
	}

	// looksLikeCharLiteral edge cases
	if looksLikeCharLiteral([]byte("'a"), 0) {
		t.Errorf("expected false for short slice")
	}
	if looksLikeCharLiteral([]byte("'' "), 0) {
		t.Errorf("expected false for empty char literal")
	}
	if !looksLikeCharLiteral([]byte("'\\n'"), 0) {
		t.Errorf("expected true for escaped char literal")
	}
	if looksLikeCharLiteral([]byte("'\n'"), 0) {
		t.Errorf("expected false for newline char literal")
	}
}

// TestWP14_BenchFileAndREPLCoverage directly tests BenchFile, :bench, CheckFile,
// isIncompleteREPLInput, isPersistentASTNode, and RunInteractive error/multiline paths.
func TestWP14_BenchFileAndREPLCoverage(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()

	// 1. BenchFile with closure bench_ and non-closure bench_
	benchPath := filepath.Join(dir, "bench_ok.fml")
	benchSrc := "let bench_fast () = 1 + 2\nlet bench_val = 42\nlet helper x = x + 1\n"
	if err := os.WriteFile(benchPath, []byte(benchSrc), 0644); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	ran, err := BenchFile(benchPath, &out)
	if err != nil {
		t.Fatalf("BenchFile failed: %v", err)
	}
	if ran != 2 {
		t.Fatalf("BenchFile ran = %d, want 2; output:\n%s", ran, out.String())
	}
	if !strings.Contains(out.String(), "bench_fast") || !strings.Contains(out.String(), "bench_val") {
		t.Errorf("expected both benchmarks in output:\n%s", out.String())
	}

	// 2. BenchFile with no bench_ bindings
	noBenchPath := filepath.Join(dir, "no_bench.fml")
	if err := os.WriteFile(noBenchPath, []byte("let x = 1\n"), 0644); err != nil {
		t.Fatal(err)
	}
	ran0, err := BenchFile(noBenchPath, &out)
	if err != nil || ran0 != 0 {
		t.Errorf("expected (0, nil) for no-bench file, got (%d, %v)", ran0, err)
	}

	// 3. BenchFile parse error & missing file
	if _, err := BenchFile(filepath.Join(dir, "nope.fml"), &out); err == nil {
		t.Errorf("expected error for missing file")
	}
	typeErrPath := filepath.Join(dir, "bench_typeerr.fml")
	if err := os.WriteFile(typeErrPath, []byte("let bench_bad () = 1 + \"x\"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := BenchFile(typeErrPath, &out); err == nil {
		t.Errorf("expected compile error for ill-typed bench")
	}
	rtErrPath := filepath.Join(dir, "bench_rterr.fml")
	if err := os.WriteFile(rtErrPath, []byte("let bench_boom () = 1 / 0\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := BenchFile(rtErrPath, &out); err == nil {
		t.Errorf("expected runtime error from bench_boom")
	}
	topErrPath := filepath.Join(dir, "bench_toperr.fml")
	if err := os.WriteFile(topErrPath, []byte("let _ = 1 / 0\nlet bench_never () = 1\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := BenchFile(topErrPath, &out); err == nil {
		t.Errorf("expected top-level runtime error")
	}

	// 4. Session :bench, :help, :fmt, :type error, :ir error, empty line, mutual let rec
	var sessOut bytes.Buffer
	sess := NewSession(&sessOut)
	if res, err := sess.EvalLine("   "); err != nil || res != "" {
		t.Errorf("empty EvalLine = (%q, %v)", res, err)
	}
	if res, err := sess.EvalLine(":help"); err != nil || !strings.Contains(res, ":bench") {
		t.Errorf(":help = (%q, %v)", res, err)
	}
	if res, err := sess.EvalLine(":fmt let x=1+2"); err != nil || !strings.Contains(res, "let x = 1 + 2") {
		t.Errorf(":fmt = (%q, %v)", res, err)
	}
	if res, err := sess.EvalLine(":bench 1 + 2 + 3"); err != nil || !strings.Contains(res, "ns/op") {
		t.Errorf(":bench fast = (%q, %v)", res, err)
	}
	// Slightly heavier expression to exercise early 2ms calibration return branch
	if _, err := sess.EvalLine("let rec spin n = if n <= 0 then 0 else spin (n - 1)"); err != nil {
		t.Fatalf("define spin: %v", err)
	}
	if res, err := sess.EvalLine(":bench spin 4000"); err != nil || !strings.Contains(res, "iterations") {
		t.Errorf(":bench spin = (%q, %v)", res, err)
	}
	if _, err := sess.EvalLine(":bench let ="); err == nil {
		t.Errorf("expected parse error for :bench")
	}
	if _, err := sess.EvalLine(":bench 1 + \"a\""); err == nil {
		t.Errorf("expected type error for :bench")
	}
	if _, err := sess.EvalLine(":bench 1 / 0"); err == nil {
		t.Errorf("expected runtime error for :bench")
	}
	if _, err := sess.EvalLine(":type let ="); err == nil {
		t.Errorf("expected parse error for :type")
	}
	if _, err := sess.EvalLine(":type 1 + \"a\""); err == nil {
		t.Errorf("expected type error for :type")
	}
	if _, err := sess.EvalLine(":ir let ="); err == nil {
		t.Errorf("expected parse error for :ir")
	}
	if _, err := sess.EvalLine(":ir 1 + \"a\""); err == nil {
		t.Errorf("expected type error for :ir")
	}
	// Persistent mutual let rec vs expression let rec ... in ...
	if _, err := sess.EvalLine("let rec is_even n = if n = 0 then true else is_odd (n - 1) and is_odd n = if n = 0 then false else is_even (n - 1)"); err != nil {
		t.Fatalf("mutual let rec failed: %v", err)
	}
	if res, err := sess.EvalLine("is_even 4"); err != nil || !strings.Contains(res, "true") {
		t.Errorf("is_even 4 = (%q, %v)", res, err)
	}
	if res, err := sess.EvalLine("let rec a n = if n = 0 then 1 else b (n - 1) and b n = if n = 0 then 2 else a (n - 1) in a 2"); err != nil || !strings.Contains(res, "1") {
		t.Errorf("let rec ... in ... = (%q, %v)", res, err)
	}

	// 5. CheckFile with sig, module, let, and error paths
	checkPath := filepath.Join(dir, "check_ok.fml")
	checkSrc := "module type S = sig\n  val x : int\nend\nmodule M = struct\n  let x = 1\nend\nlet y = M.x\n"
	if err := os.WriteFile(checkPath, []byte(checkSrc), 0644); err != nil {
		t.Fatal(err)
	}
	summary, err := CheckFile(checkPath)
	if err != nil {
		t.Fatalf("CheckFile valid failed: %v", err)
	}
	if !strings.Contains(summary, "module type S") || !strings.Contains(summary, "module M") || !strings.Contains(summary, "val y") {
		t.Errorf("unexpected CheckFile summary:\n%s", summary)
	}
	if _, err := CheckFile(filepath.Join(dir, "missing.fml")); err == nil {
		t.Errorf("expected error for missing file in CheckFile")
	}
	if _, err := CheckFile(typeErrPath); err == nil {
		t.Errorf("expected type error in CheckFile")
	}

	// 6. isIncompleteREPLInput branches
	incompleteCases := []struct {
		in   string
		want bool
	}{
		{"", false},
		{":help", false},
		{"   // only comment", false},
		{"let x = 1;;", false},
		{"\"unterminated", true},
		{"(* unterminated comment", true},
		{"[1; 2", true},
		{"{ a = 1", true},
		{"<@ 1 + 2", true},
		{"let x = [1]; let y = { a = 1 }; <@ 1 @>", false},
		{"let = (", false},
		{"let x = 1 \\", true},
	}
	for _, tc := range incompleteCases {
		if got := isIncompleteREPLInput(tc.in); got != tc.want {
			t.Errorf("isIncompleteREPLInput(%q) = %v, want %v", tc.in, got, tc.want)
		}
	}

	// 7. RunInteractive with multiline ;; submission, blank lines, and pending error at EOF
	inStr := "\nlet f x =\n  x + 1;;\nf 41\nlet bad =\n  1 + \"x\"\n"
	var replBuf bytes.Buffer
	if err := RunInteractive(strings.NewReader(inStr), &replBuf); err != nil {
		t.Fatalf("RunInteractive failed: %v", err)
	}
	if !strings.Contains(replBuf.String(), "42") || !strings.Contains(replBuf.String(), "error:") {
		t.Errorf("unexpected RunInteractive output:\n%s", replBuf.String())
	}
}

// TestWP14_LSPInvalidParamsAndEdgePaths exercises -32602 invalid params handling across
// all JSON-RPC methods plus UTF-16, hover, formatting, highlights, and IDE helper edge cases.
func TestWP14_LSPInvalidParamsAndEdgePaths(t *testing.T) {
	t.Parallel()

	methods := []string{
		"initialize",
		"textDocument/hover",
		"textDocument/definition",
		"textDocument/documentSymbol",
		"textDocument/references",
		"textDocument/rename",
		"textDocument/formatting",
		"textDocument/completion",
		"textDocument/signatureHelp",
		"textDocument/codeAction",
		"textDocument/inlayHint",
		"workspace/symbol",
		"textDocument/semanticTokens/full",
		"textDocument/semanticTokens/range",
		"textDocument/codeLens",
		"textDocument/foldingRange",
		"textDocument/prepareCallHierarchy",
		"callHierarchy/incomingCalls",
		"callHierarchy/outgoingCalls",
		"textDocument/documentHighlight",
		"textDocument/selectionRange",
		"textDocument/documentLink",
	}

	var out bytes.Buffer
	srv := NewLSPServer(&out)
	for i, m := range methods {
		// Pass a JSON primitive ("bad") as params so struct unmarshaling fails -> -32602
		raw := fmt.Sprintf(`{"jsonrpc":"2.0","id":%d,"method":%q,"params":"bad"}`, i+1, m)
		srv.HandleJSONRPC([]byte(raw))
	}
	// Also test initialize with workspaceFolders + rootPath + duplicate root
	dir := t.TempDir()
	srv.HandleJSONRPC(wp14MarshalRPC(t, 999, "initialize", map[string]any{
		"rootUri":  localPathToURI(dir),
		"rootPath": dir,
		"workspaceFolders": []map[string]any{
			{"uri": localPathToURI(dir)},
			{"uri": ""},
		},
	}))

	frames := wp14ParseFrames(out.Bytes())
	errCount := 0
	for _, f := range frames {
		if f.Error != nil {
			errCount++
		}
	}
	if errCount != len(methods) {
		t.Errorf("expected %d -32602 errors, got %d", len(methods), errCount)
	}

	// UTF-16 & position helpers
	if got := utf8ByteOffsetToUTF16("hello", -1); got != 0 {
		t.Errorf("utf8ByteOffsetToUTF16(-1) = %d", got)
	}
	if got := utf8ByteOffsetToUTF16("hi😀", 999); got != 4 {
		t.Errorf("utf8ByteOffsetToUTF16(999) = %d, want 4", got)
	}
	if got := utf16ColToUTF8ByteOffset("hi", -1); got != 0 {
		t.Errorf("utf16ColToUTF8ByteOffset(-1) = %d", got)
	}
	if got := lexerColToUTF16("\t😀abc", 99); got != 6 {
		t.Errorf("lexerColToUTF16 tab+emoji = %d, want 6", got)
	}
	if _, ok := posToByteOffset([]byte("abc"), lspPosition{Line: -1, Character: 0}); ok {
		t.Errorf("expected false for negative line")
	}

	// tokenSpanUTF16 multiline token + fallback
	multiSrc := []byte("let s = \"line1\nline2\"")
	multiTok := token.Token{Line: 1, Col: 9, Start: 8, End: uint32(len(multiSrc))}
	rng := tokenSpanUTF16(multiSrc, multiTok, "")
	if rng.End.Line != 1 || rng.End.Character != 6 {
		t.Errorf("unexpected multiline tokenSpanUTF16: %+v", rng)
	}
	fbRng := tokenSpanUTF16(nil, token.Token{Line: 2, Col: 5}, "ident")
	if fbRng.Start.Line != 1 || fbRng.Start.Character != 4 || fbRng.End.Character != 9 {
		t.Errorf("unexpected fallback tokenSpanUTF16: %+v", fbRng)
	}

	// splitCallTokens with strings, parens, brackets, braces, tabs
	toks := splitCallTokens(`foo (1 + 2) "a \"b\" c" [1; 2] {x = 1}	bar`)
	if len(toks) != 6 {
		t.Errorf("splitCallTokens len = %d (%v), want 6", len(toks), toks)
	}

	// countTopLevelCommas with nested parens/brackets/braces/strings
	if c := countTopLevelCommas(`(1, 2), [3, 4], {a = 1, b = 2}, "x,y", 5`); c != 4 {
		t.Errorf("countTopLevelCommas = %d, want 4", c)
	}

	// LSP queries on missing URI and parse-error doc
	missingURI := "file:///does/not/exist.fml"
	if h := srv.computeHover(missingURI, lspPosition{}); h != "" {
		t.Errorf("expected empty hover for missing URI, got %q", h)
	}
	if d := srv.computeDefinition(missingURI, lspPosition{}); d != nil {
		t.Errorf("expected nil def for missing URI")
	}
	if syms := srv.computeDocumentSymbols(missingURI); syms != nil {
		t.Errorf("expected nil symbols for missing URI")
	}
	if refs := srv.computeReferences(missingURI, lspPosition{}); refs != nil {
		t.Errorf("expected nil refs for missing URI")
	}
	if fmtEdits := srv.computeFormatting(missingURI); fmtEdits != nil {
		t.Errorf("expected nil formatting for missing URI")
	}
	if hi := srv.computeDocumentHighlights(missingURI, lspPosition{}); len(hi) != 0 {
		t.Errorf("expected empty highlights for missing URI, got %+v", hi)
	}
	if ca := srv.computeCodeActions(missingURI, lspRange{}); len(ca) != 0 {
		t.Errorf("expected empty codeActions for missing URI, got %+v", ca)
	}
	if ih := srv.computeInlayHints(missingURI, lspRange{}); len(ih) != 0 {
		t.Errorf("expected empty inlayHints for missing URI, got %+v", ih)
	}
	if cl := srv.computeCodeLenses(missingURI); len(cl) != 0 {
		t.Errorf("expected empty codeLenses for missing URI, got %+v", cl)
	}
	if fr := srv.computeFoldingRanges(missingURI); len(fr) != 0 {
		t.Errorf("expected empty foldingRanges for missing URI, got %+v", fr)
	}
	if sr := srv.computeSelectionRanges(missingURI, []lspPosition{{}}); len(sr) != 0 {
		t.Errorf("expected empty selectionRanges for missing URI, got %+v", sr)
	}
	if dl := srv.computeDocumentLinks(missingURI); len(dl) != 0 {
		t.Errorf("expected empty documentLinks for missing URI, got %+v", dl)
	}
	if sh := srv.computeSignatureHelp(missingURI, lspPosition{}); sh != nil {
		t.Errorf("expected nil signatureHelp for missing URI")
	}

	// Open a valid document with comments, literals, builtins, and nested calls for hover/highlights/semanticTokens/sigHelp
	docURI := localPathToURI(filepath.Join(dir, "rich.fml"))
	richSrc := strings.Join([]string{
		"/// doc comment",
		"(* block (* nested *) comment",
		"   second line *)",
		"let add (a, b) = a + b",
		"let _ = add (1, 2)",
		"let _ = printfn \"hi\"",
		"let _ = add ((1 + 2), 3)",
		"",
	}, "\n")
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": docURI, "version": 1, "text": richSrc},
	}))

	// Hover on builtin printfn (line 5, col 10) -> fallback global scope lookup
	if h := srv.computeHover(docURI, lspPosition{Line: 5, Character: 10}); !strings.Contains(h, "printfn") {
		t.Errorf("expected hover for printfn, got %q", h)
	}
	// Hover on literal 1 (line 4, col 13) -> non-ident node type hover
	if h := srv.computeHover(docURI, lspPosition{Line: 4, Character: 13}); !strings.Contains(h, "int") {
		t.Errorf("expected int hover on literal, got %q", h)
	}
	// Document highlights on keyword `let` (line 3, col 1) -> empty, and on `add` (line 4, col 9)
	_ = srv.computeDocumentHighlights(docURI, lspPosition{Line: 3, Character: 1})
	if hi := srv.computeDocumentHighlights(docURI, lspPosition{Line: 4, Character: 9}); len(hi) < 2 {
		t.Errorf("expected highlights for add, got %+v", hi)
	}
	// Semantic tokens full & range covering nested block comments
	if st := srv.computeSemanticTokens(docURI); st == nil || len(st.Data) == 0 {
		t.Errorf("expected semantic tokens for rich.fml")
	}
	if stRange := srv.computeSemanticTokensRange(docURI, lspRange{
		Start: lspPosition{Line: 3, Character: 0},
		End:   lspPosition{Line: 5, Character: 20},
	}); stRange == nil {
		t.Errorf("expected semantic tokens range")
	}
	// Signature help inside nested call `add ((1 + 2), 3)` (line 6, col 22)
	if sh := srv.computeSignatureHelp(docURI, lspPosition{Line: 6, Character: 22}); sh == nil || sh.ActiveParameter != 1 {
		t.Errorf("expected signatureHelp with activeParameter=1, got %+v", sh)
	}

	// Open a doc with an unresolved symbol to cover fallback highlight path
	unresURI := localPathToURI(filepath.Join(dir, "unres.fml"))
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": unresURI, "version": 1, "text": "let a = unknown_sym\nlet b = unknown_sym\n"},
	}))
	if hi := srv.computeDocumentHighlights(unresURI, lspPosition{Line: 0, Character: 10}); len(hi) != 2 {
		t.Errorf("expected 2 fallback highlights for unknown_sym, got %+v", hi)
	}

	// Open a parse-error doc to hit error paths in formatting / resilientDocAnalysis
	badURI := localPathToURI(filepath.Join(dir, "broken.fml"))
	srv.HandleJSONRPC(wp14MarshalRPC(t, nil, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": badURI, "version": 1, "text": "let x = 1\nlet y = (\n"},
	}))
	if edits := srv.computeFormatting(badURI); edits != nil {
		t.Errorf("expected nil formatting on syntax-error doc")
	}
	if comp := srv.computeCompletion(badURI, lspPosition{Line: 1, Character: 9}); comp == nil {
		t.Errorf("expected non-nil resilient completion on broken doc")
	}
}
