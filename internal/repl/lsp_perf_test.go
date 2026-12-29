package repl

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
)

func buildNestedFML(depth int) string {
	var sb strings.Builder
	sb.WriteString("let helper x = x + 1\n")
	sb.WriteString("let deep n =\n")
	for i := 0; i < depth; i++ {
		fmt.Fprintf(&sb, "    let v%d =\n", i)
		fmt.Fprintf(&sb, "        let t%d = helper (n + %d) in\n", i, i)
		fmt.Fprintf(&sb, "        t%d + 1\n", i)
		sb.WriteString("    in\n")
	}
	fmt.Fprintf(&sb, "    v%d\n", depth-1)
	sb.WriteString("let test_deep () = deep 1\n")
	return sb.String()
}

func marshalLSPRequest(t *testing.T, id int, method string, params any) []byte {
	t.Helper()
	msg := map[string]any{
		"jsonrpc": "2.0",
		"method":  method,
		"params":  params,
	}
	if id > 0 {
		msg["id"] = id
	}
	b, err := json.Marshal(msg)
	if err != nil {
		t.Fatalf("marshal %s: %v", method, err)
	}
	return b
}

// TestM5F01_AllHandlersUseDocAnalysisCache verifies that all 8 LSP handlers
// route through getDocAnalysis, reuse cached analysis on warm requests, and
// properly invalidate on didChange and didClose.
func TestM5F01_AllHandlersUseDocAnalysisCache(t *testing.T) {
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri1 := "file:///cache_main.fml"
	uri2 := "file:///cache_helper.fml"

	src2 := "let remoteAdd a b = a + b\n"
	src1 := strings.Join([]string{
		"open List",
		"let baseVal = 42",
		"let localMul x y =",
		"    let prod = x * y",
		"    prod + remoteAdd x y",
		"let test_calc () =",
		"    let s = \"./other.fml\"",
		"    localMul 3 4",
		"",
	}, "\n")

	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": uri2, "version": 1, "text": src2},
	}))
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": uri1, "version": 1, "text": src1},
	}))

	// Warm both documents (didOpen already analyzed them via getDocAnalysis).
	missesAfterOpen := srv.CacheMisses
	hitsBefore := srv.CacheHits

	// 1. documentSymbol
	syms := srv.computeDocumentSymbols(uri1)
	if len(syms) < 2 {
		t.Fatalf("expected >=2 document symbols, got %+v", syms)
	}
	// 2. inlayHint
	hints := srv.computeInlayHints(uri1, lspRange{})
	if len(hints) == 0 {
		t.Fatalf("expected non-empty inlay hints")
	}
	// 3. codeLens
	lenses := srv.computeCodeLenses(uri1)
	if len(lenses) < 2 {
		t.Fatalf("expected >=2 code lenses (type + test_), got %+v", lenses)
	}
	// 4. foldingRange
	folds := srv.computeFoldingRanges(uri1)
	if len(folds) == 0 {
		t.Fatalf("expected non-empty folding ranges")
	}
	// 5. callHierarchy (prepare + incoming + outgoing)
	prep := srv.computePrepareCallHierarchy(uri1, lspPosition{Line: 2, Character: 6})
	if len(prep) != 1 || prep[0].Name != "localMul" {
		t.Fatalf("expected prepareCallHierarchy for localMul, got %+v", prep)
	}
	incoming := srv.computeIncomingCalls(prep[0])
	if len(incoming) == 0 || incoming[0].From.Name != "test_calc" {
		t.Fatalf("expected incoming call from test_calc, got %+v", incoming)
	}
	outgoing := srv.computeOutgoingCalls(prep[0])
	foundRemote := false
	for _, oc := range outgoing {
		if oc.To.Name == "remoteAdd" {
			foundRemote = true
			break
		}
	}
	if !foundRemote {
		t.Fatalf("expected outgoing call to remoteAdd, got %+v", outgoing)
	}
	// 6. documentHighlight
	highlights := srv.computeDocumentHighlights(uri1, lspPosition{Line: 2, Character: 6})
	if len(highlights) < 2 {
		t.Fatalf("expected >=2 document highlights for localMul, got %+v", highlights)
	}
	// 7. selectionRange
	selRanges := srv.computeSelectionRanges(uri1, []lspPosition{{Line: 3, Character: 8}})
	if len(selRanges) != 1 || selRanges[0].Parent == nil {
		t.Fatalf("expected nested selection range, got %+v", selRanges)
	}
	// 8. documentLink
	links := srv.computeDocumentLinks(uri1)
	if len(links) < 2 {
		t.Fatalf("expected >=2 document links (open + string .fml), got %+v", links)
	}

	if srv.CacheMisses != missesAfterOpen {
		t.Fatalf("expected 0 additional cache misses across all 8 warm handlers, got %d -> %d", missesAfterOpen, srv.CacheMisses)
	}
	if srv.CacheHits <= hitsBefore {
		t.Fatalf("expected CacheHits to increase across all 8 warm handlers, got %d -> %d", hitsBefore, srv.CacheHits)
	}

	// Verify invalidation on didChange updates derived call hierarchy and symbols.
	src1V2 := strings.Join([]string{
		"let renamedFn x =",
		"    x + 10",
		"let test_v2 () = renamedFn 5",
		"",
	}, "\n")
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": uri1, "version": 2},
		"contentChanges": []map[string]any{{"text": src1V2}},
	}))
	symsV2 := srv.computeDocumentSymbols(uri1)
	if len(symsV2) != 2 || symsV2[0].Name != "renamedFn" {
		t.Fatalf("expected updated document symbols after didChange, got %+v", symsV2)
	}
	prepV2 := srv.computePrepareCallHierarchy(uri1, lspPosition{Line: 0, Character: 6})
	if len(prepV2) != 1 || prepV2[0].Name != "renamedFn" {
		t.Fatalf("expected updated call hierarchy after didChange, got %+v", prepV2)
	}
	incV2 := srv.computeIncomingCalls(prepV2[0])
	if len(incV2) != 1 || incV2[0].From.Name != "test_v2" {
		t.Fatalf("expected incoming call from test_v2 after didChange, got %+v", incV2)
	}

	// Verify invalidation on didClose removes doc and cached entries.
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didClose", map[string]any{
		"textDocument": map[string]any{"uri": uri1},
	}))
	if got := srv.computeDocumentSymbols(uri1); got != nil {
		t.Fatalf("expected nil symbols after didClose, got %+v", got)
	}
	if got := srv.computeFoldingRanges(uri1); len(got) != 0 {
		t.Fatalf("expected empty folding ranges after didClose, got %+v", got)
	}
	if got := srv.computeIncomingCalls(prepV2[0]); len(got) != 0 {
		t.Fatalf("expected no incoming calls from closed doc, got %+v", got)
	}
}

// TestM5F01_ExternalOpenDoesNotLeakDeclsIntoCallHierarchy ensures that when
// ParseSourceInDir loads an external module via `open`, call hierarchy and
// folding ranges for the primary document do not leak nodes from the imported file.
func TestM5F01_ExternalOpenDoesNotLeakDeclsIntoCallHierarchy(t *testing.T) {
	dir := t.TempDir()
	helperPath := filepath.Join(dir, "Helper.fml")
	mainPath := filepath.Join(dir, "Main.fml")

	helperSrc := "let extHelper x =\n    let y = x + 1\n    y * 2\n"
	mainSrc := "open Helper\nlet runMain v =\n    extHelper v\n"
	if err := os.WriteFile(helperPath, []byte(helperSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(mainPath, []byte(mainSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	var out bytes.Buffer
	srv := NewLSPServer(&out)
	mainURI := localPathToURI(mainPath)
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": mainURI, "version": 1, "text": mainSrc},
	}))

	// extHelper is NOT declared in Main.fml (and Helper.fml is not open in s.Docs).
	// Call hierarchy for Main.fml must not claim extHelper is declared in Main.fml.
	prepExt := srv.computePrepareCallHierarchy(mainURI, lspPosition{Line: 2, Character: 5})
	if len(prepExt) != 0 {
		t.Fatalf("leaked imported declaration from Helper.fml into Main.fml call hierarchy: %+v", prepExt)
	}
	prepMain := srv.computePrepareCallHierarchy(mainURI, lspPosition{Line: 1, Character: 5})
	if len(prepMain) != 1 || prepMain[0].Name != "runMain" {
		t.Fatalf("expected runMain in Main.fml call hierarchy, got %+v", prepMain)
	}

	// Folding ranges for Main.fml should only have valid line ranges within Main.fml (lines 0..2).
	folds := srv.computeFoldingRanges(mainURI)
	for _, f := range folds {
		if f.StartLine < 0 || f.EndLine > 2 {
			t.Fatalf("invalid folding range %+v for 3-line Main.fml", f)
		}
	}
}

// TestM5F02_MemoizedFoldingAndSelectionRanges verifies correctness of memoized
// nodeLineBounds and nodeTokenSpan on deeply nested ASTs and confirms caching.
func TestM5F02_MemoizedFoldingAndSelectionRanges(t *testing.T) {
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri := "file:///deep_nested.fml"
	src := buildNestedFML(80)

	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": uri, "version": 1, "text": src},
	}))

	folds := srv.computeFoldingRanges(uri)
	if len(folds) < 80 {
		t.Fatalf("expected >=80 folding ranges for 80-deep nested lets, got %d", len(folds))
	}
	// Outer `let deep n =` starts at line 1 and should span down to line before `test_deep`.
	lines := strings.Split(src, "\n")
	expectedEndLine := len(lines) - 3 // line of `    v79`
	foundDeepFold := false
	for _, f := range folds {
		if f.StartLine == 1 && f.EndLine == expectedEndLine {
			foundDeepFold = true
			break
		}
	}
	if !foundDeepFold {
		t.Fatalf("expected outer fold [1..%d] in folds (first 5: %+v)", expectedEndLine, folds[:min(5, len(folds))])
	}

	// Request selection range at innermost expression `v79` on expectedEndLine.
	sel := srv.computeSelectionRanges(uri, []lspPosition{{Line: expectedEndLine, Character: 5}})
	if len(sel) != 1 {
		t.Fatalf("expected 1 selection range, got %d", len(sel))
	}
	// Count parent chain depth; deeply nested lets must produce a rich hierarchy.
	chainDepth := 0
	for cur := &sel[0]; cur != nil; cur = cur.Parent {
		chainDepth++
		if cur.Parent != nil {
			// Parent range must contain or equal child range.
			if !rangeContainsPos(cur.Parent.Range, cur.Range.Start) || !rangeContainsPos(cur.Parent.Range, cur.Range.End) {
				t.Fatalf("selection parent %+v does not contain child %+v", cur.Parent.Range, cur.Range)
			}
		}
	}
	if chainDepth < 20 {
		t.Fatalf("expected deep selection range parent chain (>=20), got %d", chainDepth)
	}
}

// TestM5F01_ConcurrentLSPRequestsRaceSafety verifies concurrent HandleJSONRPC
// calls across all 8 cached handlers + didChange remain race-free under -race.
func TestM5F01_ConcurrentLSPRequestsRaceSafety(t *testing.T) {
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri := "file:///race_test.fml"
	src := buildNestedFML(15)

	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": uri, "version": 1, "text": src},
	}))

	var wg sync.WaitGroup
	methods := []struct {
		method string
		params map[string]any
	}{
		{"textDocument/documentSymbol", map[string]any{"textDocument": map[string]any{"uri": uri}}},
		{"textDocument/inlayHint", map[string]any{"textDocument": map[string]any{"uri": uri}, "range": lspRange{}}},
		{"textDocument/codeLens", map[string]any{"textDocument": map[string]any{"uri": uri}}},
		{"textDocument/foldingRange", map[string]any{"textDocument": map[string]any{"uri": uri}}},
		{"textDocument/prepareCallHierarchy", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": lspPosition{Line: 0, Character: 5}}},
		{"textDocument/documentHighlight", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": lspPosition{Line: 0, Character: 5}}},
		{"textDocument/selectionRange", map[string]any{"textDocument": map[string]any{"uri": uri}, "positions": []lspPosition{{Line: 2, Character: 8}}}},
		{"textDocument/documentLink", map[string]any{"textDocument": map[string]any{"uri": uri}}},
	}

	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			for i := 0; i < 10; i++ {
				m := methods[(worker+i)%len(methods)]
				srv.HandleJSONRPC(marshalLSPRequest(t, worker*100+i+1, m.method, m.params))
				if i == 5 && worker == 0 {
					srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didChange", map[string]any{
						"textDocument":   map[string]any{"uri": uri, "version": 2},
						"contentChanges": []map[string]any{{"text": src + "\nlet extra = 1\n"}},
					}))
				}
			}
		}(g)
	}
	wg.Wait()
}

func BenchmarkLSPDocumentSymbolsCached(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_syms.fml"
	srv.Docs[uri] = buildNestedFML(30)
	_ = srv.getDocAnalysis(uri)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeDocumentSymbols(uri)
	}
}

func BenchmarkLSPInlayHintsCached(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_inlay.fml"
	srv.Docs[uri] = buildNestedFML(30)
	_ = srv.getDocAnalysis(uri)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeInlayHints(uri, lspRange{})
	}
}

func BenchmarkLSPCodeLensesCached(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_lens.fml"
	srv.Docs[uri] = buildNestedFML(30)
	_ = srv.getDocAnalysis(uri)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeCodeLenses(uri)
	}
}

func BenchmarkLSPCallHierarchyCached(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	for i := 0; i < 8; i++ {
		u := fmt.Sprintf("file:///bench_ch_%d.fml", i)
		srv.Docs[u] = fmt.Sprintf("let fn%d x = helper (x + %d)\n", i, i)
	}
	uri := "file:///bench_ch_main.fml"
	srv.Docs[uri] = buildNestedFML(20)
	for u := range srv.Docs {
		_ = srv.getDocAnalysis(u)
	}
	prep := srv.computePrepareCallHierarchy(uri, lspPosition{Line: 0, Character: 5})
	if len(prep) == 0 {
		b.Fatal("expected prepareCallHierarchy item")
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeIncomingCalls(prep[0])
		_ = srv.computeOutgoingCalls(prep[0])
	}
}

func BenchmarkLSPFoldingRangesDeepNesting(b *testing.B) {
	for _, depth := range []int{50, 200} {
		b.Run(fmt.Sprintf("depth=%d/cached", depth), func(b *testing.B) {
			srv := NewLSPServer(&bytes.Buffer{})
			uri := "file:///bench_fold.fml"
			srv.Docs[uri] = buildNestedFML(depth)
			_ = srv.getDocAnalysis(uri)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				_ = srv.computeFoldingRanges(uri)
			}
		})
		b.Run(fmt.Sprintf("depth=%d/cold_bounds", depth), func(b *testing.B) {
			srv := NewLSPServer(&bytes.Buffer{})
			uri := "file:///bench_fold.fml"
			srv.Docs[uri] = buildNestedFML(depth)
			entry := srv.getDocAnalysis(uri)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				entry.lineBounds = nil
				_ = srv.computeFoldingRanges(uri)
			}
		})
	}
}

func BenchmarkLSPSelectionRangesDeepNesting(b *testing.B) {
	for _, depth := range []int{50, 200} {
		b.Run(fmt.Sprintf("depth=%d/cached", depth), func(b *testing.B) {
			srv := NewLSPServer(&bytes.Buffer{})
			uri := "file:///bench_sel.fml"
			src := buildNestedFML(depth)
			srv.Docs[uri] = src
			_ = srv.getDocAnalysis(uri)
			lines := strings.Split(src, "\n")
			pos := []lspPosition{{Line: len(lines) - 3, Character: 5}}
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				_ = srv.computeSelectionRanges(uri, pos)
			}
		})
		b.Run(fmt.Sprintf("depth=%d/cold_bounds", depth), func(b *testing.B) {
			srv := NewLSPServer(&bytes.Buffer{})
			uri := "file:///bench_sel.fml"
			src := buildNestedFML(depth)
			srv.Docs[uri] = src
			entry := srv.getDocAnalysis(uri)
			lines := strings.Split(src, "\n")
			pos := []lspPosition{{Line: len(lines) - 3, Character: 5}}
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				entry.tokenSpans = nil
				entry.selectionRanges = nil
				entry.selectionReady = false
				_ = srv.computeSelectionRanges(uri, pos)
			}
		})
	}
}

func BenchmarkLSPDocumentHighlightsCached(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_hl.fml"
	srv.Docs[uri] = buildNestedFML(30)
	_ = srv.getDocAnalysis(uri)
	pos := lspPosition{Line: 0, Character: 5}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeDocumentHighlights(uri, pos)
	}
}

func BenchmarkLSPDocumentLinksCached(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_links.fml"
	srv.Docs[uri] = "open List\nlet p = \"./mod.fml\"\n" + buildNestedFML(30)
	_ = srv.getDocAnalysis(uri)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeDocumentLinks(uri)
	}
}

func setupM5F03Workspace(t testing.TB, extraFiles int) (string, string, string, string) {
	t.Helper()
	ws := t.TempDir()

	depDir := filepath.Join(ws, "dep_lib")
	depSrc := filepath.Join(depDir, "src")
	if err := os.MkdirAll(depSrc, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(depDir, "fml.toml"), []byte("[package]\nname = \"dep_lib\"\n[build]\nsrc_dirs = [\"src\"]\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(depSrc, "DepMod.fml"), []byte("let depHelper x = x + 10\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	appDir := filepath.Join(ws, "app")
	appSrc := filepath.Join(appDir, "src")
	if err := os.MkdirAll(appSrc, 0o755); err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(appDir, "fml.toml")
	manifestText := "[package]\nname = \"app\"\n[build]\nsrc_dirs = [\"src\"]\n[dependencies]\ndep_lib = { path = \"../dep_lib\" }\n"
	if err := os.WriteFile(manifestPath, []byte(manifestText), 0o644); err != nil {
		t.Fatal(err)
	}

	helperPath := filepath.Join(appSrc, "Helper.fml")
	if err := os.WriteFile(helperPath, []byte("let helperCalc x = x * 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < extraFiles; i++ {
		p := filepath.Join(appSrc, fmt.Sprintf("Extra%02d.fml", i))
		if err := os.WriteFile(p, []byte(fmt.Sprintf("let extraFn%02d x = x + %d\n", i, i)), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	mainPath := filepath.Join(appSrc, "Main.fml")
	mainSrc := "open Helper\nopen DepMod\nlet runMain v = helperCalc v + depHelper v\nopen \n"
	if err := os.WriteFile(mainPath, []byte(mainSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	return appDir, manifestPath, mainPath, helperPath
}

func TestM5F03_ProjectDiscoveryAndWorkspaceCaches(t *testing.T) {
	appDir, manifestPath, mainPath, helperPath := setupM5F03Workspace(t, 12)
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	srv.WorkspaceRoots = []string{appDir}

	mainURI := localPathToURI(mainPath)
	mainSrcBytes, err := os.ReadFile(mainPath)
	if err != nil {
		t.Fatal(err)
	}
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": mainURI, "version": 1, "text": string(mainSrcBytes)},
	}))

	// 1. Cross-file module lookup (Helper and DepMod) hits cache on repeat calls.
	u1, e1 := srv.findModuleDocAnalysis(mainURI, "Helper")
	if u1 == "" || e1 == nil {
		t.Fatalf("expected Helper module analysis, got (%q, %v)", u1, e1)
	}
	uDep, eDep := srv.findModuleDocAnalysis(mainURI, "DepMod")
	if uDep == "" || eDep == nil {
		t.Fatalf("expected DepMod module analysis, got (%q, %v)", uDep, eDep)
	}
	hitsBefore := srv.CacheHits
	missesBefore := srv.CacheMisses
	if u1b, e1b := srv.findModuleDocAnalysis(mainURI, "Helper"); u1b != u1 || e1b == nil {
		t.Fatalf("expected cached Helper lookup, got (%q, %v)", u1b, e1b)
	}
	if srv.CacheHits <= hitsBefore || srv.CacheMisses != missesBefore {
		t.Fatalf("expected cache hit on repeated findModuleDocAnalysis (hits %d->%d, misses %d->%d)", hitsBefore, srv.CacheHits, missesBefore, srv.CacheMisses)
	}

	// 2. open module completion includes Helper and dep_lib.
	compItems := srv.computeCompletion(mainURI, lspPosition{Line: 3, Character: 5})
	hasLabel := func(items []lspCompletionItem, label string) bool {
		for _, it := range items {
			if it.Label == label {
				return true
			}
		}
		return false
	}
	if !hasLabel(compItems, "Helper") || !hasLabel(compItems, "dep_lib") {
		t.Fatalf("expected Helper and dep_lib in open completions, got %+v", compItems)
	}

	// 3. workspace/symbol finds symbols across open + closed project/dep files.
	wsSyms := srv.computeWorkspaceSymbols("helperCalc")
	if len(wsSyms) == 0 || wsSyms[0].Name != "helperCalc" {
		t.Fatalf("expected helperCalc in workspace symbols, got %+v", wsSyms)
	}

	// 4. Editing Helper.fml on disk invalidates disk symbol & disk doc caches.
	if err := os.WriteFile(helperPath, []byte("let helperCalcRenamed x = x * 3\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	wsSymsAfterEdit := srv.computeWorkspaceSymbols("helperCalcRenamed")
	if len(wsSymsAfterEdit) == 0 || wsSymsAfterEdit[0].Name != "helperCalcRenamed" {
		t.Fatalf("expected helperCalcRenamed after disk edit, got %+v", wsSymsAfterEdit)
	}

	// 5. Adding a new .fml file in src/ is picked up by open completion & workspace/symbol.
	newModPath := filepath.Join(filepath.Dir(mainPath), "BrandNewMod.fml")
	if err := os.WriteFile(newModPath, []byte("let brandNewSym x = x\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	compAfterAdd := srv.computeCompletion(mainURI, lspPosition{Line: 3, Character: 5})
	if !hasLabel(compAfterAdd, "BrandNewMod") {
		t.Fatalf("expected BrandNewMod in open completions after file creation, got %+v", compAfterAdd)
	}
	wsAfterAdd := srv.computeWorkspaceSymbols("brandNewSym")
	if len(wsAfterAdd) == 0 || wsAfterAdd[0].Name != "brandNewSym" {
		t.Fatalf("expected brandNewSym in workspace symbols after file creation, got %+v", wsAfterAdd)
	}

	// 6. Updating fml.toml to add a new src_dirs root invalidates project path caches.
	extraRoot := filepath.Join(appDir, "extra_src")
	if err := os.MkdirAll(extraRoot, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(extraRoot, "ExtraRootMod.fml"), []byte("let extraRootFn x = x\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	updatedManifest := "[package]\nname = \"app\"\n[build]\nsrc_dirs = [\"src\", \"extra_src\"]\n[dependencies]\ndep_lib = { path = \"../dep_lib\" }\n"
	if err := os.WriteFile(manifestPath, []byte(updatedManifest), 0o644); err != nil {
		t.Fatal(err)
	}
	// Trigger via didSave on fml.toml as well as direct stat check.
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didSave", map[string]any{
		"textDocument": map[string]any{"uri": localPathToURI(manifestPath)},
	}))
	if uExtra, eExtra := srv.findModuleDocAnalysis(mainURI, "ExtraRootMod"); uExtra == "" || eExtra == nil {
		t.Fatalf("expected ExtraRootMod to resolve after fml.toml update, got (%q, %v)", uExtra, eExtra)
	}
	wsExtra := srv.computeWorkspaceSymbols("extraRootFn")
	if len(wsExtra) == 0 || wsExtra[0].Name != "extraRootFn" {
		t.Fatalf("expected extraRootFn in workspace symbols after fml.toml update, got %+v", wsExtra)
	}
}

func TestM5F03_ConcurrentProjectAndWorkspaceQueriesRaceSafety(t *testing.T) {
	appDir, manifestPath, mainPath, _ := setupM5F03Workspace(t, 8)
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	srv.WorkspaceRoots = []string{appDir}
	mainURI := localPathToURI(mainPath)
	raw, err := os.ReadFile(mainPath)
	if err != nil {
		t.Fatal(err)
	}
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": mainURI, "version": 1, "text": string(raw)},
	}))

	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			for i := 0; i < 8; i++ {
				switch (worker + i) % 3 {
				case 0:
					srv.HandleJSONRPC(marshalLSPRequest(t, worker*100+i+1, "textDocument/definition", map[string]any{
						"textDocument": map[string]any{"uri": mainURI},
						"position":     lspPosition{Line: 2, Character: 18},
					}))
				case 1:
					srv.HandleJSONRPC(marshalLSPRequest(t, worker*100+i+1, "textDocument/completion", map[string]any{
						"textDocument": map[string]any{"uri": mainURI},
						"position":     lspPosition{Line: 3, Character: 5},
					}))
				case 2:
					srv.HandleJSONRPC(marshalLSPRequest(t, worker*100+i+1, "workspace/symbol", map[string]any{
						"query": "extra",
					}))
				}
				if worker == 0 && i == 4 {
					srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didSave", map[string]any{
						"textDocument": map[string]any{"uri": localPathToURI(manifestPath)},
					}))
				}
			}
		}(g)
	}
	wg.Wait()
}

func ageDirTree(t testing.TB, root string) {
	t.Helper()
	past := time.Now().Add(-2 * time.Second)
	var dirs []string
	_ = filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			dirs = append(dirs, p)
		} else {
			_ = os.Chtimes(p, past, past)
		}
		return nil
	})
	for i := len(dirs) - 1; i >= 0; i-- {
		_ = os.Chtimes(dirs[i], past, past)
	}
}

func BenchmarkLSPFindModuleDocAnalysisCached(b *testing.B) {
	appDir, _, mainPath, _ := setupM5F03Workspace(b, 20)
	ageDirTree(b, filepath.Dir(appDir))
	srv := NewLSPServer(&bytes.Buffer{})
	srv.WorkspaceRoots = []string{appDir}
	mainURI := localPathToURI(mainPath)
	raw, err := os.ReadFile(mainPath)
	if err != nil {
		b.Fatal(err)
	}
	srv.Docs[mainURI] = string(raw)
	_, _ = srv.findModuleDocAnalysis(mainURI, "DepMod")
	_, _ = srv.findModuleDocAnalysis(mainURI, "List")
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_, _ = srv.findModuleDocAnalysis(mainURI, "DepMod")
		_, _ = srv.findModuleDocAnalysis(mainURI, "List")
	}
}

func BenchmarkLSPCompleteOpenModulesCached(b *testing.B) {
	appDir, _, mainPath, _ := setupM5F03Workspace(b, 20)
	ageDirTree(b, filepath.Dir(appDir))
	srv := NewLSPServer(&bytes.Buffer{})
	srv.WorkspaceRoots = []string{appDir}
	mainURI := localPathToURI(mainPath)
	srv.Docs[mainURI] = "open Helper\nopen DepMod\nlet runMain v = helperCalc v + depHelper v\n"
	ent := srv.getDocAnalysis(mainURI)
	_ = srv.completeOpenModules(mainURI, ent.parser.Arena, ent.checker, "")
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.completeOpenModules(mainURI, ent.parser.Arena, ent.checker, "")
	}
}

func BenchmarkLSPWorkspaceSymbolsCached(b *testing.B) {
	appDir, _, mainPath, _ := setupM5F03Workspace(b, 30)
	ageDirTree(b, filepath.Dir(appDir))
	srv := NewLSPServer(&bytes.Buffer{})
	srv.WorkspaceRoots = []string{appDir}
	mainURI := localPathToURI(mainPath)
	raw, err := os.ReadFile(mainPath)
	if err != nil {
		b.Fatal(err)
	}
	srv.Docs[mainURI] = string(raw)
	_ = srv.computeWorkspaceSymbols("extra")
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeWorkspaceSymbols("extra")
	}
}

func buildLargeFMLDoc(numFuncs int) string {
	var sb strings.Builder
	sb.WriteString("/// header doc comment\n")
	sb.WriteString("(* block (* nested *) comment *)\n")
	sb.WriteString("let seedVal = 42\n")
	for i := 0; i < numFuncs; i++ {
		fmt.Fprintf(&sb, "let fn%03d x = x + %d\n", i, i)
	}
	return sb.String()
}

func buildLongLineFML(terms int) string {
	var sb strings.Builder
	sb.WriteString("let s = \"😀αβ\" \n")
	sb.WriteString("let bigSum = 0")
	for i := 1; i <= terms; i++ {
		fmt.Fprintf(&sb, " + %d", i)
	}
	sb.WriteString("\n")
	return sb.String()
}

func TestM5F05_ResilientDocAnalysisCacheAndLazyCompletion(t *testing.T) {
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri := "file:///mid_edit.fml"
	srcV1 := strings.Join([]string{
		"let alphaAdd a b = a + b",
		"let alphaScale x = x * 2",
		"let cur = alpha",
		"let callLine = alphaAdd (1, ",
		"",
	}, "\n")

	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": uri, "version": 1, "text": srcV1},
	}))

	// Mid-edit completion on line 2 (`let cur = alpha`) when line 3 has a syntax error.
	items1 := srv.computeCompletion(uri, lspPosition{Line: 2, Character: 15})
	foundAdd, foundScale := false, false
	for _, it := range items1 {
		if it.Label == "alphaAdd" && it.Detail != "" {
			foundAdd = true
		}
		if it.Label == "alphaScale" && it.Detail != "" {
			foundScale = true
		}
		if !strings.HasPrefix(it.Label, "alpha") {
			t.Fatalf("unexpected non-matching completion item %q for prefix \"alpha\"", it.Label)
		}
	}
	if !foundAdd || !foundScale {
		t.Fatalf("expected alphaAdd and alphaScale with types in resilient completion, got %+v", items1)
	}

	// Signature help on incomplete call line 3 (`let callLine = alphaAdd (1, `).
	sig1 := srv.computeSignatureHelp(uri, lspPosition{Line: 3, Character: 28})
	if sig1 == nil || len(sig1.Signatures) == 0 || sig1.ActiveParameter != 1 {
		t.Fatalf("expected signature help with activeParameter=1 on incomplete line, got %+v", sig1)
	}

	// Repeat both calls: must reuse cached resilient fallback without extra misses.
	missesBefore := srv.CacheMisses
	items2 := srv.computeCompletion(uri, lspPosition{Line: 2, Character: 15})
	sig2 := srv.computeSignatureHelp(uri, lspPosition{Line: 3, Character: 28})
	if len(items2) != len(items1) || sig2 == nil || sig2.ActiveParameter != 1 {
		t.Fatalf("cached resilient results mismatch: items=%d/%d sig=%+v", len(items1), len(items2), sig2)
	}
	if srv.CacheMisses != missesBefore {
		t.Fatalf("expected 0 extra cache misses on repeated mid-edit requests, got %d -> %d", missesBefore, srv.CacheMisses)
	}

	// didChange must invalidate resilient fallback cache.
	srcV2 := strings.Join([]string{
		"let alphaRenamed a b = a + b",
		"let cur = alpha",
		"let broken = (",
		"",
	}, "\n")
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": uri, "version": 2},
		"contentChanges": []map[string]any{{"text": srcV2}},
	}))
	itemsV2 := srv.computeCompletion(uri, lspPosition{Line: 1, Character: 15})
	foundRenamed := false
	for _, it := range itemsV2 {
		if it.Label == "alphaRenamed" {
			foundRenamed = true
		}
		if it.Label == "alphaAdd" {
			t.Fatalf("stale alphaAdd survived didChange resilient cache invalidation")
		}
	}
	if !foundRenamed {
		t.Fatalf("expected alphaRenamed after didChange, got %+v", itemsV2)
	}
}

func TestM5F15_SemanticTokensIncrementalUTF16AndRangeAndHover(t *testing.T) {
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri := "file:///sem_utf16.fml"
	src := strings.Join([]string{
		"// comment with emoji 😀",
		"let emoji = \"😀αβ\" + \"ok\"",
		"let multi = \"line1",
		"line2\"",
		"(* nested (* block",
		"   comment *) end *)",
		buildLongLineFML(40),
		"let finalFn a = a + bigSum",
		"",
	}, "\n")

	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": uri, "version": 1, "text": src},
	}))

	fullRaw := srv.collectSemanticTokens(uri)
	if len(fullRaw) < 80 {
		t.Fatalf("expected >=80 semantic tokens, got %d", len(fullRaw))
	}

	// Verify UTF-16 column accuracy on emoji line: `let emoji = "😀αβ" + "ok"`
	// `"😀αβ"` starts at col 12, UTF-16 len = 1(")+2(😀)+1(α)+1(β)+1(") = 6, so `+` is at col 19.
	foundPlusAt19 := false
	for _, rt := range fullRaw {
		if rt.line == 1 && rt.col == 19 && rt.length == 1 && rt.tokType == 8 {
			foundPlusAt19 = true
			break
		}
	}
	if !foundPlusAt19 {
		t.Fatalf("expected '+' operator at UTF-16 col 19 after emoji string on line 1")
	}

	// Verify computeSemanticTokensRange matches exact filtering of full tokens across multiple ranges.
	ranges := []lspRange{
		{Start: lspPosition{Line: 0, Character: 0}, End: lspPosition{Line: 2, Character: 15}},
		{Start: lspPosition{Line: 1, Character: 12}, End: lspPosition{Line: 1, Character: 21}},
		{Start: lspPosition{Line: 4, Character: 0}, End: lspPosition{Line: 7, Character: 30}},
		{Start: lspPosition{Line: 7, Character: 0}, End: lspPosition{Line: 9, Character: 100}},
	}
	for _, rng := range ranges {
		got := srv.computeSemanticTokensRange(uri, rng)
		var expectedRaw []rawSemanticToken
		for _, rt := range fullRaw {
			if rt.line < rng.Start.Line || rt.line > rng.End.Line {
				continue
			}
			if rt.line == rng.Start.Line && rt.col+rt.length <= rng.Start.Character {
				continue
			}
			if rt.line == rng.End.Line && rt.col >= rng.End.Character {
				continue
			}
			expectedRaw = append(expectedRaw, rt)
		}
		want := encodeSemanticTokens(expectedRaw)
		if len(got.Data) != len(want.Data) {
			t.Fatalf("range %+v: semantic tokens len=%d want=%d", rng, len(got.Data), len(want.Data))
		}
		for i := range got.Data {
			if got.Data[i] != want.Data[i] {
				t.Fatalf("range %+v: token data[%d]=%d want=%d", rng, i, got.Data[i], want.Data[i])
			}
		}
	}

	// Verify tokenAtPosition (binary search) and computeHover (O(1) index) on a large document.
	largeURI := "file:///large_hover.fml"
	largeSrc := buildLargeFMLDoc(300)
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": largeURI, "version": 1, "text": largeSrc},
	}))
	// Line 302 is `let fn299 x = x + 299` (3 header lines: 0, 1, 2; fn000 on line 3; fn299 on line 302).
	h := srv.computeHover(largeURI, lspPosition{Line: 302, Character: 5})
	if !strings.Contains(h, "fn299") || !strings.Contains(h, "int -> int") {
		t.Fatalf("expected hover for fn299 : int -> int, got %q", h)
	}
	// End-of-token boundary hover (right after `fn299` at Character: 9) must still resolve fn299.
	hEnd := srv.computeHover(largeURI, lspPosition{Line: 302, Character: 9})
	if !strings.Contains(hEnd, "fn299") {
		t.Fatalf("expected end-of-token hover for fn299, got %q", hEnd)
	}
	// Literal hover (`299` at end of line 302).
	hLit := srv.computeHover(largeURI, lspPosition{Line: 302, Character: 19})
	if !strings.Contains(hLit, "int") {
		t.Fatalf("expected int hover on literal 299, got %q", hLit)
	}
}

func TestM5F05_M5F15_ConcurrentRaceSafety(t *testing.T) {
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri := "file:///race_f05_f15.fml"
	src := buildLargeFMLDoc(40) + "let broken = fn0\n"
	srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": uri, "version": 1, "text": src},
	}))

	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			for i := 0; i < 10; i++ {
				switch (worker + i) % 4 {
				case 0:
					srv.HandleJSONRPC(marshalLSPRequest(t, worker*100+i+1, "textDocument/completion", map[string]any{
						"textDocument": map[string]any{"uri": uri},
						"position":     lspPosition{Line: 43, Character: 16},
					}))
				case 1:
					srv.HandleJSONRPC(marshalLSPRequest(t, worker*100+i+1, "textDocument/semanticTokens/full", map[string]any{
						"textDocument": map[string]any{"uri": uri},
					}))
				case 2:
					srv.HandleJSONRPC(marshalLSPRequest(t, worker*100+i+1, "textDocument/semanticTokens/range", map[string]any{
						"textDocument": map[string]any{"uri": uri},
						"range":        lspRange{Start: lspPosition{Line: 10, Character: 0}, End: lspPosition{Line: 20, Character: 30}},
					}))
				case 3:
					srv.HandleJSONRPC(marshalLSPRequest(t, worker*100+i+1, "textDocument/hover", map[string]any{
						"textDocument": map[string]any{"uri": uri},
						"position":     lspPosition{Line: 35, Character: 5},
					}))
				}
				if worker == 0 && i == 5 {
					srv.HandleJSONRPC(marshalLSPRequest(t, 0, "textDocument/didChange", map[string]any{
						"textDocument":   map[string]any{"uri": uri, "version": 2},
						"contentChanges": []map[string]any{{"text": buildLargeFMLDoc(40) + "let ok = fn010 1\n"}},
					}))
				}
			}
		}(g)
	}
	wg.Wait()
}

func BenchmarkLSPCompletionMidEditResilient(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_resilient.fml"
	src := buildLargeFMLDoc(60) + "let cur = fn05\nlet incomplete = (\n"
	srv.Docs[uri] = src
	pos := lspPosition{Line: 63, Character: 14}
	_ = srv.computeCompletion(uri, pos)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeCompletion(uri, pos)
	}
}

func BenchmarkLSPCompletionPrefixed(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_comp_pref.fml"
	src := buildLargeFMLDoc(60) + "let cur = fn050 1\n"
	srv.Docs[uri] = src
	_ = srv.getDocAnalysis(uri)
	pos := lspPosition{Line: 63, Character: 14}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeCompletion(uri, pos)
	}
}

func BenchmarkLSPSemanticTokensLongLine(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_sem_long.fml"
	srv.Docs[uri] = buildLongLineFML(300)
	_ = srv.getDocAnalysis(uri)
	_ = srv.computeSemanticTokens(uri)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeSemanticTokens(uri)
	}
}

func BenchmarkLSPSemanticTokensRangeViewport(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_sem_range.fml"
	srv.Docs[uri] = buildLargeFMLDoc(500)
	_ = srv.getDocAnalysis(uri)
	rng := lspRange{
		Start: lspPosition{Line: 250, Character: 0},
		End:   lspPosition{Line: 270, Character: 40},
	}
	_ = srv.computeSemanticTokensRange(uri, rng)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeSemanticTokensRange(uri, rng)
	}
}

func BenchmarkLSPHoverLargeDoc(b *testing.B) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///bench_hover_large.fml"
	srv.Docs[uri] = buildLargeFMLDoc(500)
	_ = srv.getDocAnalysis(uri)
	pos := lspPosition{Line: 490, Character: 5}
	_ = srv.computeHover(uri, pos)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeHover(uri, pos)
	}
}

func TestW3F06SemanticTokensAndCompletionCacheInvalidation(t *testing.T) {
	srv := NewLSPServer(&bytes.Buffer{})
	uri := "file:///w3f06_cache.fml"
	src1 := "let alpha = 10\nlet beta = alpha + 1\n"
	srv.Docs[uri] = src1
	srv.Versions = map[string]int{uri: 1}

	toks1 := srv.computeSemanticTokens(uri)
	toks2 := srv.computeSemanticTokens(uri)
	if toks1 != toks2 || len(toks1.Data) == 0 {
		t.Fatalf("expected cached semantic tokens pointer reuse, got %p vs %p (len=%d)", toks1, toks2, len(toks1.Data))
	}

	items1 := srv.computeCompletion(uri, lspPosition{Line: 1, Character: 16})
	foundAlpha := false
	for _, it := range items1 {
		if it.Label == "alpha" && it.Detail == "int" {
			foundAlpha = true
		}
	}
	if !foundAlpha {
		t.Fatalf("expected alpha:int in initial completion, got %+v", items1)
	}

	// Update document text/version -> both semantic token cache and completion index must invalidate.
	srv.Docs[uri] = "let alpha = \"hello\"\nlet gamma = alph\n"
	srv.Versions[uri] = 2
	toks3 := srv.computeSemanticTokens(uri)
	if toks3 == toks1 {
		t.Fatalf("expected semantic token cache invalidation after document edit")
	}
	items2 := srv.computeCompletion(uri, lspPosition{Line: 1, Character: 16})
	foundAlphaStr := false
	for _, it := range items2 {
		if it.Label == "alpha" && it.Detail == "string" {
			foundAlphaStr = true
		}
	}
	if !foundAlphaStr {
		t.Fatalf("expected updated alpha:string completion after edit, got %+v", items2)
	}
}
