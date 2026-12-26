package repl

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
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
