package repl

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLSPCompletionRecordModuleOpenAndKeywords(t *testing.T) {
	t.Parallel()
	tmp := t.TempDir()
	depDir := filepath.Join(tmp, "mathdep")
	appDir := filepath.Join(tmp, "app")
	for _, d := range []string{filepath.Join(depDir, "src"), filepath.Join(appDir, "src"), filepath.Join(appDir, "lib")} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(depDir, "fml.toml"), []byte("[package]\nname = \"mathdep\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(depDir, "src", "lib.fml"), []byte("let magicNum = 77\nlet triple x = x * 3\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(depDir, "src", "Trig.fml"), []byte("let tau = 6.28\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(appDir, "fml.toml"), []byte(`
[package]
name = "app"
[build]
src_dirs = ["src", "lib"]
[dependencies]
mathdep = "../mathdep"
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(appDir, "lib", "Helpers.fml"), []byte("let helperAdd a b = a + b\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	var out bytes.Buffer
	srv := NewLSPServer(&out)
	mainPath := filepath.Join(appDir, "src", "main.fml")
	uri := localPathToURI(mainPath)

	// 1. Mid-typing record field dot completion (`user.` on incomplete line).
	srv.Docs[uri] = `type User = { Name: string; Age: int }
type Shape = | Circle of int | Point
module LocalMod =
    let bump x = x + 1
    let seed = 42
let user = { Name = "Alice"; Age = 30 }
let v = user.
`
	items := srv.computeCompletion(uri, lspPosition{Line: 6, Character: 13})
	hasLabelKind := func(list []lspCompletionItem, label string, kind int) bool {
		for _, it := range list {
			if it.Label == label && (kind == 0 || it.Kind == kind) {
				return true
			}
		}
		return false
	}
	if !hasLabelKind(items, "Name", 5) || !hasLabelKind(items, "Age", 5) {
		t.Fatalf("expected record fields Name and Age with Kind 5, got %+v", items)
	}

	// 2. User-defined module dot completion (`LocalMod.`).
	srv.Docs[uri] = `module LocalMod =
    let bump x = x + 1
    let seed = 42
let v = LocalMod.
`
	delete(srv.cache, uri)
	items = srv.computeCompletion(uri, lspPosition{Line: 3, Character: 17})
	if !hasLabelKind(items, "bump", 3) || !hasLabelKind(items, "seed", 6) {
		t.Fatalf("expected LocalMod members bump (fn) and seed (var), got %+v", items)
	}

	// 3. External/project module dot completion via fml.toml (`Helpers.`).
	srv.Docs[uri] = "let v = Helpers.\n"
	delete(srv.cache, uri)
	items = srv.computeCompletion(uri, lspPosition{Line: 0, Character: 16})
	if !hasLabelKind(items, "helperAdd", 3) {
		t.Fatalf("expected external Helpers.helperAdd completion via fml.toml, got %+v", items)
	}

	// 4. `open ` completion lists stdlib, project src_dirs, and fml.toml dependencies.
	srv.Docs[uri] = "open "
	delete(srv.cache, uri)
	items = srv.computeCompletion(uri, lspPosition{Line: 0, Character: 5})
	for _, want := range []string{"List", "Helpers", "mathdep", "mathdep.Trig"} {
		if !hasLabelKind(items, want, 9) {
			t.Fatalf("expected open completion to include %q, got %+v", want, items)
		}
	}

	// 5. General identifier completion includes locals, constructors, types, modules, keywords.
	srv.Docs[uri] = `type Color = | Red | Blue
let myScore = 10
let x = `
	delete(srv.cache, uri)
	items = srv.computeCompletion(uri, lspPosition{Line: 2, Character: 8})
	if !hasLabelKind(items, "myScore", 6) || !hasLabelKind(items, "Red", 20) || !hasLabelKind(items, "Color", 22) || !hasLabelKind(items, "match", 14) {
		t.Fatalf("expected local, constructor, type, and keyword completions, got %d items", len(items))
	}
}

func TestLSPSignatureHelpNestedTupleModuleAndPipe(t *testing.T) {
	t.Parallel()
	tmp := t.TempDir()
	extPath := filepath.Join(tmp, "ExtOps.fml")
	if err := os.WriteFile(extPath, []byte("let mulAdd (a: int) (b: int) (c: int) = a * b + c\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri := localPathToURI(filepath.Join(tmp, "main.fml"))

	// 1. Nested parenthesized call highlights INNER function, not outer, with named AST params.
	srv.Docs[uri] = `let outer (x: int) = x
let inner (rate: int) (count: int) (offset: int) = rate * count + offset
let res = outer (inner 10 20 
`
	sig := srv.computeSignatureHelp(uri, lspPosition{Line: 2, Character: 29})
	if sig == nil || len(sig.Signatures) != 1 {
		t.Fatalf("expected signature help for nested inner call, got %+v", sig)
	}
	if !strings.HasPrefix(sig.Signatures[0].Label, "inner :") {
		t.Fatalf("expected inner signature, got %q", sig.Signatures[0].Label)
	}
	if sig.ActiveParameter != 2 {
		t.Fatalf("expected activeParameter=2, got %d", sig.ActiveParameter)
	}
	if sig.Signatures[0].Parameters[0].Label != "rate: int" || sig.Signatures[0].Parameters[1].Label != "count: int" {
		t.Fatalf("expected named parameter labels, got %+v", sig.Signatures[0].Parameters)
	}

	// 2. Tuple argument comma tracking: `addPair (1, `.
	srv.Docs[uri] = `let addPair (a, b) = a + b
let r = addPair (1, 
`
	delete(srv.cache, uri)
	sig = srv.computeSignatureHelp(uri, lspPosition{Line: 1, Character: 20})
	if sig == nil || sig.ActiveParameter != 1 || len(sig.Signatures[0].Parameters) != 2 {
		t.Fatalf("expected tuple signature help with activeParameter=1 and 2 params, got %+v", sig)
	}

	// 3. Qualified local module function (`Calc.scale 2 `).
	srv.Docs[uri] = `module Calc =
    let scale (k: int) (v: int) = k * v
let r = Calc.scale 2 
`
	delete(srv.cache, uri)
	sig = srv.computeSignatureHelp(uri, lspPosition{Line: 2, Character: 21})
	if sig == nil || !strings.HasPrefix(sig.Signatures[0].Label, "Calc.scale :") || sig.ActiveParameter != 1 {
		t.Fatalf("expected Calc.scale signature help at param 1, got %+v", sig)
	}

	// 4. External file module function (`ExtOps.mulAdd 2 3 `).
	srv.Docs[uri] = "let r = ExtOps.mulAdd 2 3 \n"
	delete(srv.cache, uri)
	sig = srv.computeSignatureHelp(uri, lspPosition{Line: 0, Character: 26})
	if sig == nil || !strings.HasPrefix(sig.Signatures[0].Label, "ExtOps.mulAdd :") || sig.ActiveParameter != 2 {
		t.Fatalf("expected ExtOps.mulAdd signature help at param 2, got %+v", sig)
	}

	// 5. Pipe-right expression (`[1; 2] |> List.map `).
	srv.Docs[uri] = "let r = [1; 2] |> List.map \n"
	delete(srv.cache, uri)
	sig = srv.computeSignatureHelp(uri, lspPosition{Line: 0, Character: 27})
	if sig == nil || !strings.HasPrefix(sig.Signatures[0].Label, "List.map :") {
		t.Fatalf("expected List.map signature help after pipe, got %+v", sig)
	}
}

func TestLSPSemanticTokensCommentsReadonlyRangeAndFallback(t *testing.T) {
	t.Parallel()
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri := "file:///sem_full.fml"
	srv.Docs[uri] = `// line comment
(* block (* nested *)
   comment *)
module Metrics =
    let immutableVal = 10
    let mutable counter = 0
    let add x = immutableVal + x
open Metrics
`
	decode := func(st *lspSemanticTokens) [][5]int {
		var res [][5]int
		curLine, curCol := 0, 0
		for i := 0; i+4 < len(st.Data); i += 5 {
			dLine, dCol := st.Data[i], st.Data[i+1]
			curLine += dLine
			if dLine == 0 {
				curCol += dCol
			} else {
				curCol = dCol
			}
			res = append(res, [5]int{curLine, curCol, st.Data[i+2], st.Data[i+3], st.Data[i+4]})
		}
		return res
	}

	full := srv.computeSemanticTokens(uri)
	toks := decode(full)
	has := func(line, tokType, modMask, modWant int) bool {
		for _, tk := range toks {
			if tk[0] == line && tk[3] == tokType && (tk[4]&modMask) == modWant {
				return true
			}
		}
		return false
	}
	// Comments on lines 0, 1, 2 (tokType=10)
	if !has(0, 10, 0, 0) || !has(1, 10, 0, 0) || !has(2, 10, 0, 0) {
		t.Fatalf("expected comment semantic tokens on lines 0..2, got %+v", toks)
	}
	// Namespace token for Metrics on line 3 and line 7 (tokType=9)
	if !has(3, 9, 1, 1) || !has(7, 9, 0, 0) {
		t.Fatalf("expected namespace semantic token for Metrics (decl on line 3, open on line 7), got %+v", toks)
	}
	// Readonly modifier (bit 1 = 2) on immutableVal (line 4), NOT on mutable counter (line 5)
	if !has(4, 5, 3, 3) {
		t.Fatalf("expected declaration+readonly (mod=3) for immutableVal on line 4, got %+v", toks)
	}
	if !has(5, 5, 3, 1) {
		t.Fatalf("expected declaration without readonly (mod=1) for mutable counter on line 5, got %+v", toks)
	}

	// Range endpoint via JSON-RPC returns only tokens inside lines 4..5.
	req := fmt.Sprintf(`{"jsonrpc":"2.0","id":7,"method":"textDocument/semanticTokens/range","params":{"textDocument":{"uri":%q},"range":{"start":{"line":4,"character":0},"end":{"line":6,"character":0}}}}`, uri)
	srv.HandleJSONRPC([]byte(req))
	rawResp := out.String()
	idx := strings.Index(rawResp, "\r\n\r\n")
	if idx < 0 {
		t.Fatalf("missing LSP frame header in response: %q", rawResp)
	}
	var env struct {
		Result lspSemanticTokens `json:"result"`
	}
	if err := json.Unmarshal([]byte(rawResp[idx+4:]), &env); err != nil {
		t.Fatalf("unmarshal range response failed: %v", err)
	}
	rangeToks := decode(&env.Result)
	if len(rangeToks) == 0 {
		t.Fatalf("expected non-empty range semantic tokens")
	}
	for _, tk := range rangeToks {
		if tk[0] < 4 || tk[0] > 5 {
			t.Fatalf("token outside requested range lines 4..5: %+v", tk)
		}
	}

	// Graceful lexer-only fallback on syntax error keeps highlighting alive.
	badURI := "file:///broken_sem.fml"
	srv.Docs[badURI] = "// still highlighted\nlet x = (1 + \"hi\"\n"
	badSem := srv.computeSemanticTokens(badURI)
	if len(badSem.Data) == 0 || len(badSem.Data)%5 != 0 {
		t.Fatalf("expected lexer fallback semantic tokens on syntax error, got %+v", badSem)
	}
}

func TestLSPWorkspaceSymbolsDiskManifestFuzzyAndContainer(t *testing.T) {
	t.Parallel()
	tmp := t.TempDir()
	wsDir := filepath.Join(tmp, "ws")
	depDir := filepath.Join(tmp, "shared_dep")
	for _, d := range []string{filepath.Join(wsDir, "src"), filepath.Join(depDir, "src")} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(wsDir, "fml.toml"), []byte(`
[package]
name = "ws"
[dependencies]
shared_dep = "../shared_dep"
`), 0o600); err != nil {
		t.Fatal(err)
	}
	// Closed disk file inside workspace src/
	closedFile := filepath.Join(wsDir, "src", "scoring.fml")
	if err := os.WriteFile(closedFile, []byte(`module Scoring =
    type Grade = | Pass | Fail
    let addScore a b = a + b
    let scoreTotal = 100
`), 0o600); err != nil {
		t.Fatal(err)
	}
	// Closed disk file inside fml.toml dependency
	depFile := filepath.Join(depDir, "src", "lib.fml")
	if err := os.WriteFile(depFile, []byte("let sharedScoreHelper x = x + 1\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	var out bytes.Buffer
	srv := NewLSPServer(&out)
	wsURI := localPathToURI(wsDir)
	initReq := fmt.Sprintf(`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"rootUri":%q,"workspaceFolders":[{"uri":%q,"name":"ws"}]}}`, wsURI, wsURI)
	srv.HandleJSONRPC([]byte(initReq))
	if !strings.Contains(out.String(), `"range":true`) || !strings.Contains(out.String(), `"namespace"`) || !strings.Contains(out.String(), `"comment"`) {
		t.Fatalf("expected upgraded initialize capabilities, got:\n%s", out.String())
	}

	// Open one buffer in memory too.
	openURI := localPathToURI(filepath.Join(wsDir, "src", "main.fml"))
	srv.Docs[openURI] = "let score = 50\n"

	// Query "score" finds open doc, closed disk file (with ContainerName="Scoring"), AND fml.toml dependency!
	syms := srv.computeWorkspaceSymbols("score")
	foundNames := make(map[string]lspWorkspaceSymbol)
	for _, s := range syms {
		foundNames[s.Name] = s
	}
	if _, ok := foundNames["score"]; !ok {
		t.Fatalf("expected open doc symbol 'score', got %+v", syms)
	}
	if s, ok := foundNames["addScore"]; !ok || s.ContainerName != "Scoring" || s.Kind != 12 {
		t.Fatalf("expected closed disk symbol addScore in container Scoring, got %+v", foundNames["addScore"])
	}
	if _, ok := foundNames["sharedScoreHelper"]; !ok {
		t.Fatalf("expected dependency symbol sharedScoreHelper from fml.toml, got %+v", syms)
	}
	// Exact match "score" must rank first!
	if len(syms) == 0 || syms[0].Name != "score" {
		t.Fatalf("expected exact match 'score' ranked first, got %+v", syms)
	}

	// Fuzzy subsequence query "aS" matches "addScore" (and exercises diskCache hit!).
	fuzzy := srv.computeWorkspaceSymbols("aS")
	foundFuzzy := false
	for _, s := range fuzzy {
		if s.Name == "addScore" {
			foundFuzzy = true
			break
		}
	}
	if !foundFuzzy {
		t.Fatalf("expected fuzzy subsequence query 'aS' to match 'addScore', got %+v", fuzzy)
	}
}
