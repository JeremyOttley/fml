package repl

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestREPLSessionAndMetaCommands(t *testing.T) {
	var out bytes.Buffer
	sess := NewSession(&out)

	// 1. Units of measure & persistent let bindings across REPL lines
	if _, err := sess.EvalLine("[<Measure>] type kg"); err != nil {
		t.Fatalf("measure decl failed: %v", err)
	}
	if _, err := sess.EvalLine("[<Measure>] type m"); err != nil {
		t.Fatalf("measure decl failed: %v", err)
	}
	res1, err := sess.EvalLine("let mass = 12.5<kg>")
	if err != nil {
		t.Fatalf("let mass failed: %v", err)
	}
	if !strings.Contains(res1, "val mass : float<kg> = 12.5") {
		t.Fatalf("unexpected res1: %q", res1)
	}

	// 2. :type inspector preserves dimensional analysis
	tyOut, err := sess.EvalLine(":type mass * 4.0<m>")
	if err != nil {
		t.Fatalf(":type failed: %v", err)
	}
	if !strings.Contains(tyOut, "float<") {
		t.Fatalf("expected dimensional type from :type, got %q", tyOut)
	}

	// 3. :ir disassembler
	irOut, err := sess.EvalLine(":ir 10 + 32")
	if err != nil {
		t.Fatalf(":ir failed: %v", err)
	}
	if !strings.Contains(irOut, "IRPrim") || !strings.Contains(irOut, "IRConst") {
		t.Fatalf("expected IRPrim and IRConst in :ir output, got:\n%s", irOut)
	}

	// 4. :quote meta-command
	qOut, err := sess.EvalLine(":quote 1 + 2")
	if err != nil {
		t.Fatalf(":quote failed: %v", err)
	}
	if !strings.Contains(qOut, "val it : Expr = QInfix") {
		t.Fatalf("expected Expr ADT from :quote, got %q", qOut)
	}

	// 5. :fmt meta-command & FormatSource via Wadler layout engine
	fmtOut, err := sess.EvalLine(":fmt let add x y = x + y")
	if err != nil {
		t.Fatalf(":fmt failed: %v", err)
	}
	if !strings.Contains(fmtOut, "let add x y = x + y") {
		t.Fatalf("unexpected :fmt output: %q", fmtOut)
	}
}

func TestCheckFileAndInteractiveLoop(t *testing.T) {
	tmpDir := t.TempDir()
	path := filepath.Join(tmpDir, "sample.fml")
	src := `
let double x = x * 2
let ans = double 21
ans
`
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	summary, err := CheckFile(path)
	if err != nil {
		t.Fatalf("CheckFile failed: %v", err)
	}
	if !strings.Contains(summary, "val double : (int -> int)") || !strings.Contains(summary, "val ans : int") {
		t.Fatalf("unexpected CheckFile summary:\n%s", summary)
	}

	in := strings.NewReader("let a = 20\na + 22\n:quit\n")
	var out bytes.Buffer
	if err := RunInteractive(in, &out); err != nil {
		t.Fatalf("RunInteractive failed: %v", err)
	}
	if !strings.Contains(out.String(), "val it : int = 42") {
		t.Fatalf("expected REPL output 'val it : int = 42', got:\n%s", out.String())
	}
}

func TestLSPHoverAndDiagnosticsLifecycle(t *testing.T) {
	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///test.fml","text":"[<Measure>] type kg\nlet mass = 15.0<kg>\nmass\n"}}}`,
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///test.fml"},"position":{"line":1,"character":5}}}`,
		`{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///test.fml"},"contentChanges":[{"text":"let bad = 10 + \"str\"\n"}]}}`,
		`{"jsonrpc":"2.0","id":3,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	if !strings.Contains(resp, `"hoverProvider":true`) {
		t.Fatalf("expected hoverProvider capability in initialize response, got:\n%s", resp)
	}
	if !strings.Contains(resp, "val mass : float<kg>") {
		t.Fatalf("expected hover response with 'val mass : float<kg>', got:\n%s", resp)
	}
	if !strings.Contains(resp, `"method":"textDocument/publishDiagnostics"`) || !strings.Contains(resp, "type mismatch") {
		t.Fatalf("expected publishDiagnostics notification with type mismatch, got:\n%s", resp)
	}
}

func TestLSPDefinitionAndDocumentSymbols(t *testing.T) {
	doc := "type Shape = | Circle of float | Point\nlet computeArea x = x * 2\nlet res = computeArea 21\n"
	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///nav.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///nav.fml"},"position":{"line":2,"character":12}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"textDocument/documentSymbol","params":{"textDocument":{"uri":"file:///nav.fml"}}}`,
		`{"jsonrpc":"2.0","id":4,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	if !strings.Contains(resp, `"definitionProvider":true`) || !strings.Contains(resp, `"documentSymbolProvider":true`) {
		t.Fatalf("expected definitionProvider and documentSymbolProvider in capabilities, got:\n%s", resp)
	}
	// computeArea is declared on line 1 (0-indexed), starting at character 4 ("let computeArea")
	if !strings.Contains(resp, `"uri":"file:///nav.fml","range":{"start":{"line":1,"character":4}`) {
		t.Fatalf("expected go-to-definition location pointing to line 1 character 4, got:\n%s", resp)
	}
	if !strings.Contains(resp, `"name":"Shape"`) || !strings.Contains(resp, `"name":"computeArea"`) || !strings.Contains(resp, `"name":"res"`) {
		t.Fatalf("expected documentSymbol response containing Shape, computeArea, and res, got:\n%s", resp)
	}
}

func TestLSPCompletionAndReferences(t *testing.T) {
	doc := "let factor = 10\nlet a = factor * 2\nlet b = factor + 5\nlet root = Math.sq\n"
	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///comp.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///comp.fml"},"position":{"line":3,"character":18}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"textDocument/references","params":{"textDocument":{"uri":"file:///comp.fml"},"position":{"line":1,"character":9}}}`,
		`{"jsonrpc":"2.0","id":4,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	if !strings.Contains(resp, `"referencesProvider":true`) || !strings.Contains(resp, `"completionProvider"`) {
		t.Fatalf("expected referencesProvider and completionProvider in capabilities, got:\n%s", resp)
	}
	if !strings.Contains(resp, `"label":"sqrt"`) || !strings.Contains(resp, `(float -> float)`) {
		t.Fatalf("expected Math.sq dot-completion to suggest sqrt : (float -> float), got:\n%s", resp)
	}
	// factor appears on lines 0, 1, and 2
	if !strings.Contains(resp, `"start":{"line":0,"character":4}`) ||
		!strings.Contains(resp, `"start":{"line":1,"character":8}`) ||
		!strings.Contains(resp, `"start":{"line":2,"character":8}`) {
		t.Fatalf("expected references response to include all 3 occurrences of factor, got:\n%s", resp)
	}
}

func TestLSPRenameAndFormatting(t *testing.T) {
	doc := "let   oldVal   =   10 + 20\nlet res = oldVal * 2\n"
	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///refactor.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{"textDocument":{"uri":"file:///refactor.fml"},"position":{"line":1,"character":11},"newName":"newVal"}}`,
		`{"jsonrpc":"2.0","id":3,"method":"textDocument/formatting","params":{"textDocument":{"uri":"file:///refactor.fml"}}}`,
		`{"jsonrpc":"2.0","id":4,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	if !strings.Contains(resp, `"renameProvider":true`) || !strings.Contains(resp, `"documentFormattingProvider":true`) {
		t.Fatalf("expected renameProvider and documentFormattingProvider in capabilities, got:\n%s", resp)
	}
	// Verify rename produces WorkspaceEdit replacing both occurrences of oldVal with newVal
	if !strings.Contains(resp, `"newText":"newVal"`) ||
		!strings.Contains(resp, `"start":{"line":0,"character":6}`) ||
		!strings.Contains(resp, `"start":{"line":1,"character":10}`) {
		t.Fatalf("expected rename WorkspaceEdit for both occurrences of oldVal, got:\n%s", resp)
	}
	// Verify formatting normalizes extra spaces via Wadler layout engine
	if !strings.Contains(resp, `let oldVal = 10 + 20\nlet res = oldVal * 2\n`) {
		t.Fatalf("expected formatted document text in textDocument/formatting response, got:\n%s", resp)
	}
}

func TestLSPSignatureHelpAndExhaustivenessCodeAction(t *testing.T) {
	doc := strings.Join([]string{
		"type Shape = Circle of int | Rect of int * int | Point",
		"let add3 (x: int) (y: int) (z: int) = x + y + z",
		"let call = add3 10 20 ",
		"let area s =",
		"    match s with",
		"    | Circle r -> r * r",
	}, "\n") + "\n"

	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///actions.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/signatureHelp","params":{"textDocument":{"uri":"file:///actions.fml"},"position":{"line":2,"character":22}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///actions.fml"},"range":{"start":{"line":4,"character":4},"end":{"line":5,"character":20}}}}`,
		`{"jsonrpc":"2.0","id":4,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	if !strings.Contains(resp, `"signatureHelpProvider"`) || !strings.Contains(resp, `"codeActionProvider":true`) {
		t.Fatalf("expected signatureHelpProvider and codeActionProvider in capabilities, got:\n%s", resp)
	}
	// On line 2 ("let call = add3 10 20 "), 2 arguments are already provided so activeParameter is 2 (the 3rd parameter)
	if !strings.Contains(resp, `"label":"add3 : (int -> (int -> (int -> int)))"`) || !strings.Contains(resp, `"activeParameter":2`) {
		t.Fatalf("expected signatureHelp for add3 with activeParameter 2, got:\n%s", resp)
	}
	// Exhaustiveness quick-fix should synthesize missing Point and Rect _ arms
	if !strings.Contains(resp, `"title":"Add missing match case(s): Point, Rect _"`) ||
		!strings.Contains(resp, `| Point -> 0\n    | Rect _ -> 0\n`) {
		t.Fatalf("expected quickfix codeAction adding Point and Rect _ match cases, got:\n%s", resp)
	}
}

func TestLSPInlayHints(t *testing.T) {
	doc := strings.Join([]string{
		"[<Measure>] type m",
		"[<Measure>] type s",
		"let dist = 100.0<m>",
		"let time = 10.0<s>",
		"let velocity = dist / time",
		"let scale factor = velocity * factor",
		"let mapped = List.map (fn x -> x + 1) [1; 2; 3]",
	}, "\n") + "\n"

	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///hints.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/inlayHint","params":{"textDocument":{"uri":"file:///hints.fml"},"range":{"start":{"line":0,"character":0},"end":{"line":10,"character":0}}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	expected := []string{
		`"inlayHintProvider":true`,
		`"label":": float<m>"`,
		`"label":": float<s>"`,
		`"label":": float<m*s^-1>"`,
		`"label":": float"`,
		`"label":": int list"`,
		`"label":": int"`,
	}
	for _, exp := range expected {
		if !strings.Contains(resp, exp) {
			t.Fatalf("expected %s in inlayHint response, got:\n%s", exp, resp)
		}
	}
}

func TestLSPSemanticTokensAndWorkspaceSymbols(t *testing.T) {
	doc1 := strings.Join([]string{
		"type Status = Ready | Busy of int",
		"let computeScore x = x + 42",
	}, "\n") + "\n"
	doc2 := "let globalMetric = 100\n"

	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///mod1.fml","text":%q}}}`, doc1),
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///mod2.fml","text":%q}}}`, doc2),
		`{"jsonrpc":"2.0","id":2,"method":"workspace/symbol","params":{"query":"score"}}`,
		`{"jsonrpc":"2.0","id":3,"method":"textDocument/semanticTokens/full","params":{"textDocument":{"uri":"file:///mod1.fml"}}}`,
		`{"jsonrpc":"2.0","id":4,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	expected := []string{
		`"workspaceSymbolProvider":true`,
		`"semanticTokensProvider"`,
		`"name":"computeScore"`,
		`"uri":"file:///mod1.fml"`,
		`"data":[0,0,4,0,0,0,5,6,1,0`,
	}
	for _, exp := range expected {
		if !strings.Contains(resp, exp) {
			t.Fatalf("expected %s in workspace/symbol or semanticTokens response, got:\n%s", exp, resp)
		}
	}
}

func TestFormatFullSyntaxRoundTrip(t *testing.T) {
	src := strings.Join([]string{
		"[<Measure>] type m",
		"[<Measure>] type s",
		"type Point = { X: int; Y: int }",
		"type Shape = Circle of int | Box of int * int | Origin",
		"let speed = 20.0<m> / 4.0<s>",
		"let area s =",
		"    match s with",
		"    | Circle r when r > 0 -> r * r",
		"    | Box (w, h) -> w * h",
		"    | _ -> 0",
		"let optVal =",
		"    option {",
		"        let! a = Some 10",
		"        let! b = Some 20",
		"        return a + b",
		"    }",
		"let arr = [| 1; 2; 3 |]",
		"let quoted = <@ 1 + 2 @>",
		"let total =",
		"    let mutable acc = 0",
		"    for i = 1 to 3 do",
		"        acc <- acc + i",
		"    acc + area (Box (3, 4)) + Array.length arr",
		"total",
	}, "\n") + "\n"

	formatted1, err := FormatSource([]byte(src), 80)
	if err != nil {
		t.Fatalf("FormatSource first pass failed: %v", err)
	}
	formatted2, err := FormatSource([]byte(formatted1), 80)
	if err != nil {
		t.Fatalf("FormatSource second pass failed: %v\nformatted1:\n%s", err, formatted1)
	}
	if formatted1 != formatted2 {
		t.Fatalf("FormatSource is not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", formatted1, formatted2)
	}

	var outOrig, outFmt bytes.Buffer
	sessOrig := NewSession(&outOrig)
	resOrig, err := sessOrig.EvalLine(src)
	if err != nil {
		t.Fatalf("EvalLine on original failed: %v", err)
	}
	sessFmt := NewSession(&outFmt)
	resFmt, err := sessFmt.EvalLine(formatted1)
	if err != nil {
		t.Fatalf("EvalLine on formatted failed: %v\nformatted:\n%s", err, formatted1)
	}
	if resOrig != resFmt || !strings.Contains(resFmt, "val it : int = 21") {
		t.Fatalf("expected identical evaluation with 'val it : int = 21', got orig:\n%s\nfmt:\n%s\nformatted:\n%s", resOrig, resFmt, formatted1)
	}
}

func TestLSPCodeLensAndFoldingRanges(t *testing.T) {
	doc := strings.Join([]string{
		"let classify n =",
		"    match n with",
		"    | 0 -> \"zero\"",
		"    | _ -> \"non-zero\"",
		"let test_classify () = classify 0",
		"let bench_classify () = classify 42",
	}, "\n") + "\n"

	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///lens.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/codeLens","params":{"textDocument":{"uri":"file:///lens.fml"}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"textDocument/foldingRange","params":{"textDocument":{"uri":"file:///lens.fml"}}}`,
		`{"jsonrpc":"2.0","id":4,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	expected := []string{
		`"foldingRangeProvider":true`,
		`"codeLensProvider"`,
		`"title":"val classify : (int -> string)"`,
		`"title":"Run test"`,
		`"command":"fml.runTest"`,
		`"title":"Run benchmark"`,
		`"command":"fml.runBench"`,
		`"startLine":0,"endLine":3,"kind":"region"`,
		`"startLine":1,"endLine":3,"kind":"region"`,
	}
	for _, exp := range expected {
		if !strings.Contains(resp, exp) {
			t.Fatalf("expected %s in codeLens or foldingRange response, got:\n%s", exp, resp)
		}
	}
}

func TestLSPCallHierarchy(t *testing.T) {
	doc := strings.Join([]string{
		"let sanitize x = x + 1",
		"let validate x = x * 2",
		"let compute x = (sanitize x) + (validate x)",
		"let runPipeline n = compute (compute n)",
	}, "\n") + "\n"

	computeItemJSON := `{"name":"compute","kind":12,"uri":"file:///calls.fml","range":{"start":{"line":2,"character":4},"end":{"line":2,"character":43}},"selectionRange":{"start":{"line":2,"character":4},"end":{"line":2,"character":11}}}`

	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///calls.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/prepareCallHierarchy","params":{"textDocument":{"uri":"file:///calls.fml"},"position":{"line":2,"character":6}}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","id":3,"method":"callHierarchy/incomingCalls","params":{"item":%s}}`, computeItemJSON),
		fmt.Sprintf(`{"jsonrpc":"2.0","id":4,"method":"callHierarchy/outgoingCalls","params":{"item":%s}}`, computeItemJSON),
		`{"jsonrpc":"2.0","id":5,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	expected := []string{
		`"callHierarchyProvider":true`,
		`"name":"compute","kind":12,"detail":"(int -> int)"`,
		`"from":{"name":"runPipeline","kind":12`,
		`"to":{"name":"sanitize","kind":12`,
		`"to":{"name":"validate","kind":12`,
	}
	for _, exp := range expected {
		if !strings.Contains(resp, exp) {
			t.Fatalf("expected %s in callHierarchy response, got:\n%s", exp, resp)
		}
	}
}

func TestLSPTypeAnnotationAndUnusedBindingCodeActions(t *testing.T) {
	doc := strings.Join([]string{
		"let scale factor x = (factor * x) % 100",
		"let base = 42",
		"let unusedTemp = scale 2 base",
	}, "\n") + "\n"

	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///refactor.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///refactor.fml"},"range":{"start":{"line":0,"character":0},"end":{"line":2,"character":30}}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	expected := []string{
		`"title":"Add explicit type annotations to 'scale'"`,
		`"kind":"refactor.rewrite"`,
		`"newText":"(factor: int)"`,
		`"newText":"(x: int)"`,
		`"title":"Add explicit type annotation ': int' to 'base'"`,
		`"newText":": int"`,
		`"title":"Prefix unused binding 'unusedTemp' with '_'"`,
		`"newText":"_unusedTemp"`,
	}
	for _, exp := range expected {
		if !strings.Contains(resp, exp) {
			t.Fatalf("expected %s in codeAction response, got:\n%s", exp, resp)
		}
	}
}

func TestLSPDocumentHighlightSelectionRangeAndExtractAction(t *testing.T) {
	doc := strings.Join([]string{
		"let mutable counter = 10",
		"let bump = counter <- counter + 1",
		"let total = (counter * 2) + 5",
	}, "\n") + "\n"

	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///nav.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/documentHighlight","params":{"textDocument":{"uri":"file:///nav.fml"},"position":{"line":0,"character":14}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"textDocument/selectionRange","params":{"textDocument":{"uri":"file:///nav.fml"},"positions":[{"line":2,"character":15}]}}`,
		`{"jsonrpc":"2.0","id":4,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///nav.fml"},"range":{"start":{"line":2,"character":12},"end":{"line":2,"character":25}}}}`,
		`{"jsonrpc":"2.0","id":5,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	expected := []string{
		`"documentHighlightProvider":true`,
		`"selectionRangeProvider":true`,
		`{"range":{"start":{"line":0,"character":12},"end":{"line":0,"character":19}},"kind":3}`,
		`{"range":{"start":{"line":1,"character":11},"end":{"line":1,"character":18}},"kind":3}`,
		`{"range":{"start":{"line":1,"character":22},"end":{"line":1,"character":29}},"kind":2}`,
		`{"range":{"start":{"line":2,"character":13},"end":{"line":2,"character":20}},"kind":2}`,
		`"parent":{"range":{"start":{"line":2,"character":13},"end":{"line":2,"character":24}}`,
		`"title":"Extract expression to 'extracted'"`,
		`"kind":"refactor.extract"`,
		`"newText":"let extracted = (counter * 2)\n"`,
		`"newText":"extracted"`,
	}
	for _, exp := range expected {
		if !strings.Contains(resp, exp) {
			t.Fatalf("expected %s in LSP response, got:\n%s", exp, resp)
		}
	}
}

func TestLSPInlineVariableIfToMatchAndDocumentLinks(t *testing.T) {
	doc := strings.Join([]string{
		"open Utils",
		"let cfgPath = \"./config.fml\"",
		"let step = 10 + 5",
		"let res = if step > 10 then step * 2 else 0",
		"let back = match step > 5 with | true -> 1 | false -> 2",
	}, "\n") + "\n"

	requests := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
		fmt.Sprintf(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///app/main.fml","text":%q}}}`, doc),
		`{"jsonrpc":"2.0","id":2,"method":"textDocument/documentLink","params":{"textDocument":{"uri":"file:///app/main.fml"}}}`,
		`{"jsonrpc":"2.0","id":3,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///app/main.fml"},"range":{"start":{"line":2,"character":0},"end":{"line":4,"character":55}}}}`,
		`{"jsonrpc":"2.0","id":4,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := RunLSP(strings.NewReader(requests), &out); err != nil {
		t.Fatalf("RunLSP failed: %v", err)
	}

	resp := out.String()
	expected := []string{
		`"documentLinkProvider":{"resolveProvider":false}`,
		`"target":"file:///app/utils.fml","tooltip":"Open module Utils"`,
		`"target":"file:///app/config.fml","tooltip":"Open ./config.fml"`,
		`"title":"Inline variable 'step'"`,
		`"kind":"refactor.inline"`,
		`"newText":"(10 + 5)"`,
		`"title":"Convert 'if/else' to 'match'"`,
		`"newText":"match step > 10 with | true -> step * 2 | false -> 0"`,
		`"title":"Convert 'match' to 'if/else'"`,
		`"newText":"if step > 5 then 1 else 2"`,
	}
	for _, exp := range expected {
		if !strings.Contains(resp, exp) {
			t.Fatalf("expected %s in LSP response, got:\n%s", exp, resp)
		}
	}
}

func TestFormatAndQuoteFnLambda(t *testing.T) {
	formatted, err := FormatSource([]byte("let xs = List.map (fn x -> x + 1) [1; 2; 3]\n"), 80)
	if err != nil {
		t.Fatalf("FormatSource failed: %v", err)
	}
	if !strings.Contains(formatted, "fn x ->") {
		t.Fatalf("expected formatted output to use 'fn x ->', got:\n%s", formatted)
	}
	formatted2, err := FormatSource([]byte(formatted), 80)
	if err != nil {
		t.Fatalf("FormatSource second pass failed: %v", err)
	}
	if formatted != formatted2 {
		t.Fatalf("FormatSource not idempotent:\n%s\n---\n%s", formatted, formatted2)
	}

	var buf bytes.Buffer
	sess := NewSession(&buf)
	qOut, err := sess.EvalLine("Quote.toString <@ fn x -> x + 1 @>")
	if err != nil {
		t.Fatalf("Quote.toString failed: %v", err)
	}
	if !strings.Contains(qOut, "(fn x -> (x + 1))") {
		t.Fatalf("expected quoted lambda to format with 'fn', got: %q", qOut)
	}
	fnOut, err := sess.EvalLine("fn x -> x + 1")
	if err != nil {
		t.Fatalf("lambda eval failed: %v", err)
	}
	if !strings.Contains(fnOut, "<fn>") {
		t.Fatalf("expected closure display '<fn>', got: %q", fnOut)
	}
}

func TestFormatAndLSPModuleSignatures(t *testing.T) {
	src := `module type COUNTER = sig
    type t
    val create : unit -> t
    val read : t -> int
end
module Counter : COUNTER =
    type t = { count: int }
    let create () = { count = 0 }
    let read c = c.count
`
	formatted, err := FormatSource([]byte(src), 80)
	if err != nil {
		t.Fatalf("FormatSource failed: %v", err)
	}
	if !strings.Contains(formatted, "module type COUNTER = sig") || !strings.Contains(formatted, "module Counter : COUNTER =") {
		t.Fatalf("expected formatted module signature and constrained module, got:\n%s", formatted)
	}
	formatted2, err := FormatSource([]byte(formatted), 80)
	if err != nil {
		t.Fatalf("FormatSource second pass failed: %v", err)
	}
	if formatted != formatted2 {
		t.Fatalf("FormatSource not idempotent for module signatures:\n%s\n---\n%s", formatted, formatted2)
	}

	var lspBuf bytes.Buffer
	srv := NewLSPServer(&lspBuf)
	uri := "file:///sig_test.fml"
	srv.Docs[uri] = src
	syms := srv.computeDocumentSymbols(uri)
	var foundSig, foundMod bool
	for _, sym := range syms {
		if sym.Name == "COUNTER" && sym.Kind == 11 {
			foundSig = true
		}
		if sym.Name == "Counter" && sym.Kind == 2 {
			foundMod = true
		}
	}
	if !foundSig || !foundMod {
		t.Fatalf("expected COUNTER (Interface=11) and Counter (Module=2) in LSP symbols, got: %+v", syms)
	}
}

func TestFormatPhase2AndTechDebtSyntax(t *testing.T) {
	// 1. Executable program exercising exceptions, try/with, try/finally, raise,
	// interpolated strings with format specs and escaped braces, as/& patterns,
	// mutable records, record copy-with, active patterns, functors, and attributes.
	src := `exception NotFound of string
exception Empty

[<CLIMutable>]
type State = { mutable count: int; tag: string }

let (|Even|Odd|) n = if n % 2 == 0 then Even else Odd

let safeLookup key =
    try
        if key == "" then raise Empty else raise (NotFound key)
    with
    | Empty -> "empty"
    | NotFound msg -> $"missing:{msg}"

let withCleanup () =
    let s = { count = 1; tag = "ok" }
    try
        s.count <- s.count + 4
        let s2 = { s with count = 99 }
        s.count + s2.count
    finally
        s.count <- s.count + 1

let patDemo xs pair =
    let a =
        match xs with
        | (h :: _) as all -> h + List.length all
        | [] -> 0
    let b =
        match pair with
        | (x, _) & (_, y) -> x + y
    a + b

let fmtDemo name pi = $"hi {name}, pi={pi:.2f}, braces={{ok}}"

module type ORD = sig
    type t
    val cmp : t -> t -> int
end

module type EQ = sig
    type item
    val wrap : int -> item
    val eq : item -> item -> bool
end

module IntOrd =
    type t = int
    let cmp a b = a - b

module MakeEq (O: ORD) : EQ =
    type item = O.t
    let wrap x = x
    let eq a b = (O.cmp a b) == 0

module IntEq = MakeEq(IntOrd)

(safeLookup "k", withCleanup (), patDemo [10; 20] (3, 4), fmtDemo "fml" 3.14159, IntEq.eq (IntEq.wrap 7) (IntEq.wrap 7))
`
	fmt1, err := FormatSource([]byte(src), 80)
	if err != nil {
		t.Fatalf("FormatSource pass 1 failed: %v", err)
	}
	for _, want := range []string{
		"exception NotFound of string",
		"exception Empty",
		"[<CLIMutable>]",
		"type State = { mutable count: int; tag: string }",
		"let (|Even|Odd|) n =",
		"try",
		"raise (NotFound key)",
		"finally",
		"{ s with count = 99 }",
		"(h :: _) as all",
		"(x, _) & (_, y)",
		`$"hi {name}, pi={pi:.2f}, braces={{ok}}"`,
		"module MakeEq (O: ORD) : EQ =",
		"module IntEq = MakeEq(IntOrd)",
	} {
		if !strings.Contains(fmt1, want) {
			t.Fatalf("formatted output missing %q:\n%s", want, fmt1)
		}
	}
	fmt2, err := FormatSource([]byte(fmt1), 80)
	if err != nil {
		t.Fatalf("FormatSource pass 2 failed: %v\nfmt1:\n%s", err, fmt1)
	}
	if fmt1 != fmt2 {
		t.Fatalf("FormatSource not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", fmt1, fmt2)
	}

	// Verify semantic equivalence before and after formatting
	var bufOrig, bufFmt bytes.Buffer
	resOrig, err := NewSession(&bufOrig).EvalLine(src)
	if err != nil {
		t.Fatalf("EvalLine original failed: %v", err)
	}
	resFmt, err := NewSession(&bufFmt).EvalLine(fmt1)
	if err != nil {
		t.Fatalf("EvalLine formatted failed: %v\nformatted:\n%s", err, fmt1)
	}
	if resOrig != resFmt {
		t.Fatalf("semantics changed after formatting:\norig: %s\nfmt:  %s", resOrig, resFmt)
	}

	// 2. Syntax-only roundtrip for namespace, type-test patterns, and OO declarations
	syntaxSrc := `namespace Demo.App

type IPrintable =
    abstract member Print : unit -> unit

type Greeter(name: string) =
    member this.Greet () = name

let catcher e =
    match e with
    | :? System.Exception -> "exn"
    | _ -> "other"
`
	sFmt1, err := FormatSource([]byte(syntaxSrc), 80)
	if err != nil {
		t.Fatalf("FormatSource syntaxSrc pass 1 failed: %v", err)
	}
	sFmt2, err := FormatSource([]byte(sFmt1), 80)
	if err != nil {
		t.Fatalf("FormatSource syntaxSrc pass 2 failed: %v\nsFmt1:\n%s", err, sFmt1)
	}
	if sFmt1 != sFmt2 {
		t.Fatalf("FormatSource syntaxSrc not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", sFmt1, sFmt2)
	}

	// 3. Every example file in examples/ must format cleanly and idempotently
	matches, err := filepath.Glob(filepath.Join("..", "..", "examples", "*.fml"))
	if err != nil {
		t.Fatalf("glob examples failed: %v", err)
	}
	if len(matches) == 0 {
		t.Fatalf("expected at least one example .fml file")
	}
	for _, path := range matches {
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read %s: %v", path, err)
		}
		f1, err := FormatSource(raw, 80)
		if err != nil {
			t.Fatalf("FormatSource(%s) pass 1 failed: %v", path, err)
		}
		f2, err := FormatSource([]byte(f1), 80)
		if err != nil {
			t.Fatalf("FormatSource(%s) pass 2 failed: %v\n--- f1 ---\n%s", path, err, f1)
		}
		if f1 != f2 {
			t.Fatalf("FormatSource(%s) not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", path, f1, f2)
		}
	}
}

func TestRefutableLetWarningsSurfacedInCheckREPLAndLSP(t *testing.T) {
	// 1. CheckFile includes refutable let warning with line/col
	tmpFile := filepath.Join(t.TempDir(), "warn.fml")
	if err := os.WriteFile(tmpFile, []byte("let a = 1\nlet Some x = Some 10\nx\n"), 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	summary, err := CheckFile(tmpFile)
	if err != nil {
		t.Fatalf("CheckFile failed: %v", err)
	}
	if !strings.Contains(summary, "warning: refutable pattern in let binding") || !strings.Contains(summary, "line 2, col 5") {
		t.Fatalf("expected CheckFile summary to include refutable let warning at line 2 col 5, got:\n%s", summary)
	}

	// 2. REPL Session prints warning once on the triggering line, not repeated on subsequent lines
	var replOut bytes.Buffer
	sess := NewSession(&replOut)
	if _, err := sess.EvalLine("let Some x = Some 42"); err != nil {
		t.Fatalf("EvalLine failed: %v", err)
	}
	if !strings.Contains(replOut.String(), "warning: refutable pattern in let binding") {
		t.Fatalf("expected REPL stdout to contain refutable warning, got %q", replOut.String())
	}
	if len(sess.LastWarnings) != 1 {
		t.Fatalf("expected 1 LastWarning, got %d", len(sess.LastWarnings))
	}
	replOut.Reset()
	if _, err := sess.EvalLine("x + 1"); err != nil {
		t.Fatalf("EvalLine follow-up failed: %v", err)
	}
	if replOut.Len() != 0 || len(sess.LastWarnings) != 0 {
		t.Fatalf("expected no repeated warning on follow-up line, got stdout=%q warnings=%v", replOut.String(), sess.LastWarnings)
	}

	// 3. LSP publishes Severity=2 Warning diagnostic at exact 0-based line/col
	var lspBuf bytes.Buffer
	srv := NewLSPServer(&lspBuf)
	srv.analyzeAndPublishDiagnostics("file:///warn.fml", "let a = 1\nlet [x] = [1]\nx\n")
	lspPayload := lspBuf.String()
	if !strings.Contains(lspPayload, `"severity":2`) ||
		!strings.Contains(lspPayload, "warning: refutable pattern in let binding") ||
		!strings.Contains(lspPayload, `"line":1,"character":4`) {
		t.Fatalf("expected LSP warning diagnostic (severity 2) at line 1 char 4, got:\n%s", lspPayload)
	}
}

func TestFormatP1SyntaxRoundTrip(t *testing.T) {
	src := `namespace Demo.Fmt

let bump (?step: int) x =
    match step with
    | Some s -> x + s
    | None -> x + 1

let greet ?name =
    match name with
    | Some n -> n
    | None -> "world"

type IRender =
    abstract member Render : int -> string

type Acc(init: int) =
    val mutable count : int
    member _.Init = init
    member this.Add n = this.count <- this.count + n

type System.Int32 with
    member this.IsEven = this % 2 == 0
`
	f1, err := FormatSource([]byte(src), 80)
	if err != nil {
		t.Fatalf("FormatSource pass 1 failed: %v", err)
	}
	f2, err := FormatSource([]byte(f1), 80)
	if err != nil {
		t.Fatalf("FormatSource pass 2 failed: %v\n--- f1 ---\n%s", err, f1)
	}
	if f1 != f2 {
		t.Fatalf("FormatSource not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", f1, f2)
	}
	for _, want := range []string{"(?step: int)", "?name", "member _.Init", "member this.Add"} {
		if !strings.Contains(f1, want) {
			t.Fatalf("expected formatted output to preserve %q, got:\n%s", want, f1)
		}
	}
}

func TestLSPPhase1To4AndP1Parity(t *testing.T) {
	src := `namespace Demo.LSP

type UserID = int

exception NotFound of string

module type SHOW = sig
    type t
    val show : t -> string
end

module IntShow = struct
    type t = int
    let show x = $"{x}"
end

module MakeFormatter = functor (S: SHOW) -> struct
    let formatItem x = S.show x
end

type IRender =
    abstract member Render : int -> string

type Counter(init: int) =
    val mutable count : int
    member this.Add n = this.count <- this.count + n
    member this.Read () = init + this.count

type System.Int32 with
    member this.IsEven = this % 2 == 0

let helper n = n + 1

let fmtHelper n = $"val={helper n:00}"

let useFeatures (?step: int) (id: UserID) =
    let s = fmtHelper id
    let obj = { new IRender with
    member _.Render n = $"n={n}"
    }
    let handled =
        try
            if id == 0 then raise (NotFound s) else obj.Render id
        with
        | NotFound msg -> msg
        | _ -> "other"
    let cleaned =
        try
            handled
        finally
            ()
    cleaned
`
	uri := "file:///p2_lsp_parity.fml"
	if _, err := FormatSource([]byte(src), 80); err != nil {
		t.Fatalf("test fixture failed to parse/format: %v", err)
	}
	srv := NewLSPServer(&bytes.Buffer{})
	srv.Docs[uri] = src

	// 1. Document symbols cover namespace, type alias, exception, sig, functor, interface, class, type ext.
	syms := srv.computeDocumentSymbols(uri)
	symKinds := make(map[string]int, len(syms))
	for _, sym := range syms {
		symKinds[sym.Name] = sym.Kind
	}
	wantSyms := map[string]int{
		"Demo.LSP":      3,  // Namespace
		"UserID":        23, // Struct (type alias)
		"NotFound":      22, // EnumMember (exception)
		"SHOW":          11, // Interface (sig)
		"MakeFormatter": 2,  // Module (functor)
		"IRender":       11, // Interface
		"Counter":       5,  // Class
		"System.Int32":  5,  // Class (type extension)
	}
	for name, wantKind := range wantSyms {
		gotKind, ok := symKinds[name]
		if !ok {
			t.Fatalf("expected document symbol %q in %v", name, symKinds)
		}
		if gotKind != wantKind {
			t.Fatalf("document symbol %q: got kind %d, want %d", name, gotKind, wantKind)
		}
	}

	// 2. Go-to-definition resolves exception, type alias, and interface references via isDeclarationNode.
	lines := strings.Split(src, "\n")
	findPos := func(needle string, occurrence int) lspPosition {
		seen := 0
		for lineIdx, line := range lines {
			off := 0
			for {
				col := strings.Index(line[off:], needle)
				if col < 0 {
					break
				}
				seen++
				if seen == occurrence {
					return lspPosition{Line: lineIdx, Character: off + col}
				}
				off += col + len(needle)
			}
		}
		t.Fatalf("could not find occurrence %d of %q", occurrence, needle)
		return lspPosition{}
	}

	if def := srv.computeDefinition(uri, findPos("UserID", 2)); def == nil || def.Range.Start.Line != 2 {
		t.Fatalf("expected UserID definition on line 2, got %+v", def)
	}
	if def := srv.computeDefinition(uri, findPos("NotFound", 2)); def == nil || def.Range.Start.Line != 4 {
		t.Fatalf("expected NotFound definition on line 4, got %+v", def)
	}
	if def := srv.computeDefinition(uri, findPos("IRender", 2)); def == nil || def.Range.Start.Line != 20 {
		t.Fatalf("expected IRender definition on line 20, got %+v", def)
	}

	// 3. Semantic tokens include interpolated string chunks, ? operator, and type/exception declarations.
	sem := srv.computeSemanticTokens(uri)
	if sem == nil || len(sem.Data) == 0 || len(sem.Data)%5 != 0 {
		t.Fatalf("invalid semantic tokens payload: %+v", sem)
	}
	type decodedTok struct {
		line, col, length, tokType, tokMod int
	}
	var decoded []decodedTok
	curLine, curCol := 0, 0
	for i := 0; i < len(sem.Data); i += 5 {
		dLine, dCol, length, tt, tm := sem.Data[i], sem.Data[i+1], sem.Data[i+2], sem.Data[i+3], sem.Data[i+4]
		curLine += dLine
		if dLine == 0 {
			curCol += dCol
		} else {
			curCol = dCol
		}
		decoded = append(decoded, decodedTok{curLine, curCol, length, tt, tm})
	}
	hasTok := func(line, tokType int, requireDecl bool) bool {
		for _, dt := range decoded {
			if dt.line == line && dt.tokType == tokType && (!requireDecl || dt.tokMod&1 != 0) {
				return true
			}
		}
		return false
	}
	if !hasTok(2, 1, false) {
		t.Fatalf("expected type semantic token for UserID on line 2")
	}
	if !hasTok(4, 2, false) {
		t.Fatalf("expected enumMember semantic token for NotFound on line 4")
	}
	if !hasTok(6, 1, false) {
		t.Fatalf("expected type semantic token for sig SHOW on line 6")
	}
	useLine := findPos("?step", 1).Line
	if !hasTok(useLine, 8, false) {
		t.Fatalf("expected operator semantic token for ?step on line %d", useLine)
	}
	interpLine := findPos(`$"val=`, 1).Line
	if !hasTok(interpLine, 7, false) {
		t.Fatalf("expected string semantic token for interpolated string on line %d", interpLine)
	}

	// 4. Folding ranges cover sig, functor, interface, class, type ext, obj expr, try..with, try..finally
	//    with exact line bounds (verifying ExtraSlice / StringID traversal fixes).
	folds := srv.computeFoldingRanges(uri)
	hasFoldStartingAt := func(startLine, minEndLine int) bool {
		for _, f := range folds {
			if f.StartLine == startLine && f.EndLine >= minEndLine {
				return true
			}
		}
		return false
	}
	for label, spec := range map[string][2]int{
		"sig SHOW":       {findPos("module type SHOW", 1).Line, findPos("val show", 1).Line},
		"functor":        {findPos("module MakeFormatter", 1).Line, findPos("let formatItem", 1).Line},
		"interface":      {findPos("type IRender", 1).Line, findPos("abstract member Render", 1).Line},
		"class Counter":  {findPos("type Counter", 1).Line, findPos("member this.Read", 1).Line},
		"type extension": {findPos("type System.Int32", 1).Line, findPos("member this.IsEven", 1).Line},
		"object expr":    {findPos("{ new IRender", 1).Line, findPos("member _.Render", 1).Line},
		"try...with":     {findPos("try", 1).Line, findPos("| _ ->", 1).Line},
		"try...finally":  {findPos("try", 2).Line, findPos("finally", 1).Line + 1},
	} {
		if !hasFoldStartingAt(spec[0], spec[1]) {
			t.Fatalf("expected folding range for %s starting at line %d ending >= %d; got %+v", label, spec[0], spec[1], folds)
		}
	}

	// 5. Outgoing call hierarchy walks inside KindInterpolatedString holes without misinterpreting Extra offsets.
	prepItems := srv.computePrepareCallHierarchy(uri, findPos("fmtHelper", 1))
	if len(prepItems) == 0 {
		t.Fatalf("expected call hierarchy item for fmtHelper")
	}
	outgoing := srv.computeOutgoingCalls(prepItems[0])
	foundHelperCall := false
	for _, call := range outgoing {
		if call.To.Name == "helper" {
			foundHelperCall = true
		}
	}
	if !foundHelperCall {
		t.Fatalf("expected outgoing call from fmtHelper to helper inside interpolated string, got %+v", outgoing)
	}

	// 6. Selection range works inside KindInterpolatedString and KindSig without crashing or corrupting spans.
	selRanges := srv.computeSelectionRanges(uri, []lspPosition{
		findPos("helper", 2),
		findPos("show", 1),
	})
	if len(selRanges) != 2 {
		t.Fatalf("expected 2 selection ranges, got %d", len(selRanges))
	}
	if selRanges[0].Range.Start.Line != interpLine {
		t.Fatalf("expected selection range for interpolated hole call on line %d, got %+v", interpLine, selRanges[0].Range)
	}
}

func TestLSPAndREPLNegativeAndEdgeCases(t *testing.T) {
	t.Run("computeCompletion_edges_and_ident_prefix", func(t *testing.T) {
		srv := NewLSPServer(&bytes.Buffer{})
		// Missing URI returns nil
		if items := srv.computeCompletion("file:///missing.fml", lspPosition{Line: 0, Character: 0}); items != nil {
			t.Fatalf("expected nil completion for unknown URI, got %+v", items)
		}

		uri := "file:///comp.fml"
		srv.Docs[uri] = "let myCustomVal = 42\nlet x = myC\nlet y = List.m\n"

		// Identifier prefix completion includes local declarations + stdlib modules/functions
		items := srv.computeCompletion(uri, lspPosition{Line: 1, Character: 11})
		foundLocal := false
		for _, it := range items {
			if it.Label == "myCustomVal" {
				foundLocal = true
			}
		}
		if !foundLocal {
			t.Fatalf("expected local declaration myCustomVal in completion, got %+v", items)
		}

		// Out-of-range character clamps to full line (`let y = List.m`) -> dot completion
		dotItems := srv.computeCompletion(uri, lspPosition{Line: 2, Character: 999})
		foundMap := false
		for _, it := range dotItems {
			if it.Label == "map" {
				foundMap = true
			}
		}
		if !foundMap {
			t.Fatalf("expected List.map in dot completion with clamped char, got %+v", dotItems)
		}

		// Out-of-range line returns stdlib modules/globals without panic
		allItems := srv.computeCompletion(uri, lspPosition{Line: 99, Character: 0})
		if len(allItems) == 0 {
			t.Fatalf("expected non-empty global completions on out-of-range line")
		}
	})

	t.Run("computePrepareCallHierarchy_edges_and_cross_file", func(t *testing.T) {
		srv := NewLSPServer(&bytes.Buffer{})
		if got := srv.computePrepareCallHierarchy("file:///none.fml", lspPosition{}); len(got) != 0 {
			t.Fatalf("expected empty for missing URI, got %+v", got)
		}

		srv.Docs["file:///broken.fml"] = "let = ???"
		if got := srv.computePrepareCallHierarchy("file:///broken.fml", lspPosition{Line: 0, Character: 0}); len(got) != 0 {
			t.Fatalf("expected empty for syntax error doc, got %+v", got)
		}

		srv.Docs["file:///lib.fml"] = "let remoteHelper x = x + 1\n"
		srv.Docs["file:///caller.fml"] = "let run y = remoteHelper y\nlet z = unknownSym 1\n"

		// Out-of-range cursor -> empty
		if got := srv.computePrepareCallHierarchy("file:///caller.fml", lspPosition{Line: 50, Character: 0}); len(got) != 0 {
			t.Fatalf("expected empty for out-of-range cursor, got %+v", got)
		}
		// Cross-file lookup finds remoteHelper in file:///lib.fml
		got := srv.computePrepareCallHierarchy("file:///caller.fml", lspPosition{Line: 0, Character: 14})
		if len(got) != 1 || got[0].Name != "remoteHelper" || got[0].URI != "file:///lib.fml" {
			t.Fatalf("expected cross-file call hierarchy item for remoteHelper, got %+v", got)
		}
		// Unknown symbol -> empty
		if got := srv.computePrepareCallHierarchy("file:///caller.fml", lspPosition{Line: 1, Character: 10}); len(got) != 0 {
			t.Fatalf("expected empty for unknown symbol, got %+v", got)
		}
		// Empty target/source guards on incoming/outgoing calls
		if in := srv.computeIncomingCalls(lspCallHierarchyItem{}); len(in) != 0 {
			t.Fatalf("expected empty incoming calls for empty target, got %+v", in)
		}
		if out := srv.computeOutgoingCalls(lspCallHierarchyItem{}); len(out) != 0 {
			t.Fatalf("expected empty outgoing calls for empty source, got %+v", out)
		}
		if out := srv.computeOutgoingCalls(lspCallHierarchyItem{Name: "noSuchDecl"}); len(out) != 0 {
			t.Fatalf("expected empty outgoing calls for missing decl, got %+v", out)
		}
	})

	t.Run("format_and_repl_error_recovery", func(t *testing.T) {
		if _, err := FormatSource([]byte("let = ("), 80); err == nil {
			t.Fatalf("expected FormatSource error on invalid syntax")
		}
		var out bytes.Buffer
		// Feed syntax error, type error, runtime error, then valid expression; REPL must recover cleanly.
		input := "let = (\n1 + \"bad\"\n1 / 0\nlet ok = 40 + 2\nok\n:quit\n"
		if err := RunInteractive(strings.NewReader(input), &out); err != nil {
			t.Fatalf("RunInteractive failed: %v", err)
		}
		text := out.String()
		if !strings.Contains(text, "42") {
			t.Fatalf("expected REPL to recover and evaluate 42, got:\n%s", text)
		}

		// Verify yield! formats cleanly and idempotently.
		formatted, err := FormatSource([]byte("let s = seq {\n  yield 1\n  yield! [2; 3]\n}\n"), 80)
		if err != nil {
			t.Fatalf("FormatSource yield! failed: %v", err)
		}
		if !strings.Contains(formatted, "yield! ") {
			t.Fatalf("expected formatted output to contain yield!, got:\n%s", formatted)
		}
		formatted2, err := FormatSource([]byte(formatted), 80)
		if err != nil || formatted2 != formatted {
			t.Fatalf("FormatSource yield! not idempotent: err=%v\n1:\n%s\n2:\n%s", err, formatted, formatted2)
		}
	})
}

func TestFormatPreservesCommentsAndIdempotency(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name         string
		src          string
		wantComments []string
	}{
		{
			name: "leading_trailing_block_and_eof",
			src: `// File header comment
(* outer (* nested *) block comment *)
let   x   =   1 + 2 // inline trailing
// Before y
let y = x * 3
// EOF comment
`,
			wantComments: []string{
				"// File header comment",
				"(* outer (* nested *) block comment *)",
				"// inline trailing",
				"// Before y",
				"// EOF comment",
			},
		},
		{
			name: "inside_module_let_and_match",
			src: `module Math =
    // helper doc
    let compute n =
        // check sign
        match n with
        // positive branch
        | 0 -> 1
        | _ -> n * 2
`,
			wantComments: []string{
				"// helper doc",
				"// check sign",
				"// positive branch",
			},
		},
		{
			name: "comment_only_file",
			src:  "// standalone comment\n(* block only *)\n",
			wantComments: []string{
				"// standalone comment",
				"(* block only *)",
			},
		},
		{
			name: "generic_record_and_du_preserve_type_params",
			src: `// Generic box
type Box<'a> = { Value: 'a }
type Tree<'a> = | Leaf | Node of 'a * Tree<'a> * Tree<'a>
`,
			wantComments: []string{
				"// Generic box",
				"type Box<'a>",
				"type Tree<'a>",
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out1, err := FormatSource([]byte(tc.src), 80)
			if err != nil {
				t.Fatalf("FormatSource pass 1 failed: %v", err)
			}
			for _, want := range tc.wantComments {
				if !strings.Contains(out1, want) {
					t.Fatalf("expected %q in formatted output, got:\n%s", want, out1)
				}
			}
			out2, err := FormatSource([]byte(out1), 80)
			if err != nil {
				t.Fatalf("FormatSource pass 2 failed: %v\npass 1:\n%s", err, out1)
			}
			if out2 != out1 {
				t.Fatalf("FormatSource is not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", out1, out2)
			}
		})
	}
}

func TestLSPLifecycleCacheLexicalScopeAndCrossFile(t *testing.T) {
	t.Parallel()

	t.Run("didClose_didSave_and_cache_hits", func(t *testing.T) {
		var out bytes.Buffer
		srv := &LSPServer{
			Docs: make(map[string]string),
			Out:  &out,
		}
		uri := "file:///cache_test.fml"
		docV1 := "let x = 40 + 2\nlet y = x + 1\n"
		srv.HandleJSONRPC([]byte(fmt.Sprintf(
			`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":%q,"version":1,"text":%q}}}`,
			uri, docV1)))
		if srv.CacheMisses != 1 || srv.CacheHits != 0 {
			t.Fatalf("expected 1 miss / 0 hits after didOpen, got misses=%d hits=%d", srv.CacheMisses, srv.CacheHits)
		}

		// Repeated queries at same version must hit cache without re-parsing/re-checking.
		if h := srv.computeHover(uri, lspPosition{Line: 0, Character: 4}); !strings.Contains(h, "int") {
			t.Fatalf("expected hover int, got %q", h)
		}
		if def := srv.computeDefinition(uri, lspPosition{Line: 1, Character: 8}); def == nil || def.Range.Start.Line != 0 {
			t.Fatalf("expected definition at line 0, got %+v", def)
		}
		if refs := srv.computeReferences(uri, lspPosition{Line: 1, Character: 8}); len(refs) != 2 {
			t.Fatalf("expected 2 refs, got %+v", refs)
		}
		if syms := srv.computeDocumentSymbols(uri); len(syms) != 2 {
			t.Fatalf("expected 2 symbols, got %+v", syms)
		}
		if srv.CacheMisses != 1 || srv.CacheHits != 4 {
			t.Fatalf("expected 1 miss / 4 hits after cached queries, got misses=%d hits=%d", srv.CacheMisses, srv.CacheHits)
		}

		// didSave with updated text invalidates cache and re-publishes diagnostics.
		docV2 := "let bad = 1 + \"oops\"\n"
		out.Reset()
		srv.HandleJSONRPC([]byte(fmt.Sprintf(
			`{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":%q},"text":%q}}`,
			uri, docV2)))
		if !strings.Contains(out.String(), `"severity":1`) {
			t.Fatalf("expected error diagnostic on didSave with type error, got:\n%s", out.String())
		}
		if srv.CacheMisses != 2 {
			t.Fatalf("expected cache miss on didSave, got misses=%d", srv.CacheMisses)
		}

		// didClose frees Docs/cache and publishes empty diagnostics to clear squiggles.
		out.Reset()
		srv.HandleJSONRPC([]byte(fmt.Sprintf(
			`{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":%q}}}`,
			uri)))
		if _, exists := srv.Docs[uri]; exists {
			t.Fatalf("expected didClose to remove %s from Docs", uri)
		}
		if _, exists := srv.cache[uri]; exists {
			t.Fatalf("expected didClose to remove %s from cache", uri)
		}
		if !strings.Contains(out.String(), `"diagnostics":[]`) {
			t.Fatalf("expected didClose to publish empty diagnostics, got:\n%s", out.String())
		}
	})

	t.Run("lexical_scope_shadowing_def_refs_rename", func(t *testing.T) {
		var out bytes.Buffer
		srv := &LSPServer{
			Docs: make(map[string]string),
			Out:  &out,
		}
		uri := "file:///shadow.fml"
		doc := strings.Join([]string{
			"let x = 10",
			"let f x = x + 1",
			"let y = x + 2",
		}, "\n") + "\n"
		srv.Docs[uri] = doc

		// Definition of `x` in `f`'s body (line 1, col 10) -> parameter `x` (line 1, col 6)
		innerDef := srv.computeDefinition(uri, lspPosition{Line: 1, Character: 10})
		if innerDef == nil || innerDef.Range.Start.Line != 1 || innerDef.Range.Start.Character != 6 {
			t.Fatalf("expected inner x definition at 1:6, got %+v", innerDef)
		}

		// Definition of `x` in `let y = x + 2` (line 2, col 8) -> outer `x` (line 0, col 4)
		outerDef := srv.computeDefinition(uri, lspPosition{Line: 2, Character: 8})
		if outerDef == nil || outerDef.Range.Start.Line != 0 || outerDef.Range.Start.Character != 4 {
			t.Fatalf("expected outer x definition at 0:4, got %+v", outerDef)
		}

		// References of inner param `x` -> ONLY line 1 (2 occurrences)
		innerRefs := srv.computeReferences(uri, lspPosition{Line: 1, Character: 10})
		if len(innerRefs) != 2 {
			t.Fatalf("expected 2 inner refs on line 1, got %+v", innerRefs)
		}
		for _, r := range innerRefs {
			if r.Range.Start.Line != 1 {
				t.Fatalf("inner x reference leaked outside line 1: %+v", r)
			}
		}

		// References of outer `x` -> ONLY lines 0 and 2 (2 occurrences)
		outerRefs := srv.computeReferences(uri, lspPosition{Line: 0, Character: 4})
		if len(outerRefs) != 2 {
			t.Fatalf("expected 2 outer refs on lines 0 and 2, got %+v", outerRefs)
		}
		for _, r := range outerRefs {
			if r.Range.Start.Line == 1 {
				t.Fatalf("outer x reference leaked into shadowed line 1: %+v", r)
			}
		}

		// Rename inner param `x` to `n` -> ONLY touches line 1
		edit := srv.computeRename(uri, lspPosition{Line: 1, Character: 10}, "n")
		if edit == nil || len(edit.Changes[uri]) != 2 {
			t.Fatalf("expected 2 rename edits for inner param x, got %+v", edit)
		}
		for _, e := range edit.Changes[uri] {
			if e.Range.Start.Line != 1 || e.NewText != "n" {
				t.Fatalf("unexpected rename edit: %+v", e)
			}
		}
	})

	t.Run("cross_file_open_definition_references_rename", func(t *testing.T) {
		var out bytes.Buffer
		srv := &LSPServer{
			Docs: make(map[string]string),
			Out:  &out,
		}
		utilsURI := "file:///proj/utils.fml"
		mainURI := "file:///proj/main.fml"
		srv.Docs[utilsURI] = "let helper a = a + 1\nlet local = helper 5\n"
		srv.Docs[mainURI] = "open Utils\nlet out = helper 41\n"

		// Go-to-definition from main.fml `helper` -> utils.fml line 0 col 4
		def := srv.computeDefinition(mainURI, lspPosition{Line: 1, Character: 12})
		if def == nil || def.URI != utilsURI || def.Range.Start.Line != 0 || def.Range.Start.Character != 4 {
			t.Fatalf("expected cross-file definition in %s at 0:4, got %+v", utilsURI, def)
		}

		// Cross-file references of `helper` include both utils.fml (2) and main.fml (1)
		refs := srv.computeReferences(mainURI, lspPosition{Line: 1, Character: 12})
		if len(refs) != 3 {
			t.Fatalf("expected 3 cross-file references, got %d: %+v", len(refs), refs)
		}

		// Cross-file rename updates both utils.fml and main.fml
		edit := srv.computeRename(utilsURI, lspPosition{Line: 0, Character: 5}, "inc")
		if edit == nil || len(edit.Changes[utilsURI]) != 2 || len(edit.Changes[mainURI]) != 1 {
			t.Fatalf("expected multi-file rename edits (2 in utils, 1 in main), got %+v", edit)
		}
	})
}

func TestStatefulAndMultilineREPL(t *testing.T) {
	t.Parallel()

	t.Run("stateful_no_reexecution_of_side_effects_and_mutable_state", func(t *testing.T) {
		var stdout bytes.Buffer
		sess := NewSession(&stdout)

		res, err := sess.EvalLine("let x =\n    printfn \"INIT_ONCE\"\n    10")
		if err != nil || !strings.Contains(res, "10") {
			t.Fatalf("line 1 failed: res=%q err=%v", res, err)
		}
		if got := strings.Count(stdout.String(), "INIT_ONCE"); got != 1 {
			t.Fatalf("expected INIT_ONCE printed once after line 1, got %d", got)
		}

		res, err = sess.EvalLine(`x + 32`)
		if err != nil || !strings.Contains(res, "42") {
			t.Fatalf("line 2 failed: res=%q err=%v", res, err)
		}
		if got := strings.Count(stdout.String(), "INIT_ONCE"); got != 1 {
			t.Fatalf("expected INIT_ONCE NOT re-executed on line 2, got %d prints", got)
		}

		// Mutable variable persists across separate REPL lines
		if _, err := sess.EvalLine(`let mutable counter = 0`); err != nil {
			t.Fatalf("mutable decl failed: %v", err)
		}
		if _, err := sess.EvalLine(`counter <- counter + 7`); err != nil {
			t.Fatalf("mutation failed: %v", err)
		}
		res, err = sess.EvalLine(`counter`)
		if err != nil || !strings.Contains(res, "= 7") {
			t.Fatalf("expected counter = 7, got res=%q err=%v", res, err)
		}
	})

	t.Run("multiline_block_and_double_semi_terminator", func(t *testing.T) {
		input := strings.Join([]string{
			"let compute x =",
			"    let y = x + 1",
			"    y * 2",
			"",
			"compute 20",
			"let tri a =",
			"    a * 3;;",
			"tri 5",
			":quit",
		}, "\n") + "\n"
		var out bytes.Buffer
		if err := RunInteractive(strings.NewReader(input), &out); err != nil {
			t.Fatalf("RunInteractive multiline failed: %v", err)
		}
		got := out.String()
		if !strings.Contains(got, "   | ") {
			t.Fatalf("expected multiline continuation prompt, got:\n%s", got)
		}
		if !strings.Contains(got, "val it : int = 42") {
			t.Fatalf("expected compute 20 = 42, got:\n%s", got)
		}
		if !strings.Contains(got, "val it : int = 15") {
			t.Fatalf("expected tri 5 = 15, got:\n%s", got)
		}
	})
}

func TestLSPScopeFullConstructsAndDiskOpen(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	libPath := filepath.Join(dir, "helper_mod.fml")
	mainPath := filepath.Join(dir, "entry.fml")
	if err := os.WriteFile(libPath, []byte("let exportedVal x = x + 10\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	mainSrc := `open HelperMod
module Inner =
    let innerFn a = a * 2
type IShow =
    abstract member Show : unit -> string
type Box(v: int) =
    member this.Get () = v
type System.Int32 with
    member this.Inc () = this + 1
let (|Pos|_|) n = if n > 0 then Some n else None
let rec even n = if n == 0 then true else odd (n - 1)
and odd n = if n == 0 then false else even (n - 1)
let work xs arr =
    let (a, b) = (1, 2)
    let mutable s = a + b
    for i = 1 to 2 do
        s <- s + i
    for x in xs do
        s <- s + x
    while s < 10 do
        s <- s + 1
    let r =
        match arr with
        | [| u; v |] as both -> u + v + Array.length both
        | _ -> 0
    let p =
        match s with
        | Pos k -> k
        | _ -> 0
    let q = option {
        let! z = Some p
        return z + 1
    }
    (Inner.innerFn s, exportedVal r, even 4, q)
`
	if err := os.WriteFile(mainPath, []byte(mainSrc), 0o600); err != nil {
		t.Fatal(err)
	}

	var out bytes.Buffer
	srv := &LSPServer{Docs: make(map[string]string), Out: &out}
	mainURI := localPathToURI(mainPath)
	srv.Docs[mainURI] = mainSrc

	// Click on `open HelperMod` -> navigates to disk file helper_mod.fml
	openDef := srv.computeDefinition(mainURI, lspPosition{Line: 0, Character: 7})
	if openDef == nil || !strings.HasSuffix(openDef.URI, "helper_mod.fml") {
		t.Fatalf("expected open HelperMod definition to jump to helper_mod.fml, got %+v", openDef)
	}
	// Click on `exportedVal` -> resolves from disk file helper_mod.fml
	extDef := srv.computeDefinition(mainURI, lspPosition{Line: 33, Character: 25})
	if extDef == nil || !strings.HasSuffix(extDef.URI, "helper_mod.fml") {
		t.Fatalf("expected exportedVal definition in helper_mod.fml, got %+v", extDef)
	}
	// Format a file with comments inside try-with, seq, attr, and let-rec-and
	commented := `// Top comment
[<Measure>]
type kg
let rec f n =
    // inside f
    if n <= 0 then 0 else g (n - 1)
and g n =
    if n <= 0 then 1 else f (n - 1)
let s = seq {
    // yield one
    yield 1
}
let t =
    try
        1
    with
    // catch all
    | _ -> 0
`
	f1, err := FormatSource([]byte(commented), 80)
	if err != nil {
		t.Fatalf("FormatSource commented failed: %v", err)
	}
	for _, want := range []string{"// Top comment", "// inside f", "// yield one", "// catch all"} {
		if !strings.Contains(f1, want) {
			t.Fatalf("expected %q preserved, got:\n%s", want, f1)
		}
	}

	// Cover isIncompleteREPLInput across all delimiter, comment, string, and continuation-token branches
	incompleteTrue := []string{
		"let f x =",
		"fn x ->",
		"if a then",
		"if a then 1 else",
		"match x with",
		"for i = 1 to 3 do",
		"try",
		"1 +",
		"xs |>",
		"(1 + 2",
		"[1; 2",
		"{ A = 1",
		`"unterminated`,
		"(* open comment",
		"let x = 1 + // trailing comment",
	}
	for _, s := range incompleteTrue {
		if !isIncompleteREPLInput(s) {
			t.Fatalf("expected isIncompleteREPLInput(%q) == true", s)
		}
	}
	incompleteFalse := []string{
		"",
		":help",
		"let x = 1;;",
		"let x = 1",
		"let = (",
		`let s = "a\"b" (* (* nested *) *)`,
	}
	for _, s := range incompleteFalse {
		if isIncompleteREPLInput(s) {
			t.Fatalf("expected isIncompleteREPLInput(%q) == false", s)
		}
	}

	// Cover astToDoc across remaining AST node kinds
	allFmtSrc := `type A = | One of int | Two
and B = { mutable X: int; Y: string }
type IAct =
    abstract member Go : unit -> unit
type Impl(n: int) =
    val mutable c : int
    static member Impl.Make () = 1
    member this.Run () = c <- c + n
type System.Int32 with
    member this.Neg () = -this
let f = (fn x -> x + 1) >> (fn y -> y * 2)
let g = (fn x -> x + 1) << (fn y -> y * 2)
let h = (fn x -> not x) <| true
let arr = [| 1; 2; 3 |]
let rng = [1 .. 5]
let q = <@ 1 + 2 @>
let o = { new IAct with member _.Go () = () }
let loops xs =
    for i = 1 to 3 do printfn i
    for j = 3 downto 1 do printfn j
    for x in xs do printfn x
    while false do ()
let tf =
    try
        1
    finally
        ()
let ce = option {
    let! a = Some 1
    do! Some ()
    use! b = Some 2
    return! Some (a + b)
}
let (|DivBy|_|) d n = if n % d == 0 then Some (n / d) else None
let m arr =
    match arr with
    | [| x; y |] -> x + y
    | _ -> 0
let m2 n =
    match n with
    | DivBy 2 q -> q
    | _ -> 0
`
	if outAll, err := FormatSource([]byte(allFmtSrc), 80); err != nil || !strings.Contains(outAll, "and B =") {
		t.Fatalf("FormatSource allFmtSrc failed: err=%v\n%s", err, outAll)
	}
	// Unterminated block comment must fail to format (FE-11) rather than silently succeed
	if _, err := FormatSource([]byte("(*"), 80); err == nil {
		t.Fatalf("expected FormatSource(\"(*\") to reject unterminated block comment")
	}
	// Regression cases from FuzzFormatterIdempotency + raw/verbatim strings containing comment tokens
	for _, src := range []string{
		"let (A,) = 1\n",
		"let s1 = @\"http://example.com (* not comment *) \"\"quoted\"\"\"\nlet s2 = \"\"\"line1 // not comment\n(* also not *)\"\"\"\n",
		"module M : S = F(X)\n",
		"module Empty\n",
	} {
		out1, err := FormatSource([]byte(src), 80)
		if err != nil {
			t.Fatalf("FormatSource(%q) failed: %v", src, err)
		}
		out2, err := FormatSource([]byte(out1), 80)
		if err != nil {
			t.Fatalf("FormatSource second pass(%q) failed: %v", out1, err)
		}
		if out1 != out2 {
			t.Fatalf("FormatSource not idempotent for %q:\nout1=%q\nout2=%q", src, out1, out2)
		}
	}

	// Cover LSP code actions for missing Option, Result, bool, and ADT arms + builtin hover/refs
	caDocs := []string{
		"let f x = match x with | Some v -> v\n",
		"let f x = match x with | None -> 0\n",
		"let f x = match x with | Ok v -> v\n",
		"let f x = match x with | Error e -> 0\n",
		"let f b = match b with | true -> 1\n",
		"let f b = match b with | false -> 0\n",
		"type C = | R | G | B\nlet f c = match c with | R -> 1\n",
	}
	for i, cd := range caDocs {
		u := fmt.Sprintf("file:///ca_%d.fml", i)
		srv.Docs[u] = cd
		acts := srv.computeCodeActions(u, lspRange{Start: lspPosition{Line: 0, Character: 0}, End: lspPosition{Line: 2, Character: 0}})
		if len(acts) == 0 {
			t.Fatalf("expected non-exhaustive quickfix code action for %q", cd)
		}
	}
	// Builtin fallback references & hover
	bu := "file:///builtin_ref.fml"
	srv.Docs[bu] = "let a = printfn \"hi\"\nlet b = printfn \"bye\"\n"
	if refs := srv.computeReferences(bu, lspPosition{Line: 0, Character: 10}); len(refs) != 2 {
		t.Fatalf("expected 2 fallback refs for printfn, got %d", len(refs))
	}
	// Scope indexing for let-in, let-rec-in, pattern let-in, and typed lambdas
	su := "file:///scope_in.fml"
	srv.Docs[su] = "let res1 = let (p, q) = (1, 2) in p + q\nlet res2 = let x = 10 in x + 1\nlet res3 = let rec loop n = if n <= 0 then 0 else loop (n - 1) in loop 3\nlet res4 = (fn (k: int) -> k + 1) 5\n"
	if refs := srv.computeReferences(su, lspPosition{Line: 0, Character: 35}); len(refs) < 2 {
		t.Fatalf("expected >= 2 refs for pattern-bound p, got %d", len(refs))
	}
	if refs := srv.computeReferences(su, lspPosition{Line: 1, Character: 25}); len(refs) < 2 {
		t.Fatalf("expected >= 2 refs for let-in x, got %d", len(refs))
	}
	if refs := srv.computeReferences(su, lspPosition{Line: 2, Character: 51}); len(refs) < 3 {
		t.Fatalf("expected >= 3 refs for let-rec-in loop, got %d", len(refs))
	}
	if refs := srv.computeReferences(su, lspPosition{Line: 3, Character: 28}); len(refs) < 2 {
		t.Fatalf("expected >= 2 refs for typed lambda k, got %d", len(refs))
	}
}

func TestFormatCompExprAndLiteralFieldAccessIdempotent(t *testing.T) {
	t.Parallel()
	src := `let run chJobs chDone =
    Async.Start (async {
        let v = Chan.receive chJobs
        Chan.send chDone (v + 100)
    })

type System.Int32 with
    member this.IsEven = this % 2 == 0

let ok = Test.assert "even" ((8).IsEven)
`
	pass1, err := FormatSource([]byte(src), 80)
	if err != nil {
		t.Fatalf("pass1 format failed: %v", err)
	}
	if !strings.Contains(pass1, "((8).IsEven)") {
		t.Fatalf("expected parenthesized literal receiver in apply arg, got:\n%s", pass1)
	}
	if strings.Contains(pass1, "let v = Chan.receive chJobs Chan.send") {
		t.Fatalf("multi-statement async block must not collapse onto one line:\n%s", pass1)
	}
	pass2, err := FormatSource([]byte(pass1), 80)
	if err != nil {
		t.Fatalf("pass2 format failed: %v\npass1:\n%s", err, pass1)
	}
	if pass1 != pass2 {
		t.Fatalf("formatter not idempotent:\n--- pass1 ---\n%s\n--- pass2 ---\n%s", pass1, pass2)
	}
	emptyMod, err := FormatSource([]byte("module A = struct end\n"), 80)
	if err != nil || strings.TrimSpace(emptyMod) != "module A = struct end" {
		t.Fatalf("expected empty module struct end to format cleanly, got %q err=%v", emptyMod, err)
	}
}

func BenchmarkFormatSource(b *testing.B) {
	src := []byte(`// Sample module
module Demo =
    type Tree<'a> = | Leaf | Node of 'a * Tree<'a> * Tree<'a>
    let rec sum t =
        match t with
        | Leaf -> 0
        | Node (v, l, r) -> v + sum l + sum r
`)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := FormatSource(src, 80); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkLSPHoverCached(b *testing.B) {
	var out bytes.Buffer
	srv := &LSPServer{Docs: make(map[string]string), Out: &out}
	uri := "file:///bench.fml"
	srv.Docs[uri] = "let compute x = x * 2 + 1\nlet ans = compute 20\n"
	// Warm the per-version cache
	_ = srv.computeHover(uri, lspPosition{Line: 0, Character: 5})
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = srv.computeHover(uri, lspPosition{Line: 0, Character: 5})
	}
}
