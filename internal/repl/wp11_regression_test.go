package repl

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"fml/internal/parser"
)

// parseLSPFrames splits Content-Length framed LSP responses into JSON objects.
func parseLSPFrames(t *testing.T, raw []byte) []map[string]any {
	t.Helper()
	var msgs []map[string]any
	rem := raw
	for len(rem) > 0 {
		hdrEnd := bytes.Index(rem, []byte("\r\n\r\n"))
		if hdrEnd < 0 {
			t.Fatalf("malformed LSP frame (no header terminator): %q", string(rem))
		}
		hdr := string(rem[:hdrEnd])
		var cl int
		if _, err := fmt.Sscanf(hdr, "Content-Length: %d", &cl); err != nil {
			t.Fatalf("failed to parse Content-Length from %q: %v", hdr, err)
		}
		bodyStart := hdrEnd + 4
		if bodyStart+cl > len(rem) {
			t.Fatalf("truncated LSP frame body: need %d, have %d", cl, len(rem)-bodyStart)
		}
		var m map[string]any
		if err := json.Unmarshal(rem[bodyStart:bodyStart+cl], &m); err != nil {
			t.Fatalf("failed to unmarshal LSP frame JSON: %v\nbody: %s", err, string(rem[bodyStart:bodyStart+cl]))
		}
		msgs = append(msgs, m)
		rem = rem[bodyStart+cl:]
	}
	return msgs
}

// ST-06: Parser syntax error diagnostics must report actual line & column, not 0:0.
func TestWP11_ST06_ParserErrorDiagnosticsLineCol(t *testing.T) {
	doc := strings.Join([]string{
		"let a = 1",
		"let b = 2",
		"let c = + )",
	}, "\n") + "\n"

	var out bytes.Buffer
	srv := NewLSPServer(&out)
	srv.HandleJSONRPC([]byte(fmt.Sprintf(
		`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///syntax_err.fml","version":1,"text":%q}}}`,
		doc,
	)))

	frames := parseLSPFrames(t, out.Bytes())
	if len(frames) == 0 {
		t.Fatalf("expected publishDiagnostics notification, got none")
	}
	params, ok := frames[0]["params"].(map[string]any)
	if !ok {
		t.Fatalf("expected params map, got %T", frames[0]["params"])
	}
	diags, ok := params["diagnostics"].([]any)
	if !ok || len(diags) == 0 {
		t.Fatalf("expected at least 1 diagnostic, got %+v", params["diagnostics"])
	}
	d0 := diags[0].(map[string]any)
	rng := d0["range"].(map[string]any)
	start := rng["start"].(map[string]any)
	gotLine := int(start["line"].(float64))
	gotChar := int(start["character"].(float64))
	if gotLine != 2 || gotChar <= 0 {
		t.Fatalf("ST-06: expected parser diagnostic on line 2, char > 0; got line=%d char=%d (msg=%q)",
			gotLine, gotChar, d0["message"])
	}
}

// ST-12: JSON-RPC 2.0 error responses (-32601, -32602, -32600) and shutdown/exit lifecycle.
func TestWP11_ST12_JSONRPCComplianceAndLifecycle(t *testing.T) {
	t.Run("unknown_method_and_invalid_params_and_post_shutdown", func(t *testing.T) {
		requests := strings.Join([]string{
			`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`,
			`{"jsonrpc":"2.0","method":"$/unknownNotification","params":{}}`,
			`{"jsonrpc":"2.0","id":2,"method":"workspace/doesNotExist","params":{}}`,
			`{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":"not-an-object"}`,
			`{"jsonrpc":"2.0","id":4,"method":"shutdown"}`,
			`{"jsonrpc":"2.0","id":5,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///a.fml"},"position":{"line":0,"character":0}}}`,
			`{"jsonrpc":"2.0","method":"exit"}`,
		}, "\n") + "\n"

		var out bytes.Buffer
		if err := RunLSP(strings.NewReader(requests), &out); err != nil {
			t.Fatalf("expected clean RunLSP exit after shutdown, got err: %v", err)
		}

		frames := parseLSPFrames(t, out.Bytes())
		byID := make(map[int]map[string]any)
		for _, f := range frames {
			if rawID, ok := f["id"].(float64); ok {
				byID[int(rawID)] = f
			}
		}

		// id=2: MethodNotFound (-32601)
		f2, ok := byID[2]
		if !ok {
			t.Fatalf("ST-12: missing response for unknown request id=2; frames=%+v", frames)
		}
		errObj2, ok := f2["error"].(map[string]any)
		if !ok || int(errObj2["code"].(float64)) != -32601 {
			t.Fatalf("ST-12: expected -32601 error for id=2, got %+v", f2)
		}

		// id=3: InvalidParams (-32602)
		f3, ok := byID[3]
		if !ok {
			t.Fatalf("ST-12: missing response for invalid params request id=3; frames=%+v", frames)
		}
		errObj3, ok := f3["error"].(map[string]any)
		if !ok || int(errObj3["code"].(float64)) != -32602 {
			t.Fatalf("ST-12: expected -32602 error for id=3, got %+v", f3)
		}

		// id=4: shutdown must include explicit "result": null
		f4, ok := byID[4]
		if !ok {
			t.Fatalf("ST-12: missing response for shutdown id=4")
		}
		if _, hasResult := f4["result"]; !hasResult {
			t.Fatalf("ST-12: shutdown response must contain explicit result:null, got %+v", f4)
		}

		// id=5: request after shutdown -> InvalidRequest (-32600)
		f5, ok := byID[5]
		if !ok {
			t.Fatalf("ST-12: missing response for post-shutdown request id=5")
		}
		errObj5, ok := f5["error"].(map[string]any)
		if !ok || int(errObj5["code"].(float64)) != -32600 {
			t.Fatalf("ST-12: expected -32600 error for post-shutdown request id=5, got %+v", f5)
		}

		// Unknown notification must NOT have generated an extra response frame.
		if len(frames) != 5 {
			t.Fatalf("ST-12: expected exactly 5 response frames (ids 1..5), got %d: %+v", len(frames), frames)
		}
	})

	t.Run("exit_without_shutdown_returns_error", func(t *testing.T) {
		requests := `{"jsonrpc":"2.0","method":"exit"}` + "\n"
		var out bytes.Buffer
		err := RunLSP(strings.NewReader(requests), &out)
		if err == nil {
			t.Fatalf("ST-12: expected non-nil error when exit is sent without prior shutdown")
		}
	})
}

// ST-13: UTF-16 code unit coordinates across hover, definition, completion, semantic tokens,
// diagnostics, formatting, rename, and code actions.
func TestWP11_ST13_UTF16Coordinates(t *testing.T) {
	// Line 0: `let s = "🚀"; let x = 42`
	// UTF-16 offsets:
	//   `let s = "` -> 0..8 (len 9)
	//   `🚀`       -> 9..10 (2 UTF-16 code units, 4 UTF-8 bytes)
	//   `"; let `  -> 11..17 (len 7)
	//   `x`        -> 18 (1 UTF-16 unit) — UTF-8 byte offset would be 20!
	doc := "let s = \"🚀\"; let x = 42\nlet y = x + 1\nlet msg = \"αβ🚀\" // 🎉 hi"
	uri := "file:///utf16.fml"

	var out bytes.Buffer
	srv := NewLSPServer(&out)
	srv.Docs[uri] = doc

	// 1. Hover at UTF-16 col 18 must resolve `x : int`.
	h := srv.computeHover(uri, lspPosition{Line: 0, Character: 18})
	if !strings.Contains(h, "val x : int") {
		t.Fatalf("ST-13: expected hover at UTF-16 col 18 to find `val x : int`, got %q", h)
	}

	// 2. Definition of `x` on line 1 must report UTF-16 range 18..19 on line 0.
	def := srv.computeDefinition(uri, lspPosition{Line: 1, Character: 8})
	if def == nil || def.Range.Start.Line != 0 || def.Range.Start.Character != 18 || def.Range.End.Character != 19 {
		t.Fatalf("ST-13: expected definition of x at line 0 cols 18..19 (UTF-16), got %+v", def)
	}

	// 3. Rename of `x` must emit UTF-16 edit range 18..19 on line 0.
	ren := srv.computeRename(uri, lspPosition{Line: 1, Character: 8}, "valX")
	if ren == nil || len(ren.Changes[uri]) != 2 {
		t.Fatalf("ST-13: expected 2 rename edits, got %+v", ren)
	}
	foundLine0 := false
	for _, ed := range ren.Changes[uri] {
		if ed.Range.Start.Line == 0 && ed.Range.Start.Character == 18 && ed.Range.End.Character == 19 {
			foundLine0 = true
		}
	}
	if !foundLine0 {
		t.Fatalf("ST-13: expected rename edit at line 0 cols 18..19 (UTF-16), got %+v", ren.Changes[uri])
	}

	// 4. Formatting end range on last line (`let msg = "αβ🚀" // 🎉 hi`) must be UTF-16 length:
	//    `let msg = "` (11) + `α`(1) + `β`(1) + `🚀`(2) + `" // ` (5) + `🎉`(2) + ` hi`(3) = 25 UTF-16 units
	//    (UTF-8 byte length is 31!).
	edits := srv.computeFormatting(uri)
	if len(edits) != 1 || edits[0].Range.End.Line != 2 || edits[0].Range.End.Character != 25 {
		t.Fatalf("ST-13: expected formatting End=(2, 25) UTF-16, got %+v", edits)
	}

	// 5. Completion after emoji on same line: `let a = "🚀"; let b = List.m`
	//    `let a = "` (9) + `🚀` (2) + `"; let b = List.m` (17) = 28 UTF-16 units.
	compURI := "file:///utf16_comp.fml"
	srv.Docs[compURI] = "let a = \"🚀\"; let b = List.m\n"
	items := srv.computeCompletion(compURI, lspPosition{Line: 0, Character: 28})
	foundMap := false
	for _, it := range items {
		if it.Label == "map" {
			foundMap = true
			break
		}
	}
	if !foundMap {
		t.Fatalf("ST-13: expected List.map completion at UTF-16 col 28 after emoji, got %+v", items)
	}

	// 6. Semantic tokens on line 2 (`let msg = "αβ🚀" // 🎉 hi`):
	//    Comment `// 🎉 hi` starts at UTF-16 col 17 (`let msg = "`(11)+`α`(1)+`β`(1)+`🚀`(2)+`" `(2)=17),
	//    and has UTF-16 length 8 (`// `(3)+`🎉`(2)+` hi`(3)=8).
	sem := srv.computeSemanticTokens(uri)
	if sem == nil || len(sem.Data) == 0 {
		t.Fatalf("ST-13: expected non-empty semantic tokens")
	}
	curLine, curCol := 0, 0
	foundComment := false
	foundX := false
	for i := 0; i+4 < len(sem.Data); i += 5 {
		dl, dc, length, ttype := sem.Data[i], sem.Data[i+1], sem.Data[i+2], sem.Data[i+3]
		if dl > 0 {
			curLine += dl
			curCol = dc
		} else {
			curCol += dc
		}
		if curLine == 0 && curCol == 18 && length == 1 {
			foundX = true
		}
		if curLine == 2 && ttype == 10 { // comment
			if curCol != 17 || length != 8 {
				t.Fatalf("ST-13: expected comment semantic token at UTF-16 col=17 len=8, got col=%d len=%d", curCol, length)
			}
			foundComment = true
		}
	}
	if !foundX {
		t.Fatalf("ST-13: expected semantic token for x at UTF-16 (0, 18, len=1), data=%v", sem.Data)
	}
	if !foundComment {
		t.Fatalf("ST-13: expected comment semantic token on line 2, data=%v", sem.Data)
	}

	// 7. Diagnostic column after emoji: `let s = "🚀"; let bad = 1 + "oops"`
	//    `let s = "`(9) + `🚀`(2) + `"; let bad = 1 + `(17) = 28 UTF-16 units for `"oops"` (or `1` at 24).
	diagURI := "file:///utf16_diag.fml"
	diagDoc := "let s = \"🚀\"; let bad = + )\n"
	// `let s = "`(9) + `🚀`(2) + `"; let bad = `(13) = 24 UTF-16 for `+` (UTF-8 byte col would be 26).
	out.Reset()
	srv.analyzeAndPublishDiagnostics(diagURI, diagDoc)
	dFrames := parseLSPFrames(t, out.Bytes())
	if len(dFrames) == 0 {
		t.Fatalf("ST-13: expected diagnostic notification")
	}
	dList := dFrames[0]["params"].(map[string]any)["diagnostics"].([]any)
	if len(dList) == 0 {
		t.Fatalf("ST-13: expected at least one diagnostic")
	}
	dStart := dList[0].(map[string]any)["range"].(map[string]any)["start"].(map[string]any)
	dChar := int(dStart["character"].(float64))
	if dChar != 24 {
		t.Fatalf("ST-13: expected diagnostic UTF-16 character 24 (not UTF-8 byte 26), got %d", dChar)
	}
}

// ST-19: Cross-file cache invalidation, mtime disk module cache, targeted codeAction match span,
// safe rename validation, and partial hover on inferErr.
func TestWP11_ST19_CacheCodeActionRenameAndPartialHover(t *testing.T) {
	t.Run("cross_file_cache_invalidation", func(t *testing.T) {
		var out bytes.Buffer
		srv := NewLSPServer(&out)
		utilsURI := "file:///app/utils.fml"
		mainURI := "file:///app/main.fml"

		srv.HandleJSONRPC([]byte(fmt.Sprintf(
			`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":%q,"version":1,"text":%q}}}`,
			utilsURI, "let helper x = x + 1\n",
		)))
		srv.HandleJSONRPC([]byte(fmt.Sprintf(
			`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":%q,"version":1,"text":%q}}}`,
			mainURI, "open Utils\nlet res = helper 5\n",
		)))

		// Confirm mainURI is cached.
		if _, cached := srv.cache[mainURI]; !cached {
			t.Fatalf("expected mainURI to be cached after didOpen")
		}

		// Modify utilsURI via didChange -> dependent mainURI cache MUST be invalidated.
		srv.HandleJSONRPC([]byte(fmt.Sprintf(
			`{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":%q,"version":2},"contentChanges":[{"text":%q}]}}`,
			utilsURI, "let helper2 x = x + 2\n",
		)))
		if _, stillCached := srv.cache[mainURI]; stillCached {
			t.Fatalf("ST-19: expected dependent %s cache to be invalidated when %s changed", mainURI, utilsURI)
		}
	})

	t.Run("disk_module_cache_with_mtime", func(t *testing.T) {
		dir := t.TempDir()
		modPath := filepath.Join(dir, "disk_mod.fml")
		mainPath := filepath.Join(dir, "main.fml")
		if err := os.WriteFile(modPath, []byte("let compute x = x + 1\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		mainSrc := "open DiskMod\nlet v = compute 10\n"
		if err := os.WriteFile(mainPath, []byte(mainSrc), 0o600); err != nil {
			t.Fatal(err)
		}

		var out bytes.Buffer
		srv := NewLSPServer(&out)
		mainURI := localPathToURI(mainPath)
		srv.Docs[mainURI] = mainSrc

		def1 := srv.computeDefinition(mainURI, lspPosition{Line: 1, Character: 10})
		if def1 == nil || def1.Range.Start.Line != 0 {
			t.Fatalf("expected definition on line 0, got %+v", def1)
		}
		missesAfter1 := srv.CacheMisses
		hitsAfter1 := srv.CacheHits

		// Second lookup must hit disk module cache (no new miss, hit count increases for both mainURI and disk_mod.fml).
		def2 := srv.computeDefinition(mainURI, lspPosition{Line: 1, Character: 10})
		if def2 == nil || def2.Range.Start.Line != 0 {
			t.Fatalf("expected cached definition on line 0, got %+v", def2)
		}
		if len(srv.diskDocCache) != 1 {
			t.Fatalf("ST-19: expected 1 entry in diskDocCache, got %d", len(srv.diskDocCache))
		}
		if srv.CacheMisses != missesAfter1 || srv.CacheHits != hitsAfter1+2 {
			t.Fatalf("ST-19: expected disk module cache hit (misses=%d->%d, hits=%d->%d)",
				missesAfter1, srv.CacheMisses, hitsAfter1, srv.CacheHits)
		}

		// Update file on disk with a newer mtime -> cache must refresh and reflect line 2.
		newModSrc := "\n\nlet compute x = x + 99\n"
		if err := os.WriteFile(modPath, []byte(newModSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		future := time.Now().Add(2 * time.Second)
		if err := os.Chtimes(modPath, future, future); err != nil {
			t.Fatal(err)
		}
		def3 := srv.computeDefinition(mainURI, lspPosition{Line: 1, Character: 10})
		if def3 == nil || def3.Range.Start.Line != 2 {
			t.Fatalf("ST-19: expected refreshed definition on line 2 after mtime update, got %+v", def3)
		}
	})

	t.Run("codeAction_targets_offending_match_not_last_pipe", func(t *testing.T) {
		doc := strings.Join([]string{
			"type Color = Red | Green | Blue",
			"let name c =",
			"    match c with",
			"    | Red -> \"red\"",
			"    | Green -> \"green\"",
			"let flag b =",
			"    match b with",
			"    | true -> 1",
			"    | false -> 2",
		}, "\n") + "\n"

		var out bytes.Buffer
		srv := NewLSPServer(&out)
		uri := "file:///two_matches.fml"
		srv.Docs[uri] = doc

		acts := srv.computeCodeActions(uri, lspRange{
			Start: lspPosition{Line: 2, Character: 4},
			End:   lspPosition{Line: 4, Character: 20},
		})
		var fix *lspCodeAction
		for i := range acts {
			if acts[i].Kind == "quickfix" && strings.Contains(acts[i].Title, "Blue") {
				fix = &acts[i]
				break
			}
		}
		if fix == nil || fix.Edit == nil || len(fix.Edit.Changes[uri]) == 0 {
			t.Fatalf("ST-19: expected quickfix adding Blue, got %+v", acts)
		}
		ed := fix.Edit.Changes[uri][0]
		// Offending match ends on line 4 (`| Green -> "green"`), so insertion MUST be at line 5, NOT line 9!
		if ed.Range.Start.Line != 5 {
			t.Fatalf("ST-19: expected missing arm inserted at line 5 (end of offending match), got line %d (text=%q)",
				ed.Range.Start.Line, ed.NewText)
		}
		if !strings.Contains(ed.NewText, `| Blue -> ""`) {
			t.Fatalf("ST-19: expected string default RHS inferred from offending match, got %q", ed.NewText)
		}

		// Also verify Option match #1 missing `None` is not fooled by `| None` in a later match #2.
		optDoc := strings.Join([]string{
			"let first o =",
			"    match o with",
			"    | Some v -> v",
			"let second o =",
			"    match o with",
			"    | Some v -> v",
			"    | None -> 0",
		}, "\n") + "\n"
		optURI := "file:///two_option_matches.fml"
		srv.Docs[optURI] = optDoc
		optActs := srv.computeCodeActions(optURI, lspRange{
			Start: lspPosition{Line: 1, Character: 4},
			End:   lspPosition{Line: 2, Character: 17},
		})
		foundNoneFix := false
		for _, a := range optActs {
			if a.Kind == "quickfix" && strings.Contains(a.Title, "None") && a.Edit != nil {
				eds := a.Edit.Changes[optURI]
				if len(eds) == 1 && eds[0].Range.Start.Line == 3 && strings.Contains(eds[0].NewText, "| None ->") {
					foundNoneFix = true
				}
			}
		}
		if !foundNoneFix {
			t.Fatalf("ST-19: expected quickfix adding None at line 3 for first Option match, got %+v", optActs)
		}
	})

	t.Run("rename_rejects_keywords_and_invalid_identifiers", func(t *testing.T) {
		var out bytes.Buffer
		srv := NewLSPServer(&out)
		uri := "file:///ren.fml"
		srv.Docs[uri] = "let alpha = 1\nlet beta = alpha + 2\n"

		badNames := []string{"", "   ", "let", "match", "if", "true", "Some", "123", "foo bar", "a+b", "_"}
		for _, bad := range badNames {
			if ed := srv.computeRename(uri, lspPosition{Line: 0, Character: 5}, bad); ed != nil {
				t.Fatalf("ST-19: computeRename should reject invalid newName %q, got %+v", bad, ed)
			}
		}

		// Over JSON-RPC, invalid newName must return -32602 error.
		out.Reset()
		srv.HandleJSONRPC([]byte(fmt.Sprintf(
			`{"jsonrpc":"2.0","id":7,"method":"textDocument/rename","params":{"textDocument":{"uri":%q},"position":{"line":0,"character":5},"newName":"let"}}`,
			uri,
		)))
		frames := parseLSPFrames(t, out.Bytes())
		if len(frames) != 1 {
			t.Fatalf("expected 1 response frame, got %d", len(frames))
		}
		errObj, ok := frames[0]["error"].(map[string]any)
		if !ok || int(errObj["code"].(float64)) != -32602 {
			t.Fatalf("ST-19: expected -32602 error for keyword rename, got %+v", frames[0])
		}
	})

	t.Run("hover_works_with_partial_info_on_inferErr", func(t *testing.T) {
		var out bytes.Buffer
		srv := NewLSPServer(&out)
		uri := "file:///partial_hover.fml"
		srv.Docs[uri] = "let validVal = 42\nlet broken = 1 + \"oops\"\n"

		h := srv.computeHover(uri, lspPosition{Line: 0, Character: 6})
		if !strings.Contains(h, "val validVal : int") {
			t.Fatalf("ST-19: expected hover on validVal to succeed despite later inferErr, got %q", h)
		}
	})
}

// ST-20: REPL AST-based persistence and lexer-based multiline detection.
func TestWP11_ST20_REPLPersistenceAndMultiline(t *testing.T) {
	t.Run("let_in_not_persisted_and_comments_class_use_persisted", func(t *testing.T) {
		var out bytes.Buffer
		sess := NewSession(&out)

		// 1. `let .. in` expression must NOT be persisted in history.
		res, err := sess.EvalLine("let tmp = 10 in tmp + 5")
		if err != nil {
			t.Fatalf("EvalLine let..in failed: %v", err)
		}
		if !strings.Contains(res, "val it : int = 15") {
			t.Fatalf("ST-20: expected `val it : int = 15`, got %q", res)
		}
		if len(sess.History) != 0 {
			t.Fatalf("ST-20: let..in must NOT be persisted in History, got %v", sess.History)
		}

		// 2. Leading comment before `let` MUST be persisted.
		if _, err := sess.EvalLine("// define x\nlet x = 40"); err != nil {
			t.Fatalf("EvalLine commented let failed: %v", err)
		}
		res, err = sess.EvalLine("x + 2")
		if err != nil || !strings.Contains(res, "42") {
			t.Fatalf("ST-20: expected commented `let x = 40` to persist, got res=%q err=%v", res, err)
		}

		// 3. Block comment before `let` MUST be persisted.
		if _, err := sess.EvalLine("(* doc *) let y = 7"); err != nil {
			t.Fatalf("EvalLine block-commented let failed: %v", err)
		}
		res, err = sess.EvalLine("y * 6")
		if err != nil || !strings.Contains(res, "42") {
			t.Fatalf("ST-20: expected block-commented `let y = 7` to persist, got res=%q err=%v", res, err)
		}

		// 4. `use` binding MUST be persisted.
		if _, err := sess.EvalLine("use u = 100"); err != nil {
			t.Fatalf("EvalLine use failed: %v", err)
		}
		res, err = sess.EvalLine("u + 1")
		if err != nil || !strings.Contains(res, "101") {
			t.Fatalf("ST-20: expected `use u = 100` to persist, got res=%q err=%v", res, err)
		}

		// 5. Class declaration MUST be persisted.
		classDecl := "type Box(v: int) =\n    member this.Get () = v"
		if _, err := sess.EvalLine(classDecl); err != nil {
			t.Fatalf("EvalLine class failed: %v", err)
		}
		res, err = sess.EvalLine("let b = Box 7\nb.Get ()")
		if err != nil || !strings.Contains(res, "7") {
			t.Fatalf("ST-20: expected class Box to persist, got res=%q err=%v", res, err)
		}
	})

	t.Run("multiline_lexer_handles_slashes_and_quotes_in_strings", func(t *testing.T) {
		completeInputs := []string{
			`let s = "a = // b"`,
			`let url = "https://example.com/a = b"`,
			`let q = '"'`,
			`let raw = @"path\"`,
		}
		for _, in := range completeInputs {
			if isIncompleteREPLInput(in) {
				t.Fatalf("ST-20: expected isIncompleteREPLInput(%q) == false", in)
			}
		}
		// Comment ending with `// ;;` must NOT be treated as a `;;` terminator.
		if endsWithDoubleSemi("let f x =\n    // ;;\n    x + 1") {
			t.Fatalf("ST-20: comment ending with ;; must not trigger endsWithDoubleSemi")
		}
		if endsWithDoubleSemi("let f x =\n    // ;;") {
			t.Fatalf("ST-20: trailing comment // ;; must not trigger endsWithDoubleSemi")
		}

		// Interactive session must evaluate `let s = "a = // b"` immediately without entering continuation prompt.
		input := "let s = \"a = // b\"\ns\n:quit\n"
		var out bytes.Buffer
		if err := RunInteractive(strings.NewReader(input), &out); err != nil {
			t.Fatalf("RunInteractive failed: %v", err)
		}
		got := out.String()
		if strings.Contains(got, "   | ") {
			t.Fatalf("ST-20: `let s = \"a = // b\"` should not trigger multiline continuation, got:\n%s", got)
		}
		if !strings.Contains(got, "a = // b") {
			t.Fatalf("ST-20: expected evaluated string in output, got:\n%s", got)
		}
	})
}

// FE-19: parser.ParseFile / ParseSourceInDir must surface fml.toml manifest errors instead of swallowing them.
func TestWP11_FE19_ParserSurfacesManifestErrors(t *testing.T) {
	dir := t.TempDir()
	srcDir := filepath.Join(dir, "src")
	if err := os.MkdirAll(srcDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "fml.toml"), []byte("[package]\nname = \"a\"\nname = \"b\"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	mainPath := filepath.Join(srcDir, "main.fml")
	if err := os.WriteFile(mainPath, []byte("let x = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, _, err := parser.ParseFile(mainPath, nil); err == nil || !strings.Contains(err.Error(), "fml.toml") {
		t.Fatalf("FE-19: expected ParseFile to surface fml.toml error, got %v", err)
	}
	if _, _, err := parser.ParseSourceInDir([]byte("let x = 1\n"), srcDir, nil); err == nil || !strings.Contains(err.Error(), "fml.toml") {
		t.Fatalf("FE-19: expected ParseSourceInDir to surface fml.toml error, got %v", err)
	}
}
