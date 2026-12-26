package repl

import (
	"bytes"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"time"
	"unicode/utf8"

	"fml/internal/ast"
	"fml/internal/lexer"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

type diskSymbolCacheEntry struct {
	modTime time.Time
	size    int64
	symbols []lspWorkspaceSymbol
}

var openCompletionRe = regexp.MustCompile(`^\s*open\s+([A-Za-z_][A-Za-z0-9_.]*)?$`)

var fmlCompletionKeywords = []string{
	"let", "let rec", "let mutable", "use", "fn", "match", "with", "when",
	"if", "then", "else", "elif", "type", "module", "open", "namespace",
	"sig", "end", "val", "member", "abstract", "override", "inherit", "new",
	"try", "finally", "raise", "exception", "for", "in", "to", "downto", "do",
	"while", "async", "task", "seq", "return", "yield", "true", "false", "not",
}

// resilientDocAnalysis returns a parsed & type-checked analysis for uri,
// falling back to a sanitized buffer with the incomplete cursor line stubbed
// out so completion and signature help keep working mid-edit.
func (s *LSPServer) resilientDocAnalysis(uri, text string, cursorLine int) *lspDocAnalysis {
	if ent := s.getDocAnalysis(uri); ent != nil && ent.parseErr == nil && ent.parser != nil && ent.checker != nil {
		return ent
	}
	lines := strings.Split(text, "\n")
	if cursorLine >= 0 && cursorLine < len(lines) {
		// Try replacing the incomplete cursor line with `()` (keeping indent).
		sanitized := make([]string, len(lines))
		copy(sanitized, lines)
		indent := leadingSpaces(lines[cursorLine])
		sanitized[cursorLine] = indent + "()"
		if ent := analyzeDocumentText(uri, strings.Join(sanitized, "\n"), 0); ent != nil && ent.parseErr == nil {
			return ent
		}
		// Try truncating to preceding lines only.
		if cursorLine > 0 {
			prior := strings.Join(lines[:cursorLine], "\n") + "\n"
			if ent := analyzeDocumentText(uri, prior, 0); ent != nil && ent.parseErr == nil {
				return ent
			}
		}
	}
	return s.getDocAnalysis(uri)
}

func leadingSpaces(line string) string {
	i := 0
	for i < len(line) && (line[i] == ' ' || line[i] == '\t') {
		i++
	}
	return line[:i]
}

func (s *LSPServer) computeCompletion(uri string, pos lspPosition) []lspCompletionItem {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	lines := strings.Split(text, "\n")
	var linePrefix string
	if pos.Line >= 0 && pos.Line < len(lines) {
		line := lines[pos.Line]
		byteOff := utf16ColToUTF8ByteOffset(line, pos.Character)
		linePrefix = line[:byteOff]
	}

	ent := s.resilientDocAnalysis(uri, text, pos.Line)
	var arena *ast.Arena
	var chk *types.Checker
	if ent != nil && ent.parser != nil && ent.checker != nil {
		arena = ent.parser.Arena
		chk = ent.checker
	} else {
		arena = ast.NewArena(64, 64, nil)
		chk = types.NewChecker(arena, nil)
	}

	// 1. `open <prefix>` module name completion (stdlib + workspace + fml.toml roots/deps).
	if m := openCompletionRe.FindStringSubmatch(linePrefix); len(m) == 2 {
		modPrefix := m[1]
		return s.completeOpenModules(uri, arena, chk, modPrefix)
	}

	// 2. Dot-triggered completion (`Module.prefix` or `recordVar.prefix` or `obj.prefix`).
	if m := dotCompletionRe.FindStringSubmatch(linePrefix); len(m) == 3 {
		recvName := m[1]
		memPrefix := m[2]
		return s.completeDotMembers(uri, ent, arena, chk, recvName, memPrefix)
	}

	// 3. General identifier / module / constructor / type / keyword completion.
	var identPrefix string
	if m := identCompletionRe.FindStringSubmatch(linePrefix); len(m) == 2 {
		identPrefix = m[1]
	}

	seen := make(map[string]bool)
	var items []lspCompletionItem
	addItem := func(label string, kind int, detail, sortGroup string) {
		if label == "" || seen[label] || !strings.HasPrefix(label, identPrefix) {
			return
		}
		seen[label] = true
		items = append(items, lspCompletionItem{
			Label:    label,
			Kind:     kind,
			Detail:   detail,
			SortText: sortGroup + "_" + label,
		})
	}

	// Local & document declarations first (highest priority).
	if ent != nil && ent.parser != nil {
		for id := 1; id < len(ent.parser.Arena.Nodes); id++ {
			n := ent.parser.Arena.Nodes[id]
			if n.Data == 0 {
				continue
			}
			name := ent.parser.Arena.Strings.String(token.StringID(n.Data))
			if name == "" || strings.HasPrefix(name, "__") {
				continue
			}
			var detail string
			if ent.checker != nil && id < len(ent.checker.NodeTypes) && ent.checker.NodeTypes[id] != types.NoType {
				detail = ent.checker.Types.Format(ent.checker.NodeTypes[id])
			}
			switch n.Kind {
			case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
				kind := 6 // Variable
				if n.Op == 0 && ast.NodeID(n.Left) != ast.NoNode && ent.parser.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
					kind = 3 // Function
				}
				addItem(name, kind, detail, "1")
			case ast.KindModule, ast.KindFunctor:
				addItem(name, 9, "module "+name, "1")
			case ast.KindDUCase, ast.KindExceptionDecl:
				addItem(name, 20, detail, "2")
			case ast.KindRecordType, ast.KindDUType, ast.KindTypeAlias, ast.KindClass, ast.KindInterface, ast.KindSig:
				addItem(name, 22, "type "+name, "2")
			}
		}
	}

	// Stdlib & top-level scope symbols + modules.
	for symID, b := range chk.Scopes[0] {
		fullName := arena.Strings.String(symID)
		if idx := strings.IndexByte(fullName, '.'); idx > 0 {
			modName := fullName[:idx]
			addItem(modName, 9, "module "+modName, "3")
			continue
		}
		ty := chk.Types.Find(b.Scheme.Body)
		kind := 6
		if ty != types.NoType && int(ty) < len(chk.Types.Nodes) && chk.Types.Nodes[ty].Kind == types.TyArrow {
			kind = 3
		}
		addItem(fullName, kind, chk.Types.Format(b.Scheme.Body), "3")
	}

	// Constructors from type-checker (including Some/None/Ok/Error and opened DU constructors).
	for ctorID, info := range chk.Constructors {
		detail := chk.Types.Format(info.ADTType)
		if info.Payload != types.NoType {
			detail = chk.Types.Format(info.Payload) + " -> " + detail
		}
		addItem(arena.Strings.String(ctorID), 20, detail, "2")
	}

	// Keywords (only when prefix is non-empty or general completion requested).
	for _, kw := range fmlCompletionKeywords {
		addItem(kw, 14, "keyword", "4")
	}

	sort.Slice(items, func(i, j int) bool {
		if items[i].SortText != items[j].SortText {
			return items[i].SortText < items[j].SortText
		}
		return items[i].Label < items[j].Label
	})
	return items
}

func (s *LSPServer) completeOpenModules(uri string, arena *ast.Arena, chk *types.Checker, modPrefix string) []lspCompletionItem {
	seen := make(map[string]bool)
	var items []lspCompletionItem
	add := func(name, detail string) {
		if name == "" || seen[name] || !strings.HasPrefix(strings.ToLower(name), strings.ToLower(modPrefix)) {
			return
		}
		seen[name] = true
		items = append(items, lspCompletionItem{
			Label:  name,
			Kind:   9, // Module
			Detail: detail,
		})
	}

	// 1. Stdlib modules.
	for symID := range chk.Scopes[0] {
		full := arena.Strings.String(symID)
		if idx := strings.IndexByte(full, '.'); idx > 0 {
			add(full[:idx], "stdlib module")
		}
	}
	// 2. Local declared modules.
	for modID := range chk.Functors.Modules {
		add(arena.Strings.String(modID), "module")
	}
	// 3. Sibling / fml.toml source-root & dependency modules on disk (cached).
	if local := uriToLocalPath(uri); local != "" {
		cleanLocal := filepath.Clean(local)
		scanDir := func(dir, prefix string) {
			files := s.getDirFMLFiles(dir)
			for _, name := range files {
				if strings.HasSuffix(name, "_test.fml") {
					continue
				}
				stem := strings.TrimSuffix(name, ".fml")
				if filepath.Join(dir, name) == cleanLocal {
					continue
				}
				if prefix != "" {
					if stem == "lib" || stem == "mod" {
						add(prefix, "package dependency")
					} else {
						add(prefix+"."+stem, "dependency module")
					}
				} else {
					add(stem, "project module")
				}
			}
		}
		localDir := filepath.Dir(cleanLocal)
		scanDir(localDir, "")
		if paths, _ := s.getProjectPaths(localDir); paths != nil {
			for _, sd := range paths.SearchDirs {
				scanDir(sd, "")
			}
			for depName, dirs := range paths.DepDirs {
				add(depName, "package dependency")
				for _, dd := range dirs {
					scanDir(dd, depName)
				}
			}
		}
	}

	sort.Slice(items, func(i, j int) bool {
		return items[i].Label < items[j].Label
	})
	return items
}

func (s *LSPServer) completeDotMembers(uri string, ent *lspDocAnalysis, arena *ast.Arena, chk *types.Checker, recvName, memPrefix string) []lspCompletionItem {
	seen := make(map[string]bool)
	var items []lspCompletionItem
	add := func(label string, kind int, detail string) {
		if label == "" || seen[label] || !strings.HasPrefix(label, memPrefix) {
			return
		}
		seen[label] = true
		items = append(items, lspCompletionItem{
			Label:  label,
			Kind:   kind,
			Detail: detail,
		})
	}

	// 1. Stdlib & flattened qualified scope entries (`List.map`, `Math.sqrt`, etc.).
	prefix := recvName + "."
	for symID, b := range chk.Scopes[0] {
		fullName := arena.Strings.String(symID)
		if strings.HasPrefix(fullName, prefix) {
			member := strings.TrimPrefix(fullName, prefix)
			if !strings.Contains(member, ".") {
				kind := 6
				ty := chk.Types.Find(b.Scheme.Body)
				if ty != types.NoType && int(ty) < len(chk.Types.Nodes) && chk.Types.Nodes[ty].Kind == types.TyArrow {
					kind = 3
				}
				add(member, kind, chk.Types.Format(b.Scheme.Body))
			}
		}
	}

	// 2. User-defined or opened module exports (`module Math = ...`).
	modSym := arena.Strings.InternString(recvName)
	if modDef, ok := chk.Functors.Modules[modSym]; ok {
		for symID, scheme := range modDef.Exports {
			name := arena.Strings.String(symID)
			kind := 6
			ty := chk.Types.Find(scheme.Body)
			if ty != types.NoType && int(ty) < len(chk.Types.Nodes) && chk.Types.Nodes[ty].Kind == types.TyArrow {
				kind = 3
			}
			add(name, kind, chk.Types.Format(scheme.Body))
		}
	}

	// 3. External file / workspace / fml.toml module lookup if not yet opened.
	if len(items) == 0 {
		if _, modEnt := s.findModuleDocAnalysis(uri, recvName); modEnt != nil && modEnt.parser != nil && modEnt.checker != nil {
			for id := 1; id < len(modEnt.parser.Arena.Nodes); id++ {
				n := modEnt.parser.Arena.Nodes[id]
				if (n.Kind == ast.KindLet || n.Kind == ast.KindLetRec || n.Kind == ast.KindLetMutable) && n.Data != 0 {
					name := modEnt.parser.Arena.Strings.String(token.StringID(n.Data))
					var detail string
					if id < len(modEnt.checker.NodeTypes) && modEnt.checker.NodeTypes[id] != types.NoType {
						detail = modEnt.checker.Types.Format(modEnt.checker.NodeTypes[id])
					}
					kind := 6
					if n.Op == 0 && ast.NodeID(n.Left) != ast.NoNode && modEnt.parser.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
						kind = 3
					}
					add(name, kind, detail)
				}
			}
		}
	}

	// 4. Record field / class / type-extension member completion for typed variable receiver!
	var recvTy types.TypeID = types.NoType
	if b, ok := chk.Scopes[0][modSym]; ok {
		recvTy = chk.Types.Find(b.Scheme.Body)
	}
	if recvTy == types.NoType && ent != nil && ent.parser != nil && ent.checker != nil {
		for id := len(ent.parser.Arena.Nodes) - 1; id >= 1; id-- {
			n := ent.parser.Arena.Nodes[id]
			if (n.Kind == ast.KindLet || n.Kind == ast.KindLetRec || n.Kind == ast.KindLetMutable || n.Kind == ast.KindUse || n.Kind == ast.KindLambda) && n.Data != 0 {
				if ent.parser.Arena.Strings.String(token.StringID(n.Data)) == recvName {
					if id < len(ent.checker.NodeTypes) && ent.checker.NodeTypes[id] != types.NoType {
						recvTy = ent.checker.Types.Find(ent.checker.NodeTypes[id])
						break
					}
				}
			}
		}
	}
	if recvTy != types.NoType && int(recvTy) < len(chk.Types.Nodes) {
		tn := chk.Types.Nodes[recvTy]
		if tn.Kind == types.TyRecord {
			for fID, fTy := range chk.Types.RowFields[recvTy] {
				fName := arena.Strings.String(fID)
				add(fName, 5, chk.Types.Format(fTy)) // Field
			}
		}
		// Check type extensions / methods declared on the receiver's type name.
		if tn.Name != token.NoString {
			typePrefix := arena.Strings.String(tn.Name) + "."
			for symID, b := range chk.Scopes[0] {
				full := arena.Strings.String(symID)
				if strings.HasPrefix(full, typePrefix) {
					add(strings.TrimPrefix(full, typePrefix), 2, chk.Types.Format(b.Scheme.Body)) // Method
				}
			}
		}
	}

	sort.Slice(items, func(i, j int) bool {
		return items[i].Label < items[j].Label
	})
	return items
}

// extractActiveCallContext inspects linePrefix up to the cursor and isolates the
// innermost active call expression (supporting nested parentheses and `|>` pipes).
func extractActiveCallContext(linePrefix string) (fnName string, activeParam int, inTupleParen bool) {
	// Walk backward to find the innermost unclosed '(' if any.
	depth := 0
	openParen := -1
	inStr := false
	for i := len(linePrefix) - 1; i >= 0; i-- {
		ch := linePrefix[i]
		if ch == '"' && (i == 0 || linePrefix[i-1] != '\\') {
			inStr = !inStr
			continue
		}
		if inStr {
			continue
		}
		switch ch {
		case ')':
			depth++
		case '(':
			if depth == 0 {
				openParen = i
				goto foundParen
			}
			depth--
		}
	}
foundParen:
	segment := linePrefix
	if openParen >= 0 {
		inside := linePrefix[openParen+1:]
		before := strings.TrimRight(linePrefix[:openParen], " \t")
		// Check if `fn (arg1, arg2` tuple-call style: no spaces inside before first comma or inside is empty/comma-separated
		// AND there's a callable identifier right before `(`.
		insideTokens := splitCallTokens(inside)
		if len(insideTokens) == 0 || strings.Contains(inside, ",") {
			// Check for preceding function name (e.g. `addPair (1, ` or `f (`).
			beforeSeg := before
			if eqIdx := strings.LastIndex(beforeSeg, "="); eqIdx >= 0 && (eqIdx == 0 || beforeSeg[eqIdx-1] != '=') {
				beforeSeg = beforeSeg[eqIdx+1:]
			}
			if pipeIdx := strings.LastIndex(beforeSeg, "|>"); pipeIdx >= 0 {
				beforeSeg = beforeSeg[pipeIdx+2:]
			}
			bToks := splitCallTokens(beforeSeg)
			if len(bToks) > 0 {
				cand := bToks[len(bToks)-1]
				if isLikelyCallableToken(cand) && (strings.Contains(inside, ",") || len(insideTokens) == 0) {
					commas := countTopLevelCommas(inside)
					return cand, commas, true
				}
			}
		}
		// Otherwise the call itself is INSIDE the open parens: e.g. `outer (inner a `
		segment = inside
	}

	if eqIdx := strings.LastIndex(segment, "="); eqIdx >= 0 && (eqIdx == 0 || segment[eqIdx-1] != '=') {
		segment = segment[eqIdx+1:]
	}
	if pipeIdx := strings.LastIndex(segment, "|>"); pipeIdx >= 0 {
		segment = segment[pipeIdx+2:]
	}
	if arrowIdx := strings.LastIndex(segment, "->"); arrowIdx >= 0 {
		segment = segment[arrowIdx+2:]
	}

	tokens := splitCallTokens(segment)
	if len(tokens) == 0 {
		return "", 0, false
	}
	fn := tokens[0]
	active := len(tokens) - 1
	if len(segment) > 0 && segment[len(segment)-1] != ' ' && segment[len(segment)-1] != '\t' && len(tokens) > 1 {
		active = len(tokens) - 2
	}
	if active < 0 {
		active = 0
	}
	return fn, active, false
}

func isLikelyCallableToken(tok string) bool {
	if tok == "" {
		return false
	}
	c := tok[0]
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
}

func countTopLevelCommas(s string) int {
	depth := 0
	inStr := false
	count := 0
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if ch == '"' && (i == 0 || s[i-1] != '\\') {
			inStr = !inStr
			continue
		}
		if inStr {
			continue
		}
		switch ch {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case ',':
			if depth == 0 {
				count++
			}
		}
	}
	return count
}

func (s *LSPServer) computeSignatureHelp(uri string, pos lspPosition) *lspSignatureHelp {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	lines := strings.Split(text, "\n")
	if pos.Line < 0 || pos.Line >= len(lines) {
		return nil
	}
	line := lines[pos.Line]
	byteOff := utf16ColToUTF8ByteOffset(line, pos.Character)
	prefix := line[:byteOff]

	fnName, activeParam, inTupleParen := extractActiveCallContext(prefix)
	if fnName == "" {
		return nil
	}

	ent := s.resilientDocAnalysis(uri, text, pos.Line)
	var arena *ast.Arena
	var chk *types.Checker
	if ent != nil && ent.parser != nil && ent.checker != nil {
		arena = ent.parser.Arena
		chk = ent.checker
	} else {
		arena = ast.NewArena(64, 64, nil)
		chk = types.NewChecker(arena, nil)
	}

	// Resolve function type from top-level scope, user module exports, or local AST bindings.
	var fnTy types.TypeID = types.NoType
	symID := arena.Strings.InternString(fnName)
	if b, found := chk.Scopes[0][symID]; found {
		fnTy = chk.Types.Find(b.Scheme.Body)
	}
	if fnTy == types.NoType && strings.Contains(fnName, ".") {
		dotIdx := strings.LastIndexByte(fnName, '.')
		modName := fnName[:dotIdx]
		memName := fnName[dotIdx+1:]
		if modDef, ok := chk.Functors.Modules[arena.Strings.InternString(modName)]; ok {
			if scheme, ok := modDef.Exports[arena.Strings.InternString(memName)]; ok {
				fnTy = chk.Types.Find(scheme.Body)
			}
		}
		if fnTy == types.NoType {
			if _, modEnt := s.findModuleDocAnalysis(uri, modName); modEnt != nil && modEnt.parser != nil && modEnt.checker != nil {
				msym := modEnt.parser.Arena.Strings.InternString(memName)
				if b, found := modEnt.checker.Scopes[0][msym]; found {
					arena = modEnt.parser.Arena
					chk = modEnt.checker
					fnTy = chk.Types.Find(b.Scheme.Body)
					ent = modEnt
				}
			}
		}
	}
	if fnTy == types.NoType && ent != nil && ent.parser != nil && ent.checker != nil {
		for id := len(ent.parser.Arena.Nodes) - 1; id >= 1; id-- {
			n := ent.parser.Arena.Nodes[id]
			if (n.Kind == ast.KindLet || n.Kind == ast.KindLetRec) && n.Data != 0 {
				if ent.parser.Arena.Strings.String(token.StringID(n.Data)) == fnName {
					if id < len(ent.checker.NodeTypes) && ent.checker.NodeTypes[id] != types.NoType {
						fnTy = ent.checker.Types.Find(ent.checker.NodeTypes[id])
						break
					}
				}
			}
		}
	}
	if fnTy == types.NoType {
		return nil
	}

	// Extract optional AST parameter names for user-defined functions.
	var paramNames []string
	if ent != nil && ent.parser != nil {
		targetName := fnName
		if dot := strings.LastIndexByte(fnName, '.'); dot >= 0 {
			targetName = fnName[dot+1:]
		}
		for id := 1; id < len(ent.parser.Arena.Nodes); id++ {
			n := ent.parser.Arena.Nodes[id]
			if (n.Kind == ast.KindLet || n.Kind == ast.KindLetRec) && n.Data != 0 && n.Op == 0 {
				if ent.parser.Arena.Strings.String(token.StringID(n.Data)) == targetName {
					cur := ast.NodeID(n.Left)
					for cur != ast.NoNode && ent.parser.Arena.Get(cur).Kind == ast.KindLambda {
						ln := ent.parser.Arena.Get(cur)
						pName := ent.parser.Arena.Strings.String(token.StringID(ln.Data))
						if strings.HasPrefix(pName, "__") {
							pName = ""
						}
						paramNames = append(paramNames, pName)
						cur = ast.NodeID(ln.Right)
					}
					break
				}
			}
		}
	}

	var params []lspParameterInformation
	curr := fnTy
	paramIdx := 0
	for int(curr) < len(chk.Types.Nodes) && chk.Types.Nodes[curr].Kind == types.TyArrow {
		n := chk.Types.Nodes[curr]
		argTy := chk.Types.Find(types.TypeID(n.Left))
		// If called with tuple parens `f (a, b`, expand first tuple arg into per-element params.
		if inTupleParen && paramIdx == 0 && int(argTy) < len(chk.Types.Nodes) && chk.Types.Nodes[argTy].Kind == types.TyTuple {
			tn := chk.Types.Nodes[argTy]
			for _, elemID := range chk.Types.Extra[tn.Left : tn.Left+tn.Right] {
				params = append(params, lspParameterInformation{Label: chk.Types.Format(elemID)})
			}
			break
		}
		paramTy := chk.Types.Format(argTy)
		label := paramTy
		if paramIdx < len(paramNames) && paramNames[paramIdx] != "" {
			label = paramNames[paramIdx] + ": " + paramTy
		}
		params = append(params, lspParameterInformation{Label: label})
		curr = chk.Types.Find(types.TypeID(n.Right))
		paramIdx++
	}
	if len(params) == 0 {
		return nil
	}
	if activeParam >= len(params) {
		activeParam = len(params) - 1
	}
	sigInfo := lspSignatureInformation{
		Label:           fmt.Sprintf("%s : %s", fnName, chk.Types.Format(fnTy)),
		Parameters:      params,
		ActiveParameter: activeParam,
	}
	return &lspSignatureHelp{
		Signatures:      []lspSignatureInformation{sigInfo},
		ActiveSignature: 0,
		ActiveParameter: activeParam,
	}
}

func (s *LSPServer) computeWorkspaceSymbols(query string) []lspWorkspaceSymbol {
	qLower := strings.ToLower(strings.TrimSpace(query))

	// 1. Collect open document URIs.
	openPaths := make(map[string]bool)
	var uris []string
	for uri := range s.Docs {
		uris = append(uris, uri)
		if lp := uriToLocalPath(uri); lp != "" {
			openPaths[filepath.Clean(lp)] = true
		}
	}
	sort.Strings(uris)

	type scoredSym struct {
		sym   lspWorkspaceSymbol
		score int
	}
	var results []scoredSym
	addSym := func(ws lspWorkspaceSymbol) {
		sc, ok := scoreWorkspaceSymbol(ws.Name, qLower)
		if !ok {
			return
		}
		results = append(results, scoredSym{sym: ws, score: sc})
	}

	for _, uri := range uris {
		for _, ws := range s.extractWorkspaceSymbolsFromText(uri, s.Docs[uri]) {
			addSym(ws)
		}
	}

	// 2. Discover workspace roots + fml.toml project directories for closed .fml files on disk.
	roots := s.collectWorkspaceSearchDirs()
	allDiskFiles := s.getWorkspaceDiskFiles(roots)

	if s.diskCache == nil {
		s.diskCache = make(map[string]*diskSymbolCacheEntry)
	}
	for _, fp := range allDiskFiles {
		if openPaths[fp] {
			continue
		}
		info, err := os.Stat(fp)
		if err != nil {
			delete(s.diskCache, fp)
			continue
		}
		var syms []lspWorkspaceSymbol
		if cached, ok := s.diskCache[fp]; ok && cached.size == info.Size() && cached.modTime.Equal(info.ModTime()) {
			syms = cached.symbols
		} else {
			raw, err := os.ReadFile(fp)
			if err != nil {
				continue
			}
			fileURI := localPathToURI(fp)
			syms = s.extractWorkspaceSymbolsFromText(fileURI, string(raw))
			s.diskCache[fp] = &diskSymbolCacheEntry{
				modTime: info.ModTime(),
				size:    info.Size(),
				symbols: syms,
			}
		}
		for _, ws := range syms {
			addSym(ws)
		}
	}

	sort.Slice(results, func(i, j int) bool {
		if results[i].score != results[j].score {
			return results[i].score < results[j].score
		}
		if results[i].sym.Name != results[j].sym.Name {
			return results[i].sym.Name < results[j].sym.Name
		}
		return results[i].sym.Location.URI < results[j].sym.Location.URI
	})

	out := make([]lspWorkspaceSymbol, len(results))
	for i := range results {
		out[i] = results[i].sym
	}
	return out
}

func (s *LSPServer) getWorkspaceDiskFiles(roots []string) []string {
	if len(roots) == 0 {
		return nil
	}
	if s.workspaceWalkCache != nil && len(s.workspaceWalkCache.roots) == len(roots) {
		sameRoots := true
		for i := range roots {
			if s.workspaceWalkCache.roots[i] != roots[i] {
				sameRoots = false
				break
			}
		}
		if sameRoots {
			valid := true
			for d, st := range s.workspaceWalkCache.dirStamps {
				info, err := os.Stat(d)
				if err != nil || !info.IsDir() || !st.matches(info) {
					valid = false
					break
				}
			}
			if valid {
				return s.workspaceWalkCache.files
			}
		}
	}

	now := time.Now()
	dirStamps := make(map[string]dirStamp)
	seenFiles := make(map[string]bool)
	var diskFiles []string
	const maxWorkspaceFiles = 512
	for _, rootDir := range roots {
		_ = filepath.WalkDir(rootDir, func(path string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				if d != nil && d.IsDir() {
					return filepath.SkipDir
				}
				return nil
			}
			if d.IsDir() {
				name := d.Name()
				if name != "." && (strings.HasPrefix(name, ".") || name == "node_modules" || name == "vendor") {
					return filepath.SkipDir
				}
				cleanDir := filepath.Clean(path)
				if _, recorded := dirStamps[cleanDir]; !recorded {
					if info, err := d.Info(); err == nil {
						dirStamps[cleanDir] = dirStamp{modTime: info.ModTime(), capturedAt: now}
					}
				}
				return nil
			}
			if strings.HasSuffix(d.Name(), ".fml") {
				clean := filepath.Clean(path)
				if !seenFiles[clean] {
					seenFiles[clean] = true
					diskFiles = append(diskFiles, clean)
					if len(diskFiles) >= maxWorkspaceFiles {
						return fs.SkipAll
					}
				}
			}
			return nil
		})
		if len(diskFiles) >= maxWorkspaceFiles {
			break
		}
	}
	sort.Strings(diskFiles)

	rootsCopy := make([]string, len(roots))
	copy(rootsCopy, roots)
	s.workspaceWalkCache = &workspaceWalkCacheEntry{
		roots:     rootsCopy,
		dirStamps: dirStamps,
		files:     diskFiles,
	}
	return diskFiles
}

func (s *LSPServer) collectWorkspaceSearchDirs() []string {
	seen := make(map[string]bool)
	checkedManifestDirs := make(map[string]bool)
	var dirs []string
	addDir := func(d string) {
		if d == "" {
			return
		}
		clean := filepath.Clean(d)
		if !seen[clean] {
			seen[clean] = true
			dirs = append(dirs, clean)
		}
	}
	addManifestForDir := func(dir string) {
		if dir == "" {
			return
		}
		clean := filepath.Clean(dir)
		if checkedManifestDirs[clean] {
			return
		}
		checkedManifestDirs[clean] = true
		if paths, _ := s.getProjectPaths(clean); paths != nil {
			for _, td := range paths.TrackedDirs {
				addDir(td)
			}
		}
	}
	for _, wr := range s.WorkspaceRoots {
		addDir(wr)
		addManifestForDir(wr)
	}
	for uri := range s.Docs {
		if lp := uriToLocalPath(uri); lp != "" {
			addManifestForDir(filepath.Dir(lp))
		}
	}
	sort.Strings(dirs)
	return dirs
}

func (s *LSPServer) extractWorkspaceSymbolsFromText(uri, text string) []lspWorkspaceSymbol {
	var openEnt *lspDocAnalysis
	var p *parser.Parser
	var root ast.NodeID
	if _, isOpen := s.Docs[uri]; isOpen {
		if ent := s.getDocAnalysis(uri); ent != nil && ent.parser != nil && ent.root != ast.NoNode {
			if ent.workspaceSymbolsReady {
				return ent.workspaceSymbols
			}
			openEnt = ent
			p = ent.parser
			root = ent.root
		}
	}
	if p == nil {
		var err error
		p, root, err = parser.ParseSource([]byte(text), nil)
		if err != nil && root == ast.NoNode {
			return nil
		}
	}
	if p == nil || root == ast.NoNode {
		return nil
	}

	var out []lspWorkspaceSymbol
	var walk func(nodeID ast.NodeID, container string)
	walk = func(nodeID ast.NodeID, container string) {
		if nodeID == ast.NoNode || int(nodeID) >= len(p.Arena.Nodes) {
			return
		}
		n := p.Arena.Get(nodeID)
		switch n.Kind {
		case ast.KindProgram, ast.KindBlock:
			for _, ch := range p.Arena.ExtraSlice(n.Left, n.Right) {
				walk(ast.NodeID(ch), container)
			}
		case ast.KindAttr:
			walk(ast.NodeID(n.Left), container)
		case ast.KindModule, ast.KindFunctor:
			name := p.Arena.Strings.String(token.StringID(n.Data))
			if name != "" {
				out = append(out, lspWorkspaceSymbol{
					Name:          name,
					Kind:          2, // Module
					ContainerName: container,
					Location: lspLocation{
						URI:   uri,
						Range: tokenIdxRange(p.Source(), p.Tokens(), int(n.TokenIdx), name),
					},
				})
			}
			nextContainer := name
			if container != "" && name != "" {
				nextContainer = container + "." + name
			}
			if n.Kind == ast.KindModule {
				walk(ast.NodeID(n.Left), nextContainer)
			} else {
				walk(ast.NodeID(n.Right), nextContainer)
			}
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			name := p.Arena.Strings.String(token.StringID(n.Data))
			if name != "" && !strings.HasPrefix(name, "__") {
				kind := 13 // Variable
				if n.Op == 0 && ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
					kind = 12 // Function
				}
				out = append(out, lspWorkspaceSymbol{
					Name:          name,
					Kind:          kind,
					ContainerName: container,
					Location: lspLocation{
						URI:   uri,
						Range: tokenIdxRange(p.Source(), p.Tokens(), int(n.TokenIdx), name),
					},
				})
			}
			if n.Kind == ast.KindLetRec && n.Right != 0 && p.Arena.Get(ast.NodeID(n.Right)).Kind == ast.KindLetRec {
				walk(ast.NodeID(n.Right), container)
			}
		case ast.KindRecordType, ast.KindDUType, ast.KindTypeAlias, ast.KindMeasure, ast.KindClass, ast.KindInterface, ast.KindSig, ast.KindExceptionDecl:
			name := p.Arena.Strings.String(token.StringID(n.Data))
			if name != "" {
				kind := 23 // Struct / Type
				switch n.Kind {
				case ast.KindDUType:
					kind = 10 // Enum
				case ast.KindClass:
					kind = 5 // Class
				case ast.KindInterface, ast.KindSig:
					kind = 11 // Interface
				case ast.KindExceptionDecl:
					kind = 22 // EnumMember
				}
				out = append(out, lspWorkspaceSymbol{
					Name:          name,
					Kind:          kind,
					ContainerName: container,
					Location: lspLocation{
						URI:   uri,
						Range: tokenIdxRange(p.Source(), p.Tokens(), int(n.TokenIdx), name),
					},
				})
			}
		}
	}
	walk(root, "")
	if openEnt != nil {
		openEnt.workspaceSymbols = out
		openEnt.workspaceSymbolsReady = true
	}
	return out
}

func scoreWorkspaceSymbol(name, qLower string) (int, bool) {
	if qLower == "" {
		return 0, true
	}
	nLower := strings.ToLower(name)
	if nLower == qLower {
		return 0, true
	}
	if strings.HasPrefix(nLower, qLower) {
		return 1, true
	}
	if strings.Contains(nLower, qLower) {
		return 2, true
	}
	// Fuzzy subsequence match (e.g. "aS" -> "addScore").
	qi := 0
	for i := 0; i < len(nLower) && qi < len(qLower); i++ {
		if nLower[i] == qLower[qi] {
			qi++
		}
	}
	if qi == len(qLower) {
		return 3, true
	}
	return 0, false
}

type rawSemanticToken struct {
	line    int
	col     int
	length  int
	tokType int
	tokMod  int
}

func (s *LSPServer) collectSemanticTokens(uri string) []rawSemanticToken {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	src := []byte(text)

	// Extract comments directly from raw source (`// ...` and `(* ... *)`).
	var out []rawSemanticToken
	out = append(out, scanCommentSemanticTokens(src)...)

	ent := s.getDocAnalysis(uri)
	var toks []token.Token
	var p *parser.Parser
	var chk *types.Checker
	if ent != nil && ent.parseErr == nil && ent.parser != nil {
		p = ent.parser
		chk = ent.checker
		toks = p.Tokens()
	} else {
		// Graceful lexer-only fallback so highlighting stays alive while typing.
		lex := lexer.New(src, nil)
		toks = lex.ScanAll()
	}

	typeSyms := make(map[token.StringID]bool)
	ctorSyms := make(map[token.StringID]bool)
	funcSyms := make(map[token.StringID]bool)
	paramSyms := make(map[token.StringID]bool)
	modSyms := make(map[token.StringID]bool)
	mutableSyms := make(map[token.StringID]bool)
	paramTokIdxs := make(map[int]bool)
	declTokIdxs := make(map[int]bool)

	if p != nil {
		for _, builtinTy := range []string{"int", "float", "string", "bool", "unit", "list", "array", "option", "Result", "Map", "Set", "Dict", "StringBuilder", "Chan", "SelectCase", "Seq", "Async"} {
			typeSyms[p.Arena.Strings.InternString(builtinTy)] = true
		}
		if chk != nil {
			for cID := range chk.Constructors {
				ctorSyms[cID] = true
			}
			for symID, b := range chk.Scopes[0] {
				full := p.Arena.Strings.String(symID)
				if idx := strings.IndexByte(full, '.'); idx > 0 {
					modSyms[p.Arena.Strings.InternString(full[:idx])] = true
				}
				ty := chk.Types.Find(b.Scheme.Body)
				if ty != types.NoType && int(ty) < len(chk.Types.Nodes) && chk.Types.Nodes[ty].Kind == types.TyArrow {
					funcSyms[symID] = true
				}
			}
			for mID := range chk.Functors.Modules {
				modSyms[mID] = true
			}
		}

		markDecl := func(sym token.StringID, tokIdx uint32) {
			if sym == token.NoString {
				return
			}
			name := p.Arena.Strings.String(sym)
			startIdx := int(tokIdx)
			for i := startIdx; i < len(toks) && i <= startIdx+6; i++ {
				if string(toks[i].Slice(src)) == name {
					declTokIdxs[i] = true
					break
				}
			}
		}

		for id := 1; id < len(p.Arena.Nodes); id++ {
			n := p.Arena.Nodes[id]
			sym := token.StringID(n.Data)
			switch n.Kind {
			case ast.KindRecordType, ast.KindDUType, ast.KindMeasure, ast.KindTypeIdent,
				ast.KindTypeAlias, ast.KindSig, ast.KindClass, ast.KindInterface, ast.KindTypeExt:
				if sym != token.NoString {
					typeSyms[sym] = true
				}
			case ast.KindDUCase, ast.KindExceptionDecl:
				if sym != token.NoString {
					ctorSyms[sym] = true
				}
			case ast.KindModule, ast.KindFunctor, ast.KindNamespace:
				if sym != token.NoString {
					modSyms[sym] = true
					markDecl(sym, n.TokenIdx)
				}
			case ast.KindOpen:
				if sym != token.NoString {
					modSyms[sym] = true
				}
			case ast.KindValDecl:
				if sym != token.NoString {
					markDecl(sym, n.TokenIdx)
					if ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindTypeArrow {
						funcSyms[sym] = true
					}
				}
			case ast.KindMember:
				if sym != token.NoString && token.TokenKind(n.Op) != token.TokenInherit {
					markDecl(sym, n.TokenIdx)
					if n.Flags&ast.FlagMutable != 0 {
						mutableSyms[sym] = true
					}
					if token.TokenKind(n.Op) != token.TokenVal && ast.NodeID(n.Left) != ast.NoNode {
						lk := p.Arena.Get(ast.NodeID(n.Left)).Kind
						if lk == ast.KindLambda || (n.Flags&ast.FlagAbstract != 0 && lk == ast.KindTypeArrow) {
							funcSyms[sym] = true
						}
					}
				}
			case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
				if sym != token.NoString {
					markDecl(sym, n.TokenIdx)
					if n.Kind == ast.KindLetMutable || n.Flags&ast.FlagMutable != 0 {
						mutableSyms[sym] = true
					}
					if n.Op == 0 && ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
						funcSyms[sym] = true
					}
				}
			case ast.KindLambda:
				if sym != token.NoString {
					paramSyms[sym] = true
				}
				if ast.NodeID(n.Left) != ast.NoNode {
					pn := p.Arena.Get(ast.NodeID(n.Left))
					if pn.Kind == ast.KindIdent {
						paramTokIdxs[int(pn.TokenIdx)] = true
						declTokIdxs[int(pn.TokenIdx)] = true
					}
				}
			}
		}
	}

	// Token type indices matching legend:
	// 0: keyword, 1: type, 2: enumMember, 3: function, 4: parameter, 5: variable,
	// 6: number, 7: string, 8: operator, 9: namespace, 10: comment
	for i, tk := range toks {
		if tk.Kind <= token.TokenSemi || tk.End <= tk.Start {
			continue
		}
		tokType := -1
		tokMod := 0

		switch {
		case tk.Kind == token.TokenInt || tk.Kind == token.TokenFloat:
			tokType = 6
		case tk.Kind == token.TokenString ||
			tk.Kind == token.TokenInterpStart || tk.Kind == token.TokenInterpMid ||
			tk.Kind == token.TokenInterpEnd || tk.Kind == token.TokenInterpLiteral ||
			tk.Kind == token.TokenInterpFmt:
			tokType = 7
		case tk.Kind == token.TokenSome || tk.Kind == token.TokenNone || tk.Kind == token.TokenOk || tk.Kind == token.TokenError:
			tokType = 2
		case tk.Kind >= token.TokenTrue && tk.Kind <= token.TokenVal:
			tokType = 0
		case tk.Kind >= token.TokenAssign && tk.Kind <= token.TokenQMark:
			tokType = 8
		case tk.Kind == token.TokenIdent:
			lexeme := string(tk.Slice(src))
			if p != nil {
				sid := p.Arena.Strings.InternString(lexeme)
				if declTokIdxs[i] {
					tokMod |= 1 // declaration
				}
				switch {
				case typeSyms[sid]:
					tokType = 1
				case ctorSyms[sid]:
					tokType = 2
				case modSyms[sid]:
					tokType = 9 // namespace/module
				case paramTokIdxs[i] || paramSyms[sid]:
					tokType = 4
				case funcSyms[sid]:
					tokType = 3
					if !mutableSyms[sid] {
						tokMod |= 2 // readonly
					}
				default:
					tokType = 5
					if !mutableSyms[sid] {
						tokMod |= 2 // readonly
					}
				}
			} else {
				tokType = 5
			}
		}

		if tokType < 0 {
			continue
		}
		rng := tokenSpanUTF16(src, tk, "")
		tokLen := rng.End.Character - rng.Start.Character
		if rng.End.Line != rng.Start.Line {
			// LSP semantic tokens are single-line; clamp to end of starting line.
			startOff := int(tk.Start)
			if nl := bytes.IndexByte(src[startOff:], '\n'); nl >= 0 {
				tokLen = utf16LenBytes(src[startOff : startOff+nl])
			}
		}
		if tokLen <= 0 {
			continue
		}
		out = append(out, rawSemanticToken{
			line:    rng.Start.Line,
			col:     rng.Start.Character,
			length:  tokLen,
			tokType: tokType,
			tokMod:  tokMod,
		})
	}

	sort.Slice(out, func(i, j int) bool {
		if out[i].line != out[j].line {
			return out[i].line < out[j].line
		}
		return out[i].col < out[j].col
	})
	return out
}

func scanCommentSemanticTokens(src []byte) []rawSemanticToken {
	var out []rawSemanticToken
	line := 0
	col := 0
	inStr := false
	for i := 0; i < len(src); {
		ch := src[i]
		if ch == '\n' {
			line++
			col = 0
			inStr = false
			i++
			continue
		}
		if inStr {
			if ch == '\\' && i+1 < len(src) {
				i++
				col++
				if src[i] == '\n' {
					line++
					col = 0
					i++
					continue
				}
				r, sz := utf8.DecodeRune(src[i:])
				i += sz
				col += utf16RuneLen(r)
				continue
			}
			if ch == '"' {
				inStr = false
				i++
				col++
				continue
			}
			r, sz := utf8.DecodeRune(src[i:])
			i += sz
			col += utf16RuneLen(r)
			continue
		}
		if ch == '"' {
			inStr = true
			i++
			col++
			continue
		}
		if ch == '/' && i+1 < len(src) && src[i+1] == '/' {
			startCol := col
			segLen := 0
			for i < len(src) && src[i] != '\n' {
				if src[i] == '\r' {
					i++
					continue
				}
				r, sz := utf8.DecodeRune(src[i:])
				u16 := utf16RuneLen(r)
				i += sz
				col += u16
				segLen += u16
			}
			out = append(out, rawSemanticToken{
				line:    line,
				col:     startCol,
				length:  segLen,
				tokType: 10, // comment
			})
			continue
		}
		if ch == '(' && i+1 < len(src) && src[i+1] == '*' {
			depth := 1
			i += 2
			col += 2
			segLine := line
			segCol := col - 2
			segLen := 2
			for i < len(src) && depth > 0 {
				if src[i] == '\n' {
					if segLen > 0 {
						out = append(out, rawSemanticToken{line: segLine, col: segCol, length: segLen, tokType: 10})
					}
					line++
					col = 0
					segLine = line
					segCol = 0
					segLen = 0
					i++
					continue
				}
				if src[i] == '\r' {
					i++
					continue
				}
				if src[i] == '(' && i+1 < len(src) && src[i+1] == '*' {
					depth++
					i += 2
					col += 2
					segLen += 2
					continue
				}
				if src[i] == '*' && i+1 < len(src) && src[i+1] == ')' {
					depth--
					i += 2
					col += 2
					segLen += 2
					continue
				}
				r, sz := utf8.DecodeRune(src[i:])
				u16 := utf16RuneLen(r)
				i += sz
				col += u16
				segLen += u16
			}
			if segLen > 0 {
				out = append(out, rawSemanticToken{line: segLine, col: segCol, length: segLen, tokType: 10})
			}
			continue
		}
		r, sz := utf8.DecodeRune(src[i:])
		i += sz
		col += utf16RuneLen(r)
	}
	return out
}

func encodeSemanticTokens(raw []rawSemanticToken) *lspSemanticTokens {
	if len(raw) == 0 {
		return &lspSemanticTokens{Data: []int{}}
	}
	data := make([]int, 0, len(raw)*5)
	prevLine := 0
	prevCol := 0
	for _, rt := range raw {
		deltaLine := rt.line - prevLine
		deltaCol := rt.col
		if deltaLine == 0 {
			deltaCol = rt.col - prevCol
		}
		data = append(data, deltaLine, deltaCol, rt.length, rt.tokType, rt.tokMod)
		prevLine = rt.line
		prevCol = rt.col
	}
	return &lspSemanticTokens{Data: data}
}

func (s *LSPServer) computeSemanticTokens(uri string) *lspSemanticTokens {
	return encodeSemanticTokens(s.collectSemanticTokens(uri))
}

func (s *LSPServer) computeSemanticTokensRange(uri string, rng lspRange) *lspSemanticTokens {
	all := s.collectSemanticTokens(uri)
	var filtered []rawSemanticToken
	for _, rt := range all {
		if rt.line < rng.Start.Line || rt.line > rng.End.Line {
			continue
		}
		if rt.line == rng.Start.Line && rt.col+rt.length <= rng.Start.Character {
			continue
		}
		if rt.line == rng.End.Line && rt.col >= rng.End.Character {
			continue
		}
		filtered = append(filtered, rt)
	}
	return encodeSemanticTokens(filtered)
}
