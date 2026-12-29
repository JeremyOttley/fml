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

func lineBoundsAt(text string, targetLine int) (int, int, bool) {
	if targetLine < 0 {
		return 0, 0, false
	}
	start := 0
	for cur := 0; cur < targetLine; cur++ {
		nl := strings.IndexByte(text[start:], '\n')
		if nl < 0 {
			return 0, 0, false
		}
		start += nl + 1
	}
	if nl := strings.IndexByte(text[start:], '\n'); nl >= 0 {
		return start, start + nl, true
	}
	return start, len(text), true
}

func lineAt(text string, targetLine int) (string, bool) {
	start, end, ok := lineBoundsAt(text, targetLine)
	if !ok {
		return "", false
	}
	return text[start:end], true
}

// resilientDocAnalysis returns a parsed & type-checked analysis for uri,
// falling back to a cached sanitized buffer with the incomplete cursor line
// stubbed out so completion and signature help keep working mid-edit.
func (s *LSPServer) resilientDocAnalysis(uri, text string, cursorLine int) *lspDocAnalysis {
	ent := s.getDocAnalysis(uri)
	if ent != nil && ent.parseErr == nil && ent.parser != nil && ent.checker != nil {
		return ent
	}
	if ent != nil && ent.resilientCache != nil {
		if cached, ok := ent.resilientCache[cursorLine]; ok {
			return cached
		}
	}
	res := ent
	if lineStart, lineEnd, ok := lineBoundsAt(text, cursorLine); ok {
		// Try replacing the incomplete cursor line with `()` (keeping indent).
		indent := leadingSpaces(text[lineStart:lineEnd])
		sanitized := text[:lineStart] + indent + "()" + text[lineEnd:]
		if alt := analyzeDocumentText(uri, sanitized, 0); alt != nil && alt.parseErr == nil {
			res = alt
		} else if cursorLine > 0 {
			// Try truncating to preceding lines only (text[:lineStart] already ends with '\n').
			if alt := analyzeDocumentText(uri, text[:lineStart], 0); alt != nil && alt.parseErr == nil {
				res = alt
			}
		}
	}
	if ent != nil {
		if ent.resilientCache == nil {
			ent.resilientCache = make(map[int]*lspDocAnalysis, 2)
		}
		ent.resilientCache[cursorLine] = res
	}
	return res
}

func leadingSpaces(line string) string {
	i := 0
	for i < len(line) && (line[i] == ' ' || line[i] == '\t') {
		i++
	}
	return line[:i]
}

type lspCompletionEntry struct {
	label        string
	kind         int
	sortText     string
	staticDetail string
	nodeID       int // > 0 for document declaration whose type is in checker.NodeTypes[nodeID]
	schemeBody   types.TypeID
	ctorADT      types.TypeID
	ctorPayload  types.TypeID
}

type lspCompletionIndex struct {
	entries []lspCompletionEntry // sorted lexicographically by label for O(log N) prefix search
}

func (e *lspDocAnalysis) getCompletionIndex() *lspCompletionIndex {
	if e == nil || e.parser == nil || e.checker == nil {
		return nil
	}
	if e.completionIdx != nil {
		return e.completionIdx
	}
	arena := e.parser.Arena
	chk := e.checker
	seen := make(map[string]bool, len(chk.Scopes[0])+len(chk.Constructors)+len(fmlCompletionKeywords)+32)
	entries := make([]lspCompletionEntry, 0, len(chk.Scopes[0])+len(chk.Constructors)+len(fmlCompletionKeywords)+32)

	// 1. Document declarations first (highest priority, group "1"/"2").
	for id := 1; id < len(arena.Nodes); id++ {
		n := arena.Nodes[id]
		if n.Data == 0 {
			continue
		}
		var kind int
		var sortGroup string
		var needType bool
		var staticPrefix string
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			kind = 6
			if n.Op == 0 && ast.NodeID(n.Left) != ast.NoNode && arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
				kind = 3
			}
			sortGroup = "1"
			needType = true
		case ast.KindModule, ast.KindFunctor:
			kind = 9
			sortGroup = "1"
			staticPrefix = "module "
		case ast.KindDUCase, ast.KindExceptionDecl:
			kind = 20
			sortGroup = "2"
			needType = true
		case ast.KindRecordType, ast.KindDUType, ast.KindTypeAlias, ast.KindClass, ast.KindInterface, ast.KindSig:
			kind = 22
			sortGroup = "2"
			staticPrefix = "type "
		default:
			continue
		}
		name := arena.Strings.String(token.StringID(n.Data))
		if name == "" || seen[name] || strings.HasPrefix(name, "__") {
			continue
		}
		seen[name] = true
		entry := lspCompletionEntry{
			label:    name,
			kind:     kind,
			sortText: sortGroup + "_" + name,
		}
		if needType {
			entry.nodeID = id
		} else {
			entry.staticDetail = staticPrefix + name
		}
		entries = append(entries, entry)
	}

	// 2. Stdlib & top-level scope symbols + module prefixes (group "3").
	for symID, b := range chk.Scopes[0] {
		fullName := arena.Strings.String(symID)
		if idx := strings.IndexByte(fullName, '.'); idx > 0 {
			modName := fullName[:idx]
			if modName != "" && !seen[modName] {
				seen[modName] = true
				entries = append(entries, lspCompletionEntry{
					label:        modName,
					kind:         9,
					sortText:     "3_" + modName,
					staticDetail: "module " + modName,
				})
			}
			continue
		}
		if fullName == "" || seen[fullName] {
			continue
		}
		seen[fullName] = true
		ty := chk.Types.Find(b.Scheme.Body)
		kind := 6
		if ty != types.NoType && int(ty) < len(chk.Types.Nodes) && chk.Types.Nodes[ty].Kind == types.TyArrow {
			kind = 3
		}
		entries = append(entries, lspCompletionEntry{
			label:      fullName,
			kind:       kind,
			sortText:   "3_" + fullName,
			schemeBody: b.Scheme.Body,
		})
	}

	// 3. Constructors (group "2").
	for ctorID, info := range chk.Constructors {
		ctorName := arena.Strings.String(ctorID)
		if ctorName == "" || seen[ctorName] {
			continue
		}
		seen[ctorName] = true
		entries = append(entries, lspCompletionEntry{
			label:       ctorName,
			kind:        20,
			sortText:    "2_" + ctorName,
			ctorADT:     info.ADTType,
			ctorPayload: info.Payload,
		})
	}

	// 4. Keywords (group "4").
	for _, kw := range fmlCompletionKeywords {
		if seen[kw] {
			continue
		}
		seen[kw] = true
		entries = append(entries, lspCompletionEntry{
			label:        kw,
			kind:         14,
			sortText:     "4_" + kw,
			staticDetail: "keyword",
		})
	}

	sort.Slice(entries, func(i, j int) bool {
		return entries[i].label < entries[j].label
	})
	e.completionIdx = &lspCompletionIndex{entries: entries}
	return e.completionIdx
}

func formatCompletionEntryDetail(ent *lspDocAnalysis, ce lspCompletionEntry) string {
	if ce.staticDetail != "" {
		return ce.staticDetail
	}
	if ent == nil || ent.checker == nil {
		return ""
	}
	chk := ent.checker
	if ce.nodeID > 0 {
		if ce.nodeID < len(chk.NodeTypes) && chk.NodeTypes[ce.nodeID] != types.NoType {
			return chk.Types.Format(chk.NodeTypes[ce.nodeID])
		}
		return ""
	}
	if ce.schemeBody != types.NoType {
		return chk.Types.Format(ce.schemeBody)
	}
	if ce.ctorADT != types.NoType {
		detail := chk.Types.Format(ce.ctorADT)
		if ce.ctorPayload != types.NoType {
			detail = chk.Types.Format(ce.ctorPayload) + " -> " + detail
		}
		return detail
	}
	return ""
}

func (s *LSPServer) computeCompletion(uri string, pos lspPosition) []lspCompletionItem {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	var linePrefix string
	if line, hasLine := lineAt(text, pos.Line); hasLine {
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

	if idx := ent.getCompletionIndex(); idx != nil {
		entries := idx.entries
		start := 0
		if identPrefix != "" {
			start = sort.Search(len(entries), func(i int) bool {
				return entries[i].label >= identPrefix
			})
		}
		var items []lspCompletionItem
		for i := start; i < len(entries); i++ {
			ce := entries[i]
			if identPrefix != "" && !strings.HasPrefix(ce.label, identPrefix) {
				break
			}
			items = append(items, lspCompletionItem{
				Label:    ce.label,
				Kind:     ce.kind,
				Detail:   formatCompletionEntryDetail(ent, ce),
				SortText: ce.sortText,
			})
		}
		sort.Slice(items, func(i, j int) bool {
			if items[i].SortText != items[j].SortText {
				return items[i].SortText < items[j].SortText
			}
			return items[i].Label < items[j].Label
		})
		return items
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

	// Stdlib & top-level scope symbols + modules (fallback when no cached doc analysis).
	for symID, b := range chk.Scopes[0] {
		fullName := arena.Strings.String(symID)
		if idx := strings.IndexByte(fullName, '.'); idx > 0 {
			modName := fullName[:idx]
			if modName != "" && !seen[modName] && strings.HasPrefix(modName, identPrefix) {
				addItem(modName, 9, "module "+modName, "3")
			}
			continue
		}
		if fullName == "" || seen[fullName] || !strings.HasPrefix(fullName, identPrefix) {
			continue
		}
		ty := chk.Types.Find(b.Scheme.Body)
		kind := 6
		if ty != types.NoType && int(ty) < len(chk.Types.Nodes) && chk.Types.Nodes[ty].Kind == types.TyArrow {
			kind = 3
		}
		addItem(fullName, kind, chk.Types.Format(b.Scheme.Body), "3")
	}

	for ctorID, info := range chk.Constructors {
		ctorName := arena.Strings.String(ctorID)
		if ctorName == "" || seen[ctorName] || !strings.HasPrefix(ctorName, identPrefix) {
			continue
		}
		detail := chk.Types.Format(info.ADTType)
		if info.Payload != types.NoType {
			detail = chk.Types.Format(info.Payload) + " -> " + detail
		}
		addItem(ctorName, 20, detail, "2")
	}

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
			member := fullName[len(prefix):]
			if member == "" || seen[member] || strings.Contains(member, ".") || !strings.HasPrefix(member, memPrefix) {
				continue
			}
			kind := 6
			ty := chk.Types.Find(b.Scheme.Body)
			if ty != types.NoType && int(ty) < len(chk.Types.Nodes) && chk.Types.Nodes[ty].Kind == types.TyArrow {
				kind = 3
			}
			add(member, kind, chk.Types.Format(b.Scheme.Body))
		}
	}

	// 2. User-defined or opened module exports (`module Math = ...`).
	modSym := arena.Strings.InternString(recvName)
	if modDef, ok := chk.Functors.Modules[modSym]; ok {
		for symID, scheme := range modDef.Exports {
			name := arena.Strings.String(symID)
			if name == "" || seen[name] || !strings.HasPrefix(name, memPrefix) {
				continue
			}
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
					if name == "" || seen[name] || !strings.HasPrefix(name, memPrefix) {
						continue
					}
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
				if fName == "" || seen[fName] || !strings.HasPrefix(fName, memPrefix) {
					continue
				}
				add(fName, 5, chk.Types.Format(fTy)) // Field
			}
		}
		// Check type extensions / methods declared on the receiver's type name.
		if tn.Name != token.NoString {
			typePrefix := arena.Strings.String(tn.Name) + "."
			for symID, b := range chk.Scopes[0] {
				full := arena.Strings.String(symID)
				if strings.HasPrefix(full, typePrefix) {
					mName := full[len(typePrefix):]
					if mName == "" || seen[mName] || !strings.HasPrefix(mName, memPrefix) {
						continue
					}
					add(mName, 2, chk.Types.Format(b.Scheme.Body)) // Method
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
	line, hasLine := lineAt(text, pos.Line)
	if !hasLine {
		return nil
	}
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

const (
	semFlagType    uint8 = 1 << 0
	semFlagCtor    uint8 = 1 << 1
	semFlagFunc    uint8 = 1 << 2
	semFlagParam   uint8 = 1 << 3
	semFlagMod     uint8 = 1 << 4
	semFlagMutable uint8 = 1 << 5
)

const (
	semTokDecl  uint8 = 1 << 0
	semTokParam uint8 = 1 << 1
)

type semanticTokenIndex struct {
	symFlags map[token.StringID]uint8
	tokFlags []uint8
}

var semBuiltinTypeNames = []string{
	"int", "float", "string", "bool", "unit", "list", "array", "option",
	"Result", "Map", "Set", "Dict", "StringBuilder", "Chan", "SelectCase", "Seq", "Async",
}

func (e *lspDocAnalysis) getSemanticTokenIndex() *semanticTokenIndex {
	if e == nil || e.parseErr != nil || e.parser == nil {
		return nil
	}
	if e.semIdx != nil {
		return e.semIdx
	}
	p := e.parser
	chk := e.checker
	toks := p.Tokens()
	src := p.Source()

	symFlags := make(map[token.StringID]uint8, len(semBuiltinTypeNames)+64)
	tokFlags := make([]uint8, len(toks))

	for _, builtinTy := range semBuiltinTypeNames {
		symFlags[p.Arena.Strings.InternString(builtinTy)] |= semFlagType
	}
	if chk != nil {
		for cID := range chk.Constructors {
			symFlags[cID] |= semFlagCtor
		}
		for symID, b := range chk.Scopes[0] {
			full := p.Arena.Strings.String(symID)
			if idx := strings.IndexByte(full, '.'); idx > 0 {
				symFlags[p.Arena.Strings.InternString(full[:idx])] |= semFlagMod
			}
			ty := chk.Types.Find(b.Scheme.Body)
			if ty != types.NoType && int(ty) < len(chk.Types.Nodes) && chk.Types.Nodes[ty].Kind == types.TyArrow {
				symFlags[symID] |= semFlagFunc
			}
		}
		for mID := range chk.Functors.Modules {
			symFlags[mID] |= semFlagMod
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
				tokFlags[i] |= semTokDecl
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
				symFlags[sym] |= semFlagType
			}
		case ast.KindDUCase, ast.KindExceptionDecl:
			if sym != token.NoString {
				symFlags[sym] |= semFlagCtor
			}
		case ast.KindModule, ast.KindFunctor, ast.KindNamespace:
			if sym != token.NoString {
				symFlags[sym] |= semFlagMod
				markDecl(sym, n.TokenIdx)
			}
		case ast.KindOpen:
			if sym != token.NoString {
				symFlags[sym] |= semFlagMod
			}
		case ast.KindValDecl:
			if sym != token.NoString {
				markDecl(sym, n.TokenIdx)
				if ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindTypeArrow {
					symFlags[sym] |= semFlagFunc
				}
			}
		case ast.KindMember:
			if sym != token.NoString && token.TokenKind(n.Op) != token.TokenInherit {
				markDecl(sym, n.TokenIdx)
				if n.Flags&ast.FlagMutable != 0 {
					symFlags[sym] |= semFlagMutable
				}
				if token.TokenKind(n.Op) != token.TokenVal && ast.NodeID(n.Left) != ast.NoNode {
					lk := p.Arena.Get(ast.NodeID(n.Left)).Kind
					if lk == ast.KindLambda || (n.Flags&ast.FlagAbstract != 0 && lk == ast.KindTypeArrow) {
						symFlags[sym] |= semFlagFunc
					}
				}
			}
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			if sym != token.NoString {
				markDecl(sym, n.TokenIdx)
				if n.Kind == ast.KindLetMutable || n.Flags&ast.FlagMutable != 0 {
					symFlags[sym] |= semFlagMutable
				}
				if n.Op == 0 && ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
					symFlags[sym] |= semFlagFunc
				}
			}
		case ast.KindLambda:
			if sym != token.NoString {
				symFlags[sym] |= semFlagParam
			}
			if ast.NodeID(n.Left) != ast.NoNode {
				pn := p.Arena.Get(ast.NodeID(n.Left))
				if pn.Kind == ast.KindIdent && int(pn.TokenIdx) < len(tokFlags) {
					tokFlags[pn.TokenIdx] |= semTokParam | semTokDecl
				}
			}
		}
	}

	e.semIdx = &semanticTokenIndex{
		symFlags: symFlags,
		tokFlags: tokFlags,
	}
	return e.semIdx
}

func (e *lspDocAnalysis) getCommentTokens(src []byte) []rawSemanticToken {
	if e == nil {
		return scanCommentSemanticTokens(src)
	}
	if !e.commentTokensReady {
		e.commentTokens = scanCommentSemanticTokens(src)
		e.commentTokensReady = true
	}
	return e.commentTokens
}

func rawSemTokInRange(rt rawSemanticToken, rng lspRange) bool {
	if rt.line < rng.Start.Line || rt.line > rng.End.Line {
		return false
	}
	if rt.line == rng.Start.Line && rt.col+rt.length <= rng.Start.Character {
		return false
	}
	if rt.line == rng.End.Line && rt.col >= rng.End.Character {
		return false
	}
	return true
}

func (s *LSPServer) collectSemanticTokens(uri string) []rawSemanticToken {
	return s.collectSemanticTokensFiltered(uri, false, lspRange{})
}

func (s *LSPServer) collectSemanticTokensFiltered(uri string, hasRange bool, rng lspRange) []rawSemanticToken {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}

	ent := s.getDocAnalysis(uri)
	var toks []token.Token
	var p *parser.Parser
	var src []byte
	var semIdx *semanticTokenIndex
	if ent != nil && ent.parseErr == nil && ent.parser != nil {
		p = ent.parser
		src = p.Source()
		toks = p.Tokens()
		semIdx = ent.getSemanticTokenIndex()
	} else {
		// Graceful lexer-only fallback so highlighting stays alive while typing.
		src = []byte(text)
		lex := lexer.New(src, nil)
		toks = lex.ScanAll()
	}

	var out []rawSemanticToken
	comments := ent.getCommentTokens(src)
	if !hasRange {
		out = make([]rawSemanticToken, 0, len(comments)+len(toks))
		out = append(out, comments...)
	} else if len(comments) > 0 {
		ci := sort.Search(len(comments), func(i int) bool {
			return comments[i].line >= rng.Start.Line
		})
		for ; ci < len(comments); ci++ {
			rt := comments[ci]
			if rt.line > rng.End.Line {
				break
			}
			if rawSemTokInRange(rt, rng) {
				out = append(out, rt)
			}
		}
	}

	startI := 0
	if hasRange && len(toks) > 0 {
		startI = sort.Search(len(toks), func(i int) bool {
			return int(toks[i].Line)-1 >= rng.Start.Line
		})
	}

	// Incremental UTF-16 line/column cursor: strictly O(N) across monotonic tokens.
	curLine := -1
	curOff := 0
	curCol := 0

	// Token type indices matching legend:
	// 0: keyword, 1: type, 2: enumMember, 3: function, 4: parameter, 5: variable,
	// 6: number, 7: string, 8: operator, 9: namespace, 10: comment
	for i := startI; i < len(toks); i++ {
		tk := toks[i]
		if tk.Kind <= token.TokenSemi || tk.End <= tk.Start {
			continue
		}
		tokLine := max(0, int(tk.Line)-1)
		if hasRange {
			if tokLine > rng.End.Line {
				break
			}
			if tokLine < rng.Start.Line {
				continue
			}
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
			if p != nil && semIdx != nil {
				var flags uint8
				if sid, found := p.Arena.Strings.LookupString(string(tk.Slice(src))); found {
					flags = semIdx.symFlags[sid]
				}
				var tFlags uint8
				if i < len(semIdx.tokFlags) {
					tFlags = semIdx.tokFlags[i]
				}
				if tFlags&semTokDecl != 0 {
					tokMod |= 1 // declaration
				}
				switch {
				case flags&semFlagType != 0:
					tokType = 1
				case flags&semFlagCtor != 0:
					tokType = 2
				case flags&semFlagMod != 0:
					tokType = 9 // namespace/module
				case (tFlags&semTokParam != 0) || (flags&semFlagParam != 0):
					tokType = 4
				case flags&semFlagFunc != 0:
					tokType = 3
					if flags&semFlagMutable == 0 {
						tokMod |= 2 // readonly
					}
				default:
					tokType = 5
					if flags&semFlagMutable == 0 {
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

		var startCol, tokLen int
		if len(src) > 0 && int(tk.Start) <= len(src) && int(tk.End) <= len(src) && tk.Start <= tk.End {
			startOff := int(tk.Start)
			endOff := int(tk.End)
			if tokLine != curLine || startOff < curOff {
				lineStart := bytes.LastIndexByte(src[:startOff], '\n') + 1
				curLine = tokLine
				curOff = startOff
				curCol = utf16LenBytes(src[lineStart:startOff])
			} else {
				curCol += utf16LenBytes(src[curOff:startOff])
				curOff = startOff
			}
			startCol = curCol
			tokBytes := src[startOff:endOff]
			if nl := bytes.IndexByte(tokBytes, '\n'); nl >= 0 {
				// LSP semantic tokens are single-line; clamp to end of starting line.
				tokLen = utf16LenBytes(tokBytes[:nl])
				curLine = -1
			} else {
				tokLen = utf16LenBytes(tokBytes)
				curOff = endOff
				curCol += tokLen
			}
		} else {
			span := tokenSpanUTF16(src, tk, "")
			tokLine = span.Start.Line
			startCol = span.Start.Character
			tokLen = span.End.Character - span.Start.Character
		}
		if tokLen <= 0 {
			continue
		}
		rt := rawSemanticToken{
			line:    tokLine,
			col:     startCol,
			length:  tokLen,
			tokType: tokType,
			tokMod:  tokMod,
		}
		if hasRange && !rawSemTokInRange(rt, rng) {
			continue
		}
		out = append(out, rt)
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
	ent := s.getDocAnalysis(uri)
	if ent != nil && ent.fullSemTokensReady {
		return ent.fullSemTokens
	}
	res := encodeSemanticTokens(s.collectSemanticTokens(uri))
	if ent != nil {
		ent.fullSemTokens = res
		ent.fullSemTokensReady = true
	}
	return res
}

func (s *LSPServer) computeSemanticTokensRange(uri string, rng lspRange) *lspSemanticTokens {
	return encodeSemanticTokens(s.collectSemanticTokensFiltered(uri, true, rng))
}
