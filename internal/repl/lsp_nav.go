package repl

import (
	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
	"fmt"
	"sort"
	"strings"
)

func (e *lspDocAnalysis) ensureHoverIndex() {
	if e == nil || e.hoverReady || e.parser == nil || e.checker == nil {
		return
	}
	p := e.parser
	chk := e.checker
	tokCount := len(p.Tokens())
	byTok := make([]ast.NodeID, tokCount)
	bySym := make(map[token.StringID]ast.NodeID)
	nodeTypesLen := len(chk.NodeTypes)

	for id := 1; id < len(p.Arena.Nodes) && id < nodeTypesLen; id++ {
		if chk.NodeTypes[id] == types.NoType {
			continue
		}
		n := p.Arena.Nodes[id]
		if int(n.TokenIdx) < tokCount && byTok[n.TokenIdx] == ast.NoNode {
			byTok[n.TokenIdx] = ast.NodeID(id)
		}
		if n.Data != 0 && (n.Kind == ast.KindLet || n.Kind == ast.KindLetRec || n.Kind == ast.KindLetMutable) {
			sid := token.StringID(n.Data)
			if _, exists := bySym[sid]; !exists {
				bySym[sid] = ast.NodeID(id)
			}
		}
	}
	e.hoverByTok = byTok
	e.hoverBySym = bySym
	e.hoverReady = true
}

func (s *LSPServer) computeHover(uri string, pos lspPosition) string {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil || entry.checker == nil {
		return ""
	}
	p := entry.parser
	chk := entry.checker

	tokIdx, symName := entry.tokenAtPosition(pos)
	entry.ensureHoverIndex()

	// 1. Check if an AST node directly references tokIdx and has an inferred type (O(1))
	if tokIdx >= 0 && tokIdx < len(entry.hoverByTok) {
		if id := entry.hoverByTok[tokIdx]; id != ast.NoNode {
			n := p.Arena.Nodes[id]
			tyStr := chk.Types.Format(chk.NodeTypes[id])
			if n.Data != 0 && (n.Kind == ast.KindLet || n.Kind == ast.KindLetRec || n.Kind == ast.KindLetMutable || n.Kind == ast.KindIdent) {
				name := p.Arena.Strings.String(token.StringID(n.Data))
				return fmt.Sprintf("```fml\nval %s : %s\n```", name, tyStr)
			}
			return fmt.Sprintf("```fml\n%s\n```", tyStr)
		}
	}

	// 2. Fallback: find symbol by name in top-level declarations or global scope (O(1)).
	if symName != "" {
		if symID, ok := p.Arena.Strings.LookupString(symName); ok {
			if id, found := entry.hoverBySym[symID]; found {
				return fmt.Sprintf("```fml\nval %s : %s\n```", symName, chk.Types.Format(chk.NodeTypes[id]))
			}
			if len(chk.Scopes) > 0 {
				if b, found := chk.Scopes[0][symID]; found {
					return fmt.Sprintf("```fml\nval %s : %s\n```", symName, chk.Types.Format(b.Scheme.Body))
				}
			}
		}
	}
	return ""
}

func (s *LSPServer) computeDefinition(uri string, pos lspPosition) *lspLocation {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return nil
	}
	p := entry.parser

	tokIdx, symName := tokenAtPosition(p, pos)
	if symName == "" {
		return nil
	}

	// 1. Lexical scope index resolution (handles shadowing and exact binding sites)
	if entry.scopes != nil && tokIdx >= 0 {
		// Clicking on `open ModName` navigates to the opened file
		if modName, ok := entry.scopes.openTokToMod[tokIdx]; ok {
			if tURI, _ := s.findModuleDocAnalysis(uri, modName); tURI != "" {
				return &lspLocation{URI: tURI}
			}
		}
		if d, ok := entry.scopes.declByTok[tokIdx]; ok {
			return &lspLocation{URI: uri, Range: d.rng}
		}
		if d, ok := entry.scopes.refToDecl[tokIdx]; ok {
			return &lspLocation{URI: uri, Range: d.rng}
		}
		// Cross-file `open` or qualified `Mod.member` resolution
		if tURI, tDecl, _ := s.resolveCrossFileDecl(uri, entry, tokIdx, symName); tDecl != nil {
			return &lspLocation{URI: tURI, Range: tDecl.rng}
		}
	}

	// 2. Fallback AST declaration search for non-lexical constructs
	symID := p.Arena.Strings.InternString(symName)
	bestNodeIdx := -1
	bestTokIdx := -1
	fallbackNodeIdx := -1
	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		if !isDeclarationNode(n.Kind) || token.StringID(n.Data) != symID {
			continue
		}
		if fallbackNodeIdx == -1 {
			fallbackNodeIdx = id
		}
		if int(n.TokenIdx) <= tokIdx && int(n.TokenIdx) >= bestTokIdx {
			bestTokIdx = int(n.TokenIdx)
			bestNodeIdx = id
		}
	}
	if bestNodeIdx == -1 {
		bestNodeIdx = fallbackNodeIdx
	}
	if bestNodeIdx == -1 {
		return nil
	}
	declNode := p.Arena.Nodes[bestNodeIdx]
	return &lspLocation{
		URI:   uri,
		Range: tokenRangeForDecl(p, int(declNode.TokenIdx), symName),
	}
}

func (s *LSPServer) computeDocumentSymbols(uri string) []lspDocumentSymbol {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return nil
	}
	p, root, chk := entry.parser, entry.root, entry.checker

	var stmts []uint32
	rootNode := p.Arena.Get(root)
	if rootNode.Kind == ast.KindProgram || rootNode.Kind == ast.KindBlock {
		stmts = p.Arena.ExtraSlice(rootNode.Left, rootNode.Right)
	} else {
		stmts = []uint32{uint32(root)}
	}

	out := make([]lspDocumentSymbol, 0, len(stmts))
	for _, rawID := range stmts {
		id := ast.NodeID(rawID)
		n := p.Arena.Get(id)
		if n.Data == 0 {
			continue
		}
		var symKind int
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable:
			symKind = 13 // Variable
			if n.Op == 0 && ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
				symKind = 12 // Function
			}
		case ast.KindRecordType, ast.KindTypeAlias:
			symKind = 23 // Struct
		case ast.KindDUType:
			symKind = 10 // Enum
		case ast.KindExceptionDecl:
			symKind = 22 // EnumMember
		case ast.KindModule, ast.KindFunctor:
			symKind = 2 // Module
		case ast.KindNamespace:
			symKind = 3 // Namespace
		case ast.KindClass, ast.KindTypeExt:
			symKind = 5 // Class
		case ast.KindSig, ast.KindInterface:
			symKind = 11 // Interface
		case ast.KindValDecl:
			symKind = 13 // Variable
			if ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindTypeArrow {
				symKind = 12 // Function
			}
		case ast.KindActivePattern:
			symKind = 12 // Function
		default:
			continue
		}

		name := p.Arena.Strings.String(token.StringID(n.Data))
		var detail string
		if chk != nil && int(id) < len(chk.NodeTypes) && chk.NodeTypes[id] != types.NoType {
			detail = chk.Types.Format(chk.NodeTypes[id])
		}
		rng := tokenRangeForDecl(p, int(n.TokenIdx), name)
		out = append(out, lspDocumentSymbol{
			Name:           name,
			Detail:         detail,
			Kind:           symKind,
			Range:          rng,
			SelectionRange: rng,
		})
	}
	return out
}

// computeCompletion is implemented in lsp_ide.go.

func (s *LSPServer) computeReferences(uri string, pos lspPosition) []lspLocation {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return nil
	}
	p := entry.parser

	tokIdx, symName := tokenAtPosition(p, pos)
	if symName == "" {
		return nil
	}

	// 1. Lexically-scoped references (plus cross-file references for exported symbols)
	if entry.scopes != nil && tokIdx >= 0 {
		var ownerURI string
		var ownerDecl *lexicalDecl
		var ownerEntry *lspDocAnalysis

		if d, ok := entry.scopes.declByTok[tokIdx]; ok {
			ownerURI, ownerDecl, ownerEntry = uri, d, entry
		} else if d, ok := entry.scopes.refToDecl[tokIdx]; ok {
			ownerURI, ownerDecl, ownerEntry = uri, d, entry
		} else if tURI, tDecl, tEntry := s.resolveCrossFileDecl(uri, entry, tokIdx, symName); tDecl != nil {
			ownerURI, ownerDecl, ownerEntry = tURI, tDecl, tEntry
		}

		if ownerDecl != nil && ownerEntry != nil && ownerEntry.scopes != nil {
			var locs []lspLocation
			ownerToks := ownerEntry.parser.Tokens()
			ownerSrc := ownerEntry.parser.Source()
			for _, ti := range ownerEntry.scopes.refsByDecl[ownerDecl.id] {
				locs = append(locs, lspLocation{
					URI:   ownerURI,
					Range: tokenIdxRange(ownerSrc, ownerToks, ti, ownerDecl.name),
				})
			}
			// If symbol is top-level or inside a module, also gather cross-file references
			// from other open workspace documents that `open` or qualify this module.
			if ownerDecl.isTopLevel || ownerDecl.moduleName != "" {
				ownerStem := strings.ToLower(docURIModuleStem(ownerURI))
				var otherURIs []string
				for u := range s.Docs {
					if u != ownerURI {
						otherURIs = append(otherURIs, u)
					}
				}
				sort.Strings(otherURIs)
				for _, otherURI := range otherURIs {
					other := s.getDocAnalysis(otherURI)
					if other == nil || other.parseErr != nil || other.scopes == nil {
						continue
					}
					otherToks := other.parser.Tokens()
					otherSrc := other.parser.Source()
					opened := false
					for _, mod := range other.scopes.opens {
						if strings.ToLower(mod) == ownerStem || (ownerDecl.moduleName != "" && mod == ownerDecl.moduleName) {
							opened = true
							break
						}
					}
					if opened {
						for _, ti := range other.scopes.unresolvedRefs[ownerDecl.name] {
							locs = append(locs, lspLocation{
								URI:   otherURI,
								Range: tokenIdxRange(otherSrc, otherToks, ti, ownerDecl.name),
							})
						}
					}
					for qual, tokIdxs := range other.scopes.qualRefs {
						parts := strings.SplitN(qual, ".", 2)
						if len(parts) == 2 && parts[1] == ownerDecl.name &&
							(strings.ToLower(parts[0]) == ownerStem || (ownerDecl.moduleName != "" && parts[0] == ownerDecl.moduleName)) {
							for _, ti := range tokIdxs {
								locs = append(locs, lspLocation{
									URI:   otherURI,
									Range: tokenIdxRange(otherSrc, otherToks, ti, ownerDecl.name),
								})
							}
						}
					}
				}
			}
			return locs
		}
	}

	// 2. Fallback token scan for builtins or non-lexical tokens
	var locs []lspLocation
	src := p.Source()
	for _, tk := range p.Tokens() {
		if tk.Kind != token.TokenIdent {
			continue
		}
		if string(tk.Slice(src)) != symName {
			continue
		}
		locs = append(locs, lspLocation{
			URI:   uri,
			Range: tokenSpanUTF16(src, tk, symName),
		})
	}
	return locs
}

func (s *LSPServer) computeFoldingRanges(uri string) []lspFoldingRange {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil || entry.root == ast.NoNode {
		return []lspFoldingRange{}
	}
	p := entry.parser
	bounds := entry.getLineBounds()

	type linePair struct {
		start int
		end   int
	}
	seen := make(map[linePair]bool)
	var out []lspFoldingRange

	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindMatch,
			ast.KindTryWith, ast.KindTryFinally, ast.KindCompExpr, ast.KindSeq,
			ast.KindModule, ast.KindFunctor, ast.KindSig, ast.KindRecordType,
			ast.KindDUType, ast.KindClass, ast.KindInterface, ast.KindObjExpr,
			ast.KindTypeExt, ast.KindWhile, ast.KindForIn, ast.KindForTo:
			minLine, maxLine := int(bounds[id].min), int(bounds[id].max)
			if maxLine > minLine && minLine >= 0 {
				pair := linePair{start: minLine, end: maxLine}
				if !seen[pair] {
					seen[pair] = true
					out = append(out, lspFoldingRange{
						StartLine: minLine,
						EndLine:   maxLine,
						Kind:      "region",
					})
				}
			}
		}
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].StartLine != out[j].StartLine {
			return out[i].StartLine < out[j].StartLine
		}
		return out[i].EndLine < out[j].EndLine
	})
	if out == nil {
		return []lspFoldingRange{}
	}
	return out
}

func mergeIntBounds(minV, maxV, cMin, cMax int32) (int32, int32) {
	if cMin >= 0 {
		if minV < 0 || cMin < minV {
			minV = cMin
		}
		if cMax > maxV {
			maxV = cMax
		}
	}
	return minV, maxV
}

type lineBoundsComputer struct {
	arena  *ast.Arena
	toks   []token.Token
	bounds []nodeIntBounds
	state  []uint8 // 0=unvisited, 1=visiting, 2=done
}

func (c *lineBoundsComputer) visit(id ast.NodeID) (int32, int32) {
	if id == ast.NoNode || int(id) >= len(c.arena.Nodes) {
		return -1, -1
	}
	switch c.state[id] {
	case 2:
		b := c.bounds[id]
		return b.min, b.max
	case 1:
		return -1, -1
	}
	c.state[id] = 1
	n := c.arena.Nodes[id]
	minL, maxL := int32(-1), int32(-1)
	if n.Kind != ast.KindProgram && n.Kind != ast.KindBlock &&
		(n.TokenIdx > 0 || id == 1) && int(n.TokenIdx) < len(c.toks) && c.toks[n.TokenIdx].Line > 0 {
		l := int32(c.toks[n.TokenIdx].Line) - 1
		minL, maxL = l, l
	}

	switch n.Kind {
	case ast.KindIdent, ast.KindOpen:
		// Leaf node (Ident Left/Right may carry non-NodeID payloads on functor params;
		// Open Left points to an imported external module).
	case ast.KindProgram, ast.KindBlock, ast.KindTuple, ast.KindList, ast.KindArray,
		ast.KindRecordLit, ast.KindRecordType, ast.KindDUType, ast.KindPatTuple,
		ast.KindPatList, ast.KindPatRecord, ast.KindTypeTuple,
		ast.KindSig, ast.KindInterpolatedString, ast.KindActivePattern:
		for _, ch := range c.arena.ExtraSlice(n.Left, n.Right) {
			cMin, cMax := c.visit(ast.NodeID(ch))
			minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		}
	case ast.KindMember:
		// Right stores selfID (token.StringID), not a child NodeID.
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	case ast.KindFunctor:
		// Left is paramNode (KindIdent) whose Left is sigID (StringID) and Right is optional outSigNode.
		if ast.NodeID(n.Left) != ast.NoNode {
			cMin, cMax := c.visit(ast.NodeID(c.arena.Get(ast.NodeID(n.Left)).Right))
			minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		}
		cMin, cMax := c.visit(ast.NodeID(n.Right))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			for _, ch := range c.arena.ExtraSlice(n.Left, 3) {
				cMin, cMax := c.visit(ast.NodeID(ch))
				minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
			}
		} else {
			cMin, cMax := c.visit(ast.NodeID(n.Left))
			minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
			cMin, cMax = c.visit(ast.NodeID(n.Right))
			minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		}
	case ast.KindIf, ast.KindRange, ast.KindSlice:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Data))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	case ast.KindMatchArm:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Data))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	default:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	}

	c.bounds[id] = nodeIntBounds{min: minL, max: maxL}
	c.state[id] = 2
	return minL, maxL
}

func computeAllNodeLineBounds(arena *ast.Arena, toks []token.Token) []nodeIntBounds {
	n := len(arena.Nodes)
	comp := lineBoundsComputer{
		arena:  arena,
		toks:   toks,
		bounds: make([]nodeIntBounds, n),
		state:  make([]uint8, n),
	}
	for id := 1; id < n; id++ {
		if comp.state[id] == 0 {
			comp.visit(ast.NodeID(id))
		}
	}
	return comp.bounds
}

func (e *lspDocAnalysis) getLineBounds() []nodeIntBounds {
	if e == nil || e.parser == nil {
		return nil
	}
	if e.lineBounds == nil {
		e.lineBounds = computeAllNodeLineBounds(e.parser.Arena, e.parser.Tokens())
	}
	return e.lineBounds
}

type callHierarchyDecl struct {
	item      lspCallHierarchyItem
	calls     map[string][]lspRange
	callOrder []string
}

func (e *lspDocAnalysis) getCallHierarchyDecls(uri string) []callHierarchyDecl {
	if e == nil || e.parseErr != nil || e.parser == nil || e.root == ast.NoNode {
		return nil
	}
	if !e.callHierarchyReady {
		e.callHierarchyDecls = buildCallHierarchyDecls(uri, e)
		e.callHierarchyReady = true
	}
	return e.callHierarchyDecls
}

func (s *LSPServer) getCallHierarchyDecls(uri string) []callHierarchyDecl {
	entry := s.getDocAnalysis(uri)
	if entry == nil {
		return nil
	}
	return entry.getCallHierarchyDecls(uri)
}

func (s *LSPServer) computePrepareCallHierarchy(uri string, pos lspPosition) []lspCallHierarchyItem {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return []lspCallHierarchyItem{}
	}

	_, symName := tokenAtPosition(entry.parser, pos)
	if symName == "" {
		return []lspCallHierarchyItem{}
	}

	for _, decl := range entry.getCallHierarchyDecls(uri) {
		if decl.item.Name == symName {
			return []lspCallHierarchyItem{decl.item}
		}
	}

	docURIs := make([]string, 0, len(s.Docs))
	for docURI := range s.Docs {
		if docURI != uri {
			docURIs = append(docURIs, docURI)
		}
	}
	sort.Strings(docURIs)
	for _, docURI := range docURIs {
		for _, decl := range s.getCallHierarchyDecls(docURI) {
			if decl.item.Name == symName {
				return []lspCallHierarchyItem{decl.item}
			}
		}
	}
	return []lspCallHierarchyItem{}
}

func (s *LSPServer) computeIncomingCalls(target lspCallHierarchyItem) []lspCallHierarchyIncomingCall {
	if target.Name == "" {
		return []lspCallHierarchyIncomingCall{}
	}
	docURIs := make([]string, 0, len(s.Docs))
	for docURI := range s.Docs {
		docURIs = append(docURIs, docURI)
	}
	sort.Strings(docURIs)

	var out []lspCallHierarchyIncomingCall
	for _, docURI := range docURIs {
		for _, decl := range s.getCallHierarchyDecls(docURI) {
			if ranges := decl.calls[target.Name]; len(ranges) > 0 {
				out = append(out, lspCallHierarchyIncomingCall{
					From:       decl.item,
					FromRanges: ranges,
				})
			}
		}
	}
	if out == nil {
		return []lspCallHierarchyIncomingCall{}
	}
	return out
}

func (s *LSPServer) computeOutgoingCalls(source lspCallHierarchyItem) []lspCallHierarchyOutgoingCall {
	if source.Name == "" {
		return []lspCallHierarchyOutgoingCall{}
	}
	docURIs := make([]string, 0, len(s.Docs))
	for docURI := range s.Docs {
		docURIs = append(docURIs, docURI)
	}
	sort.Strings(docURIs)

	declByName := make(map[string]lspCallHierarchyItem)
	var sourceDecl *callHierarchyDecl
	for _, docURI := range docURIs {
		decls := s.getCallHierarchyDecls(docURI)
		for i := range decls {
			d := decls[i]
			if _, exists := declByName[d.item.Name]; !exists || docURI == source.URI {
				declByName[d.item.Name] = d.item
			}
			if d.item.Name == source.Name && (sourceDecl == nil || docURI == source.URI) {
				copied := d
				sourceDecl = &copied
			}
		}
	}
	if sourceDecl == nil {
		return []lspCallHierarchyOutgoingCall{}
	}

	var out []lspCallHierarchyOutgoingCall
	for _, calleeName := range sourceDecl.callOrder {
		if targetItem, ok := declByName[calleeName]; ok {
			out = append(out, lspCallHierarchyOutgoingCall{
				To:         targetItem,
				FromRanges: sourceDecl.calls[calleeName],
			})
		}
	}
	if out == nil {
		return []lspCallHierarchyOutgoingCall{}
	}
	return out
}

func buildCallHierarchyDecls(uri string, entry *lspDocAnalysis) []callHierarchyDecl {
	if entry == nil || entry.parseErr != nil || entry.parser == nil || entry.root == ast.NoNode {
		return nil
	}
	p := entry.parser
	chk := entry.checker
	toks := p.Tokens()
	bounds := entry.getLineBounds()
	lines := strings.Split(entry.text, "\n")
	visited := make([]uint32, len(p.Arena.Nodes))
	var visitGen uint32
	var out []callHierarchyDecl

	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			if n.Op == 1 || n.Data == 0 {
				continue
			}
			if int(n.TokenIdx) >= len(toks) {
				continue
			}
			name := p.Arena.Strings.String(token.StringID(n.Data))
			if name == "" {
				continue
			}
			selRng := tokenRangeForDecl(p, int(n.TokenIdx), name)
			fullRng := selRng
			minL, maxL := int(bounds[id].min), int(bounds[id].max)
			if minL >= 0 && maxL >= minL && maxL < len(lines) {
				fullRng = lspRange{
					Start: lspPosition{Line: minL, Character: selRng.Start.Character},
					End:   lspPosition{Line: maxL, Character: utf16Len(lines[maxL])},
				}
			}
			symKind := 13 // Variable
			if ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
				symKind = 12 // Function
			}
			var detail string
			if chk != nil && id < len(chk.NodeTypes) && chk.NodeTypes[id] != types.NoType {
				detail = chk.Types.Format(chk.NodeTypes[id])
			}
			decl := callHierarchyDecl{
				item: lspCallHierarchyItem{
					Name:           name,
					Kind:           symKind,
					Detail:         detail,
					URI:            uri,
					Range:          fullRng,
					SelectionRange: selRng,
				},
				calls: make(map[string][]lspRange),
			}
			visitGen++
			collectSubtreeIdentCalls(p, ast.NodeID(n.Left), visited, visitGen, &decl)
			out = append(out, decl)
		}
	}
	return out
}

func collectSubtreeIdentCalls(p *parser.Parser, id ast.NodeID, visited []uint32, gen uint32, decl *callHierarchyDecl) {
	if id == ast.NoNode || int(id) >= len(p.Arena.Nodes) || visited[id] == gen {
		return
	}
	visited[id] = gen
	n := p.Arena.Nodes[id]

	switch n.Kind {
	case ast.KindOpen:
		// Do not descend into imported external module nodes.
	case ast.KindIdent:
		if n.Data != 0 && int(n.TokenIdx) < len(p.Tokens()) {
			callee := p.Arena.Strings.String(token.StringID(n.Data))
			if callee != "" {
				rng := tokenRangeForDecl(p, int(n.TokenIdx), callee)
				if _, seen := decl.calls[callee]; !seen {
					decl.callOrder = append(decl.callOrder, callee)
				}
				decl.calls[callee] = append(decl.calls[callee], rng)
			}
		}
	case ast.KindProgram, ast.KindBlock, ast.KindTuple, ast.KindList, ast.KindArray,
		ast.KindRecordLit, ast.KindRecordType, ast.KindDUType, ast.KindPatTuple,
		ast.KindPatList, ast.KindPatRecord, ast.KindTypeTuple,
		ast.KindSig, ast.KindInterpolatedString, ast.KindActivePattern:
		for _, ch := range p.Arena.ExtraSlice(n.Left, n.Right) {
			collectSubtreeIdentCalls(p, ast.NodeID(ch), visited, gen, decl)
		}
	case ast.KindMember:
		collectSubtreeIdentCalls(p, ast.NodeID(n.Left), visited, gen, decl)
	case ast.KindFunctor:
		if ast.NodeID(n.Left) != ast.NoNode {
			collectSubtreeIdentCalls(p, ast.NodeID(p.Arena.Get(ast.NodeID(n.Left)).Right), visited, gen, decl)
		}
		collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			for _, ch := range p.Arena.ExtraSlice(n.Left, 3) {
				collectSubtreeIdentCalls(p, ast.NodeID(ch), visited, gen, decl)
			}
		} else {
			// Skip n.Left of nested let bindings (collected under their own declaration),
			// and continue walking n.Right (`in` body).
			collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
		}
	case ast.KindIf, ast.KindRange, ast.KindSlice:
		collectSubtreeIdentCalls(p, ast.NodeID(n.Left), visited, gen, decl)
		collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
		collectSubtreeIdentCalls(p, ast.NodeID(n.Data), visited, gen, decl)
	case ast.KindMatchArm:
		collectSubtreeIdentCalls(p, ast.NodeID(n.Data), visited, gen, decl)
		collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
	default:
		collectSubtreeIdentCalls(p, ast.NodeID(n.Left), visited, gen, decl)
		collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
	}
}

func tokenIdxRange(src []byte, toks []token.Token, idx int, fallbackText string) lspRange {
	if idx < 0 || idx >= len(toks) {
		return lspRange{}
	}
	return tokenSpanUTF16(src, toks[idx], fallbackText)
}

func (s *LSPServer) computeDocumentHighlights(uri string, pos lspPosition) []lspDocumentHighlight {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return []lspDocumentHighlight{}
	}
	p := entry.parser

	toks := p.Tokens()
	src := p.Source()
	tokIdx, symName := tokenAtPosition(p, pos)
	if tokIdx < 0 || tokIdx >= len(toks) || toks[tokIdx].Kind != token.TokenIdent || symName == "" {
		return []lspDocumentHighlight{}
	}

	writeTokIdxs := make(map[int]bool)
	if symID, ok := p.Arena.Strings.LookupString(symName); ok {
		for id := 1; id < len(p.Arena.Nodes); id++ {
			n := p.Arena.Nodes[id]
			switch n.Kind {
			case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
				if token.StringID(n.Data) == symID {
					startIdx := int(n.TokenIdx)
					for i := startIdx; i < len(toks) && i <= startIdx+5; i++ {
						if toks[i].Kind == token.TokenIdent && string(toks[i].Slice(src)) == symName {
							writeTokIdxs[i] = true
							break
						}
					}
				}
			case ast.KindLambda:
				if ast.NodeID(n.Left) != ast.NoNode {
					pn := p.Arena.Get(ast.NodeID(n.Left))
					if pn.Kind == ast.KindIdent && token.StringID(pn.Data) == symID {
						writeTokIdxs[int(pn.TokenIdx)] = true
					}
				}
			case ast.KindMutate:
				if ast.NodeID(n.Left) != ast.NoNode {
					ln := p.Arena.Get(ast.NodeID(n.Left))
					if ln.Kind == ast.KindIdent && token.StringID(ln.Data) == symID {
						writeTokIdxs[int(ln.TokenIdx)] = true
					}
				}
			}
		}
	}

	var highlights []lspDocumentHighlight
	for i, tk := range toks {
		if tk.Kind != token.TokenIdent || string(tk.Slice(src)) != symName {
			continue
		}
		isWrite := writeTokIdxs[i]
		if !isWrite {
			for j := i - 1; j >= 0; j-- {
				if toks[j].Kind <= token.TokenSemi {
					continue
				}
				switch toks[j].Kind {
				case token.TokenLet, token.TokenMutable, token.TokenRec, token.TokenUse, token.TokenFn, token.TokenFor:
					isWrite = true
				}
				break
			}
		}
		if !isWrite {
			for j := i + 1; j < len(toks); j++ {
				if toks[j].Kind <= token.TokenSemi {
					continue
				}
				if toks[j].Kind == token.TokenMutate {
					isWrite = true
				}
				break
			}
		}
		kind := 2 // Read
		if isWrite {
			kind = 3 // Write
		}
		highlights = append(highlights, lspDocumentHighlight{
			Range: tokenIdxRange(src, toks, i, symName),
			Kind:  kind,
		})
	}
	if highlights == nil {
		return []lspDocumentHighlight{}
	}
	return highlights
}

type tokenSpanComputer struct {
	arena *ast.Arena
	toks  []token.Token
	spans []nodeIntBounds
	state []uint8 // 0=unvisited, 1=visiting, 2=done
}

func (c *tokenSpanComputer) visit(id ast.NodeID) (int32, int32) {
	if id == ast.NoNode || int(id) >= len(c.arena.Nodes) {
		return -1, -1
	}
	switch c.state[id] {
	case 2:
		b := c.spans[id]
		return b.min, b.max
	case 1:
		return -1, -1
	}
	c.state[id] = 1
	n := c.arena.Nodes[id]
	minT, maxT := int32(-1), int32(-1)
	if n.Kind != ast.KindProgram && n.Kind != ast.KindBlock &&
		(n.TokenIdx > 0 || id == 1) && int(n.TokenIdx) < len(c.toks) && c.toks[n.TokenIdx].Line > 0 {
		idx := int32(n.TokenIdx)
		minT, maxT = idx, idx
		if n.Kind == ast.KindLet || n.Kind == ast.KindLetRec || n.Kind == ast.KindLetMutable || n.Kind == ast.KindUse {
			for j := idx - 1; j >= 0 && j >= idx-3; j-- {
				if c.toks[j].Line == c.toks[idx].Line && (c.toks[j].Kind == token.TokenLet || c.toks[j].Kind == token.TokenUse) {
					minT = j
					break
				}
			}
		}
	}

	switch n.Kind {
	case ast.KindIdent, ast.KindOpen:
		// Leaf node (Ident Left/Right may carry non-NodeID payloads on functor params;
		// Open Left points to an imported external module).
	case ast.KindProgram, ast.KindBlock, ast.KindTuple, ast.KindList, ast.KindArray,
		ast.KindRecordLit, ast.KindRecordType, ast.KindDUType, ast.KindPatTuple,
		ast.KindPatList, ast.KindPatRecord, ast.KindTypeTuple,
		ast.KindSig, ast.KindInterpolatedString, ast.KindActivePattern:
		for _, ch := range c.arena.ExtraSlice(n.Left, n.Right) {
			cMin, cMax := c.visit(ast.NodeID(ch))
			minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		}
	case ast.KindMember:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	case ast.KindFunctor:
		if ast.NodeID(n.Left) != ast.NoNode {
			cMin, cMax := c.visit(ast.NodeID(c.arena.Get(ast.NodeID(n.Left)).Right))
			minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		}
		cMin, cMax := c.visit(ast.NodeID(n.Right))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			for _, ch := range c.arena.ExtraSlice(n.Left, 3) {
				cMin, cMax := c.visit(ast.NodeID(ch))
				minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
			}
		} else {
			cMin, cMax := c.visit(ast.NodeID(n.Left))
			minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
			cMin, cMax = c.visit(ast.NodeID(n.Right))
			minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		}
	case ast.KindIf, ast.KindRange, ast.KindSlice:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Data))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	case ast.KindMatchArm:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Data))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	default:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	}

	c.spans[id] = nodeIntBounds{min: minT, max: maxT}
	c.state[id] = 2
	return minT, maxT
}

func computeAllNodeTokenSpans(arena *ast.Arena, toks []token.Token) []nodeIntBounds {
	n := len(arena.Nodes)
	comp := tokenSpanComputer{
		arena: arena,
		toks:  toks,
		spans: make([]nodeIntBounds, n),
		state: make([]uint8, n),
	}
	for id := 1; id < n; id++ {
		if comp.state[id] == 0 {
			comp.visit(ast.NodeID(id))
		}
	}
	return comp.spans
}

func (e *lspDocAnalysis) getTokenSpans() []nodeIntBounds {
	if e == nil || e.parser == nil {
		return nil
	}
	if e.tokenSpans == nil {
		e.tokenSpans = computeAllNodeTokenSpans(e.parser.Arena, e.parser.Tokens())
	}
	return e.tokenSpans
}

func (e *lspDocAnalysis) getSelectionNodeRanges() []lspRange {
	if e == nil || e.parseErr != nil || e.parser == nil {
		return nil
	}
	if e.selectionReady {
		return e.selectionRanges
	}
	p := e.parser
	toks := p.Tokens()
	src := p.Source()
	spans := e.getTokenSpans()

	nodeRanges := make([]lspRange, 0, len(p.Arena.Nodes))
	seen := make(map[lspRange]struct{}, len(p.Arena.Nodes))
	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		if n.Kind == ast.KindProgram || n.Kind == ast.KindBlock {
			continue
		}
		b := spans[id]
		if b.min >= 0 && b.max >= b.min {
			startRng := tokenIdxRange(src, toks, int(b.min), " ")
			endRng := tokenIdxRange(src, toks, int(b.max), " ")
			r := lspRange{Start: startRng.Start, End: endRng.End}
			if _, dup := seen[r]; !dup {
				seen[r] = struct{}{}
				nodeRanges = append(nodeRanges, r)
			}
		}
	}
	e.selectionRanges = nodeRanges
	e.selectionReady = true
	return e.selectionRanges
}

func rangeContainsPos(r lspRange, pos lspPosition) bool {
	if pos.Line < r.Start.Line || pos.Line > r.End.Line {
		return false
	}
	if pos.Line == r.Start.Line && pos.Character < r.Start.Character {
		return false
	}
	if pos.Line == r.End.Line && pos.Character > r.End.Character {
		return false
	}
	return true
}

func rangeSpanLess(a, b lspRange) bool {
	aLines := a.End.Line - a.Start.Line
	bLines := b.End.Line - b.Start.Line
	if aLines != bLines {
		return aLines < bLines
	}
	aChars := a.End.Character - a.Start.Character
	bChars := b.End.Character - b.Start.Character
	if aChars != bChars {
		return aChars < bChars
	}
	if a.Start.Line != b.Start.Line {
		return a.Start.Line > b.Start.Line
	}
	return a.Start.Character > b.Start.Character
}

func (s *LSPServer) computeSelectionRanges(uri string, positions []lspPosition) []lspSelectionRange {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return []lspSelectionRange{}
	}
	p := entry.parser
	toks := p.Tokens()
	src := p.Source()
	text := entry.text
	lastNL := strings.LastIndexByte(text, '\n')
	lastLineIdx := strings.Count(text, "\n")
	lastLine := text
	if lastNL >= 0 {
		lastLine = text[lastNL+1:]
	}
	docRange := lspRange{
		Start: lspPosition{Line: 0, Character: 0},
		End:   lspPosition{Line: lastLineIdx, Character: utf16Len(lastLine)},
	}

	nodeRanges := entry.getSelectionNodeRanges()

	out := make([]lspSelectionRange, 0, len(positions))
	for _, pos := range positions {
		var cands []lspRange
		if tokIdx, _ := tokenAtPosition(p, pos); tokIdx >= 0 {
			cands = append(cands, tokenIdxRange(src, toks, tokIdx, " "))
		}
		for _, nr := range nodeRanges {
			if rangeContainsPos(nr, pos) {
				cands = append(cands, nr)
			}
		}
		cands = append(cands, docRange)

		sort.Slice(cands, func(i, j int) bool {
			return rangeSpanLess(cands[i], cands[j])
		})

		var unique []lspRange
		for _, r := range cands {
			if len(unique) == 0 || unique[len(unique)-1] != r {
				unique = append(unique, r)
			}
		}

		var head *lspSelectionRange
		for i := len(unique) - 1; i >= 0; i-- {
			head = &lspSelectionRange{
				Range:  unique[i],
				Parent: head,
			}
		}
		if head != nil {
			out = append(out, *head)
		} else {
			out = append(out, lspSelectionRange{Range: docRange})
		}
	}
	return out
}

func (s *LSPServer) computeDocumentLinks(uri string) []lspDocumentLink {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	dirPrefix := "file:///"
	if slashIdx := strings.LastIndex(uri, "/"); slashIdx >= 0 {
		dirPrefix = uri[:slashIdx+1]
	}

	var links []lspDocumentLink
	lines := strings.Split(text, "\n")
	for lineIdx, line := range lines {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "open ") {
			modName := strings.TrimSpace(trimmed[len("open "):])
			if modName != "" && !strings.ContainsAny(modName, " \t") {
				col := strings.Index(line, modName)
				if col >= 0 {
					target := dirPrefix + strings.ToLower(modName) + ".fml"
					for docURI := range s.Docs {
						if strings.HasSuffix(docURI, "/"+modName+".fml") ||
							strings.HasSuffix(docURI, "/"+strings.ToLower(modName)+".fml") {
							target = docURI
							break
						}
					}
					startU16 := utf8ByteOffsetToUTF16(line, col)
					links = append(links, lspDocumentLink{
						Range: lspRange{
							Start: lspPosition{Line: lineIdx, Character: startU16},
							End:   lspPosition{Line: lineIdx, Character: startU16 + utf16Len(modName)},
						},
						Target:  target,
						Tooltip: "Open module " + modName,
					})
				}
			}
		}
	}

	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return links
	}
	p := entry.parser
	toks := p.Tokens()
	src := p.Source()
	for i, tk := range toks {
		if tk.Kind != token.TokenString {
			continue
		}
		raw := string(tk.Slice(src))
		val := strings.Trim(raw, "\"")
		if strings.HasSuffix(val, ".fml") {
			target := val
			if !strings.HasPrefix(target, "file://") {
				target = dirPrefix + strings.TrimPrefix(target, "./")
			}
			links = append(links, lspDocumentLink{
				Range:   tokenIdxRange(src, toks, i, raw),
				Target:  target,
				Tooltip: "Open " + val,
			})
		} else if strings.HasPrefix(val, "http://") || strings.HasPrefix(val, "https://") {
			links = append(links, lspDocumentLink{
				Range:   tokenIdxRange(src, toks, i, raw),
				Target:  val,
				Tooltip: "Open URL " + val,
			})
		}
	}
	return links
}
