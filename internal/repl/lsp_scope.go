package repl

import (
	"net/url"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/project"
	"fml/internal/token"
	"fml/internal/types"
)

const lspRacyModTimeWindow = 15 * time.Millisecond

type fileStamp struct {
	modTime    time.Time
	size       int64
	capturedAt time.Time
}

func (st fileStamp) matches(info os.FileInfo) bool {
	if info.Size() != st.size || !info.ModTime().Equal(st.modTime) {
		return false
	}
	return st.capturedAt.Sub(st.modTime) >= lspRacyModTimeWindow
}

type dirStamp struct {
	modTime    time.Time
	capturedAt time.Time
}

func (st dirStamp) matches(info os.FileInfo) bool {
	if !info.ModTime().Equal(st.modTime) {
		return false
	}
	return st.capturedAt.Sub(st.modTime) >= lspRacyModTimeWindow
}

type projectPathsCacheEntry struct {
	hasManifest    bool
	manifestPath   string
	manifestStamps map[string]fileStamp
	paths          *project.ResolutionPaths
	gen            uint64
}

type modResolveKey struct {
	dir     string
	modName string
}

type modResolveCacheEntry struct {
	path       string
	projectGen uint64
	dirStamps  map[string]dirStamp
}

type dirFMLCacheEntry struct {
	stamp dirStamp
	files []string
}

type workspaceWalkCacheEntry struct {
	roots     []string
	dirStamps map[string]dirStamp
	files     []string
}

type diskDocCacheEntry struct {
	modTime  time.Time
	size     int64
	uri      string
	analysis *lspDocAnalysis
}

type nodeIntBounds struct {
	min int32
	max int32
}

type lspDocAnalysis struct {
	text                  string
	version               int
	parser                *parser.Parser
	root                  ast.NodeID
	parseErr              error
	checker               *types.Checker
	inferErr              error
	warnings              []string
	scopes                *lexicalScopeIndex
	lineBounds            []nodeIntBounds
	tokenSpans            []nodeIntBounds
	selectionRanges       []lspRange
	selectionReady        bool
	callHierarchyDecls    []callHierarchyDecl
	callHierarchyReady    bool
	workspaceSymbols      []lspWorkspaceSymbol
	workspaceSymbolsReady bool
	resilientCache        map[int]*lspDocAnalysis
	lineStarts            []int
	hoverByTok            []ast.NodeID
	hoverBySym            map[token.StringID]ast.NodeID
	hoverReady            bool
	semIdx                *semanticTokenIndex
	commentTokens         []rawSemanticToken
	commentTokensReady    bool
	fullSemTokens         *lspSemanticTokens
	fullSemTokensReady    bool
	completionIdx         *lspCompletionIndex
}

type lexicalDecl struct {
	id         int
	name       string
	tokIdx     int
	rng        lspRange
	isTopLevel bool
	moduleName string
}

type lexicalScopeIndex struct {
	declByTok      map[int]*lexicalDecl
	refToDecl      map[int]*lexicalDecl
	refsByDecl     map[int][]int
	topDecls       map[string]*lexicalDecl
	modDecls       map[string]map[string]*lexicalDecl
	opens          []string
	openTokToMod   map[int]string
	unresolvedRefs map[string][]int
	qualRefs       map[string][]int
	tokToQual      map[int]string
}

func uriToLocalPath(uri string) string {
	if !strings.HasPrefix(uri, "file://") {
		return ""
	}
	u, err := url.Parse(uri)
	if err != nil {
		return strings.TrimPrefix(uri, "file://")
	}
	return u.Path
}

func localPathToURI(path string) string {
	abs, err := filepath.Abs(path)
	if err != nil {
		abs = path
	}
	return "file://" + filepath.ToSlash(abs)
}

func (s *LSPServer) getDocAnalysis(uri string) *lspDocAnalysis {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	ver := 0
	if s.Versions != nil {
		ver = s.Versions[uri]
	}
	if s.cache != nil {
		if entry, ok := s.cache[uri]; ok && entry.text == text && entry.version == ver {
			s.CacheHits++
			return entry
		}
	}
	s.CacheMisses++
	entry := analyzeDocumentText(uri, text, ver)
	if s.cache == nil {
		s.cache = make(map[string]*lspDocAnalysis)
	}
	s.cache[uri] = entry
	return entry
}

func moduleMatchesStemOrDecls(modName, stem string, modDecls map[string]bool) bool {
	if modName == "" {
		return false
	}
	lower := strings.ToLower(modName)
	if lower == stem || strings.ToLower(lspToSnakeCase(modName)) == stem {
		return true
	}
	return modDecls[lower]
}

// invalidateCache drops cached analysis for changedURI, clears any disk caches for
// its local path, and evicts other cached URIs that open or reference modules from it.
func (s *LSPServer) invalidateCache(changedURI string) {
	if lp := uriToLocalPath(changedURI); lp != "" {
		clean := filepath.Clean(lp)
		delete(s.diskCache, clean)
		delete(s.diskDocCache, clean)
		if filepath.Base(clean) == project.ManifestFilename {
			s.projectPathsCache = nil
			s.modResolveCache = nil
			s.dirFMLCache = nil
			s.workspaceWalkCache = nil
			s.projectCacheGen++
		} else {
			delete(s.dirFMLCache, filepath.Dir(clean))
		}
	}
	if s.cache == nil {
		return
	}
	changedStem := strings.ToLower(docURIModuleStem(changedURI))
	changedMods := make(map[string]bool)
	if old, ok := s.cache[changedURI]; ok && old != nil && old.scopes != nil {
		for m := range old.scopes.modDecls {
			changedMods[strings.ToLower(m)] = true
		}
	}
	delete(s.cache, changedURI)

	for otherURI, otherEntry := range s.cache {
		if otherEntry == nil || otherEntry.scopes == nil {
			continue
		}
		depends := false
		for _, openMod := range otherEntry.scopes.opens {
			if moduleMatchesStemOrDecls(openMod, changedStem, changedMods) {
				depends = true
				break
			}
		}
		if !depends {
			for qual := range otherEntry.scopes.qualRefs {
				if dot := strings.IndexByte(qual, '.'); dot > 0 {
					if moduleMatchesStemOrDecls(qual[:dot], changedStem, changedMods) {
						depends = true
						break
					}
				}
			}
		}
		if depends {
			delete(s.cache, otherURI)
		}
	}
}

func analyzeDocumentText(uri, text string, version int) *lspDocAnalysis {
	entry := &lspDocAnalysis{
		text:    text,
		version: version,
	}
	baseDir := ""
	if p := uriToLocalPath(uri); p != "" {
		dir := filepath.Dir(p)
		if info, err := os.Stat(dir); err == nil && info.IsDir() {
			baseDir = dir
		}
	}
	p, root, err := parser.ParseSourceInDir([]byte(text), baseDir, nil)
	entry.parser = p
	entry.root = root
	entry.parseErr = err
	if err != nil {
		return entry
	}
	entry.scopes = buildLexicalScopeIndex(p, root)
	chk := types.NewChecker(p.Arena, nil)
	chk.BaseDir = baseDir
	chk.AttachSource(p.Source(), p.Tokens())
	_, inferErr := chk.Infer(root)
	entry.checker = chk
	entry.inferErr = inferErr
	entry.warnings = chk.Warnings
	if p != nil && p.Arena != nil && p.Arena.Strings != nil {
		p.Arena.Strings.SetConcurrent(true)
	}
	return entry
}

type scopeBuilder struct {
	p          *parser.Parser
	toks       []token.Token
	src        []byte
	idx        *lexicalScopeIndex
	scopes     []map[string]*lexicalDecl
	nextID     int
	currentMod string
}

func buildLexicalScopeIndex(p *parser.Parser, root ast.NodeID) *lexicalScopeIndex {
	idx := &lexicalScopeIndex{
		declByTok:      make(map[int]*lexicalDecl),
		refToDecl:      make(map[int]*lexicalDecl),
		refsByDecl:     make(map[int][]int),
		topDecls:       make(map[string]*lexicalDecl),
		modDecls:       make(map[string]map[string]*lexicalDecl),
		openTokToMod:   make(map[int]string),
		unresolvedRefs: make(map[string][]int),
		qualRefs:       make(map[string][]int),
		tokToQual:      make(map[int]string),
	}
	sb := &scopeBuilder{
		p:      p,
		toks:   p.Tokens(),
		src:    p.Source(),
		idx:    idx,
		scopes: []map[string]*lexicalDecl{make(map[string]*lexicalDecl)},
		nextID: 1,
	}
	sb.walk(root, true)
	for id, refs := range idx.refsByDecl {
		sort.Ints(refs)
		// Deduplicate sorted token indices.
		w := 0
		for _, r := range refs {
			if w == 0 || refs[w-1] != r {
				refs[w] = r
				w++
			}
		}
		idx.refsByDecl[id] = refs[:w]
	}
	return idx
}

func (sb *scopeBuilder) push() {
	sb.scopes = append(sb.scopes, make(map[string]*lexicalDecl))
}

func (sb *scopeBuilder) pop() {
	if len(sb.scopes) > 1 {
		sb.scopes = sb.scopes[:len(sb.scopes)-1]
	}
}

func (sb *scopeBuilder) lookup(name string) *lexicalDecl {
	for i := len(sb.scopes) - 1; i >= 0; i-- {
		if d, ok := sb.scopes[i][name]; ok {
			return d
		}
	}
	return nil
}

func (sb *scopeBuilder) findIdentTokNear(startIdx int, name string) int {
	if name == "" || startIdx < 0 || startIdx >= len(sb.toks) {
		return -1
	}
	limit := startIdx + 8
	if limit > len(sb.toks) {
		limit = len(sb.toks)
	}
	for i := startIdx; i < limit; i++ {
		if sb.toks[i].Kind == token.TokenIdent && string(sb.toks[i].Slice(sb.src)) == name {
			return i
		}
	}
	if string(sb.toks[startIdx].Slice(sb.src)) == name {
		return startIdx
	}
	return -1
}

func (sb *scopeBuilder) bind(name string, tokIdx int, isTop bool) *lexicalDecl {
	if name == "" || name == "_" || tokIdx < 0 || tokIdx >= len(sb.toks) {
		return nil
	}
	d := &lexicalDecl{
		id:         sb.nextID,
		name:       name,
		tokIdx:     tokIdx,
		rng:        tokenIdxRange(sb.src, sb.toks, tokIdx, name),
		isTopLevel: isTop,
		moduleName: sb.currentMod,
	}
	sb.nextID++
	sb.scopes[len(sb.scopes)-1][name] = d
	sb.idx.declByTok[tokIdx] = d
	sb.idx.refsByDecl[d.id] = append(sb.idx.refsByDecl[d.id], tokIdx)
	if isTop && sb.currentMod == "" {
		sb.idx.topDecls[name] = d
	}
	if sb.currentMod != "" {
		mm := sb.idx.modDecls[sb.currentMod]
		if mm == nil {
			mm = make(map[string]*lexicalDecl)
			sb.idx.modDecls[sb.currentMod] = mm
		}
		mm[name] = d
	}
	return d
}

func (sb *scopeBuilder) recordRef(name string, tokIdx int) {
	if name == "" || tokIdx < 0 || tokIdx >= len(sb.toks) {
		return
	}
	if d := sb.lookup(name); d != nil {
		sb.idx.refToDecl[tokIdx] = d
		sb.idx.refsByDecl[d.id] = append(sb.idx.refsByDecl[d.id], tokIdx)
		return
	}
	sb.idx.unresolvedRefs[name] = append(sb.idx.unresolvedRefs[name], tokIdx)
}

func (sb *scopeBuilder) bindPattern(patID ast.NodeID, isTop bool) {
	if patID == ast.NoNode || int(patID) >= len(sb.p.Arena.Nodes) {
		return
	}
	n := *sb.p.Arena.Get(patID)
	s := sb.p.Arena.Strings
	switch n.Kind {
	case ast.KindPatVar:
		name := s.String(token.StringID(n.Data))
		tokIdx := sb.findIdentTokNear(int(n.TokenIdx), name)
		sb.bind(name, tokIdx, isTop)
	case ast.KindPatAs:
		sb.bindPattern(ast.NodeID(n.Left), isTop)
		alias := s.String(token.StringID(n.Data))
		// Locate `as <alias>` token after inner pattern.
		start := int(n.TokenIdx)
		for i := start; i < len(sb.toks) && i <= start+16; i++ {
			if sb.toks[i].Kind == token.TokenAs && i+1 < len(sb.toks) && string(sb.toks[i+1].Slice(sb.src)) == alias {
				sb.bind(alias, i+1, isTop)
				break
			}
		}
	case ast.KindPatAnd:
		sb.bindPattern(ast.NodeID(n.Left), isTop)
		sb.bindPattern(ast.NodeID(n.Right), isTop)
	case ast.KindPatTuple, ast.KindPatList, ast.KindPatArray:
		for _, ch := range sb.p.Arena.ExtraSlice(n.Left, n.Right) {
			sb.bindPattern(ast.NodeID(ch), isTop)
		}
	case ast.KindPatCons:
		sb.bindPattern(ast.NodeID(n.Left), isTop)
		sb.bindPattern(ast.NodeID(n.Right), isTop)
	case ast.KindPatRecord:
		for _, ch := range sb.p.Arena.ExtraSlice(n.Left, n.Right) {
			fn := sb.p.Arena.Get(ast.NodeID(ch))
			sb.bindPattern(ast.NodeID(fn.Left), isTop)
		}
	case ast.KindPatDU:
		tag := s.String(token.StringID(n.Data))
		tokIdx := sb.findIdentTokNear(int(n.TokenIdx), tag)
		sb.recordRef(tag, tokIdx)
		if n.Left != 0 {
			sb.bindPattern(ast.NodeID(n.Left), isTop)
		}
	case ast.KindTypeAnnot:
		sb.bindPattern(ast.NodeID(n.Left), isTop)
		sb.walk(ast.NodeID(n.Right), false)
	case ast.KindIdent:
		name := s.String(token.StringID(n.Data))
		tokIdx := sb.findIdentTokNear(int(n.TokenIdx), name)
		sb.bind(name, tokIdx, isTop)
	}
}

func (sb *scopeBuilder) walk(id ast.NodeID, isTop bool) {
	if id == ast.NoNode || int(id) >= len(sb.p.Arena.Nodes) {
		return
	}
	n := *sb.p.Arena.Get(id)
	s := sb.p.Arena.Strings

	switch n.Kind {
	case ast.KindProgram:
		for _, ch := range sb.p.Arena.ExtraSlice(n.Left, n.Right) {
			sb.walk(ast.NodeID(ch), true)
		}

	case ast.KindBlock:
		if !isTop {
			sb.push()
			defer sb.pop()
		}
		for _, ch := range sb.p.Arena.ExtraSlice(n.Left, n.Right) {
			sb.walk(ast.NodeID(ch), isTop)
		}

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		isRec := n.Kind == ast.KindLetRec || (n.Flags&ast.FlagRec != 0)
		// Mutual recursion chain: let rec f ... and g ...
		if isRec && n.Right != 0 && sb.p.Arena.Get(ast.NodeID(n.Right)).Kind == ast.KindLetRec {
			var group []ast.NodeID
			curr := id
			var tail ast.NodeID
			for curr != ast.NoNode {
				cn := *sb.p.Arena.Get(curr)
				if cn.Kind != ast.KindLetRec {
					tail = curr
					break
				}
				name := s.String(token.StringID(cn.Data))
				tokIdx := sb.findIdentTokNear(int(cn.TokenIdx), name)
				sb.bind(name, tokIdx, isTop)
				group = append(group, curr)
				curr = ast.NodeID(cn.Right)
			}
			for _, gid := range group {
				gn := *sb.p.Arena.Get(gid)
				sb.walk(ast.NodeID(gn.Left), false)
			}
			if tail != ast.NoNode {
				sb.walk(tail, false)
			}
			return
		}
		if n.Op == 1 {
			extra := sb.p.Arena.ExtraSlice(n.Left, 3)
			patID := ast.NodeID(extra[0])
			rhsID := ast.NodeID(extra[1])
			inID := ast.NodeID(extra[2])
			sb.walk(rhsID, false)
			if inID != ast.NoNode {
				sb.push()
				sb.bindPattern(patID, false)
				sb.walk(inID, false)
				sb.pop()
			} else {
				sb.bindPattern(patID, isTop)
			}
			return
		}
		name := s.String(token.StringID(n.Data))
		tokIdx := sb.findIdentTokNear(int(n.TokenIdx), name)
		if n.Right != 0 {
			if isRec {
				sb.push()
				sb.bind(name, tokIdx, false)
				sb.walk(ast.NodeID(n.Left), false)
				sb.walk(ast.NodeID(n.Right), false)
				sb.pop()
			} else {
				sb.walk(ast.NodeID(n.Left), false)
				sb.push()
				sb.bind(name, tokIdx, false)
				sb.walk(ast.NodeID(n.Right), false)
				sb.pop()
			}
			return
		}
		if isRec {
			sb.bind(name, tokIdx, isTop)
			sb.walk(ast.NodeID(n.Left), false)
		} else {
			sb.walk(ast.NodeID(n.Left), false)
			sb.bind(name, tokIdx, isTop)
		}

	case ast.KindLambda:
		sb.push()
		if n.Left != 0 {
			paramNode := *sb.p.Arena.Get(ast.NodeID(n.Left))
			if paramNode.Kind == ast.KindTypeAnnot {
				sb.bindPattern(ast.NodeID(paramNode.Left), false)
				sb.walk(ast.NodeID(paramNode.Right), false)
			} else if paramNode.Kind != ast.KindUnit {
				sb.bindPattern(ast.NodeID(n.Left), false)
			}
		} else if n.Data != 0 {
			name := s.String(token.StringID(n.Data))
			tokIdx := sb.findIdentTokNear(int(n.TokenIdx), name)
			sb.bind(name, tokIdx, false)
		}
		sb.walk(ast.NodeID(n.Right), false)
		sb.pop()

	case ast.KindIdent, ast.KindTypeIdent:
		name := s.String(token.StringID(n.Data))
		tokIdx := sb.findIdentTokNear(int(n.TokenIdx), name)
		sb.recordRef(name, tokIdx)

	case ast.KindFieldAccess:
		sb.walk(ast.NodeID(n.Left), false)
		leftNode := sb.p.Arena.Get(ast.NodeID(n.Left))
		member := s.String(token.StringID(n.Data))
		if leftNode.Kind == ast.KindIdent && member != "" {
			modName := s.String(token.StringID(leftNode.Data))
			// Find member token right after `.`
			memTokIdx := -1
			for i := int(n.TokenIdx); i < len(sb.toks) && i <= int(n.TokenIdx)+3; i++ {
				if sb.toks[i].Kind == token.TokenIdent && string(sb.toks[i].Slice(sb.src)) == member {
					memTokIdx = i
					break
				}
			}
			if memTokIdx >= 0 {
				if mm, ok := sb.idx.modDecls[modName]; ok {
					if d, ok := mm[member]; ok {
						sb.idx.refToDecl[memTokIdx] = d
						sb.idx.refsByDecl[d.id] = append(sb.idx.refsByDecl[d.id], memTokIdx)
						return
					}
				}
				qual := modName + "." + member
				sb.idx.qualRefs[qual] = append(sb.idx.qualRefs[qual], memTokIdx)
				sb.idx.tokToQual[memTokIdx] = qual
			}
		}

	case ast.KindOpen:
		modName := s.String(token.StringID(n.Data))
		if modName != "" {
			sb.idx.opens = append(sb.idx.opens, modName)
			if tokIdx := sb.findIdentTokNear(int(n.TokenIdx), modName); tokIdx >= 0 {
				sb.idx.openTokToMod[tokIdx] = modName
			}
		}

	case ast.KindModule:
		modName := s.String(token.StringID(n.Data))
		tokIdx := sb.findIdentTokNear(int(n.TokenIdx), modName)
		sb.bind(modName, tokIdx, isTop)
		prevMod := sb.currentMod
		if prevMod != "" {
			sb.currentMod = prevMod + "." + modName
		} else {
			sb.currentMod = modName
		}
		sb.push()
		sb.walk(ast.NodeID(n.Left), true)
		sb.pop()
		sb.currentMod = prevMod

	case ast.KindFunctor:
		fName := s.String(token.StringID(n.Data))
		tokIdx := sb.findIdentTokNear(int(n.TokenIdx), fName)
		sb.bind(fName, tokIdx, isTop)
		sb.push()
		if n.Left != 0 {
			pn := *sb.p.Arena.Get(ast.NodeID(n.Left))
			argName := s.String(token.StringID(pn.Data))
			sb.bind(argName, sb.findIdentTokNear(int(pn.TokenIdx), argName), false)
		}
		sb.walk(ast.NodeID(n.Right), false)
		sb.pop()

	case ast.KindRecordType:
		name := s.String(token.StringID(n.Data))
		sb.bind(name, sb.findIdentTokNear(int(n.TokenIdx), name), isTop)
		for _, fID := range sb.p.Arena.ExtraSlice(n.Left, n.Right) {
			fn := sb.p.Arena.Get(ast.NodeID(fID))
			sb.walk(ast.NodeID(fn.Left), false)
		}

	case ast.KindDUType:
		name := s.String(token.StringID(n.Data))
		sb.bind(name, sb.findIdentTokNear(int(n.TokenIdx), name), isTop)
		for _, cID := range sb.p.Arena.ExtraSlice(n.Left, n.Right) {
			cn := sb.p.Arena.Get(ast.NodeID(cID))
			cName := s.String(token.StringID(cn.Data))
			sb.bind(cName, sb.findIdentTokNear(int(cn.TokenIdx), cName), isTop)
			if cn.Left != 0 {
				sb.walk(ast.NodeID(cn.Left), false)
			}
		}

	case ast.KindTypeAlias, ast.KindExceptionDecl, ast.KindMeasure, ast.KindTypeProvider, ast.KindSig:
		name := s.String(token.StringID(n.Data))
		sb.bind(name, sb.findIdentTokNear(int(n.TokenIdx), name), isTop)
		if n.Kind != ast.KindSig {
			sb.walk(ast.NodeID(n.Left), false)
		}

	case ast.KindClass:
		name := s.String(token.StringID(n.Data))
		sb.bind(name, sb.findIdentTokNear(int(n.TokenIdx), name), isTop)
		sb.push()
		sb.bindPattern(ast.NodeID(n.Left), false)
		sb.walk(ast.NodeID(n.Right), false)
		sb.pop()

	case ast.KindInterface, ast.KindTypeExt, ast.KindObjExpr:
		if n.Kind == ast.KindInterface {
			name := s.String(token.StringID(n.Data))
			sb.bind(name, sb.findIdentTokNear(int(n.TokenIdx), name), isTop)
		}
		sb.walk(ast.NodeID(n.Left), false)

	case ast.KindMember:
		sb.push()
		if n.Right != 0 {
			recv := s.String(token.StringID(n.Right))
			sb.bind(recv, sb.findIdentTokNear(int(n.TokenIdx), recv), false)
		}
		sb.walk(ast.NodeID(n.Left), false)
		sb.pop()

	case ast.KindActivePattern:
		items := sb.p.Arena.ExtraSlice(n.Left, n.Right)
		for i := 0; i < len(items)-1; i++ {
			tn := sb.p.Arena.Get(ast.NodeID(items[i]))
			tName := s.String(token.StringID(tn.Data))
			sb.bind(tName, sb.findIdentTokNear(int(n.TokenIdx), tName), isTop)
		}
		if len(items) > 0 {
			sb.walk(ast.NodeID(items[len(items)-1]), false)
		}

	case ast.KindMatch, ast.KindTryWith:
		sb.walk(ast.NodeID(n.Left), false)
		armsBlock := sb.p.Arena.Get(ast.NodeID(n.Right))
		for _, armID := range sb.p.Arena.ExtraSlice(armsBlock.Left, armsBlock.Right) {
			arm := sb.p.Arena.Get(ast.NodeID(armID))
			sb.push()
			sb.bindPattern(ast.NodeID(arm.Left), false)
			if arm.Data != 0 {
				g := sb.p.Arena.Get(ast.NodeID(arm.Data))
				sb.walk(ast.NodeID(g.Left), false)
			}
			sb.walk(ast.NodeID(arm.Right), false)
			sb.pop()
		}

	case ast.KindForIn, ast.KindForTo:
		sb.walk(ast.NodeID(n.Left), false)
		sb.push()
		vName := s.String(token.StringID(n.Data))
		sb.bind(vName, sb.findIdentTokNear(int(n.TokenIdx), vName), false)
		sb.walk(ast.NodeID(n.Right), false)
		sb.pop()

	case ast.KindBindBang:
		sb.walk(ast.NodeID(n.Left), false)
		if n.Data != 0 {
			vName := s.String(token.StringID(n.Data))
			sb.bind(vName, sb.findIdentTokNear(int(n.TokenIdx), vName), false)
		}

	case ast.KindTuple, ast.KindList, ast.KindArray, ast.KindTypeTuple, ast.KindInterpolatedString:
		for _, ch := range sb.p.Arena.ExtraSlice(n.Left, n.Right) {
			sb.walk(ast.NodeID(ch), false)
		}

	case ast.KindRecordLit:
		if n.Data != 0 {
			sb.walk(ast.NodeID(n.Data), false)
		}
		for _, ch := range sb.p.Arena.ExtraSlice(n.Left, n.Right) {
			fn := sb.p.Arena.Get(ast.NodeID(ch))
			sb.walk(ast.NodeID(fn.Left), false)
		}

	case ast.KindIf, ast.KindRange, ast.KindSlice:
		sb.walk(ast.NodeID(n.Left), false)
		sb.walk(ast.NodeID(n.Right), false)
		if n.Data != 0 {
			sb.walk(ast.NodeID(n.Data), false)
		}

	case ast.KindApply, ast.KindInfix, ast.KindPipeRight, ast.KindPipeLeft,
		ast.KindCompose, ast.KindWhile, ast.KindTryFinally,
		ast.KindMutate, ast.KindTypeAnnot, ast.KindTypeArrow, ast.KindTypeApp:
		sb.walk(ast.NodeID(n.Left), false)
		sb.walk(ast.NodeID(n.Right), false)

	case ast.KindPrefix, ast.KindOption, ast.KindResult, ast.KindRaise, ast.KindLazy,
		ast.KindCompExpr, ast.KindSeq, ast.KindReturn, ast.KindAttr, ast.KindQuote, ast.KindInterpHole:
		sb.walk(ast.NodeID(n.Left), false)
	}
}

func docURIModuleStem(uri string) string {
	base := uri
	if slash := strings.LastIndex(base, "/"); slash >= 0 {
		base = base[slash+1:]
	}
	return strings.TrimSuffix(base, ".fml")
}

func (s *LSPServer) getProjectPaths(startDir string) (*project.ResolutionPaths, uint64) {
	if startDir == "" {
		return nil, s.projectCacheGen
	}
	cleanDir := filepath.Clean(startDir)
	if s.projectPathsCache != nil {
		if cached, ok := s.projectPathsCache[cleanDir]; ok {
			if cached.hasManifest {
				valid := true
				for mp, st := range cached.manifestStamps {
					info, err := os.Stat(mp)
					if err != nil || info.IsDir() || !st.matches(info) {
						valid = false
						break
					}
				}
				if valid {
					return cached.paths, cached.gen
				}
			} else {
				// Negative cache: re-check only if a local fml.toml appeared in cleanDir.
				if _, err := os.Stat(filepath.Join(cleanDir, project.ManifestFilename)); os.IsNotExist(err) {
					return nil, cached.gen
				}
			}
		}
	}

	s.projectCacheGen++
	gen := s.projectCacheGen
	entry := &projectPathsCacheEntry{gen: gen}

	manifestPath, err := project.DiscoverPath(cleanDir)
	if err == nil && manifestPath != "" {
		if manifest, loadErr := project.Load(manifestPath); loadErr == nil && manifest != nil {
			if paths, resErr := manifest.ResolvePaths(); resErr == nil && paths != nil {
				now := time.Now()
				stamps := make(map[string]fileStamp, len(paths.Manifests)+1)
				recordStamp := func(mp string) {
					if mp == "" {
						return
					}
					if _, exists := stamps[mp]; exists {
						return
					}
					if info, stErr := os.Stat(mp); stErr == nil && !info.IsDir() {
						stamps[mp] = fileStamp{modTime: info.ModTime(), size: info.Size(), capturedAt: now}
					}
				}
				recordStamp(manifestPath)
				for _, mp := range paths.Manifests {
					recordStamp(mp)
				}
				entry.hasManifest = true
				entry.manifestPath = manifestPath
				entry.manifestStamps = stamps
				entry.paths = paths
			}
		}
	}

	if s.projectPathsCache == nil {
		s.projectPathsCache = make(map[string]*projectPathsCacheEntry)
	}
	s.projectPathsCache[cleanDir] = entry
	return entry.paths, entry.gen
}

func (s *LSPServer) getDirFMLFiles(dir string) []string {
	if dir == "" {
		return nil
	}
	cleanDir := filepath.Clean(dir)
	info, err := os.Stat(cleanDir)
	if err != nil || !info.IsDir() {
		delete(s.dirFMLCache, cleanDir)
		return nil
	}
	if s.dirFMLCache != nil {
		if cached, ok := s.dirFMLCache[cleanDir]; ok && cached.stamp.matches(info) {
			return cached.files
		}
	}
	entries, err := os.ReadDir(cleanDir)
	if err != nil {
		return nil
	}
	now := time.Now()
	files := make([]string, 0, len(entries))
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".fml") {
			continue
		}
		files = append(files, e.Name())
	}
	if s.dirFMLCache == nil {
		s.dirFMLCache = make(map[string]*dirFMLCacheEntry)
	}
	s.dirFMLCache[cleanDir] = &dirFMLCacheEntry{
		stamp: dirStamp{modTime: info.ModTime(), capturedAt: now},
		files: files,
	}
	return files
}

func (s *LSPServer) loadDiskDocAnalysis(clean string, info os.FileInfo) (string, *lspDocAnalysis) {
	if s.diskDocCache != nil {
		if cached, ok := s.diskDocCache[clean]; ok && cached.size == info.Size() && cached.modTime.Equal(info.ModTime()) {
			s.CacheHits++
			return cached.uri, cached.analysis
		}
	}
	b, readErr := os.ReadFile(clean)
	if readErr != nil {
		return "", nil
	}
	s.CacheMisses++
	targetURI := localPathToURI(clean)
	ent := analyzeDocumentText(targetURI, string(b), 0)
	if s.diskDocCache == nil {
		s.diskDocCache = make(map[string]*diskDocCacheEntry)
	}
	s.diskDocCache[clean] = &diskDocCacheEntry{
		modTime:  info.ModTime(),
		size:     info.Size(),
		uri:      targetURI,
		analysis: ent,
	}
	return targetURI, ent
}

func (s *LSPServer) findModuleDocAnalysis(fromURI, modName string) (string, *lspDocAnalysis) {
	// 1. Prefer open documents in the workspace matching module name or filename.
	var uris []string
	for u := range s.Docs {
		if u == fromURI {
			continue
		}
		uris = append(uris, u)
	}
	sort.Strings(uris)
	lowerMod := strings.ToLower(modName)
	snakeMod := strings.ToLower(lspToSnakeCase(modName))
	for _, u := range uris {
		stem := strings.ToLower(docURIModuleStem(u))
		if stem == lowerMod || stem == snakeMod {
			return u, s.getDocAnalysis(u)
		}
		if ent := s.getDocAnalysis(u); ent != nil && ent.scopes != nil {
			if _, ok := ent.scopes.modDecls[modName]; ok {
				return u, ent
			}
		}
	}

	// 2. Fallback to disk via cached fml.toml manifest paths and fromURI's directory.
	local := uriToLocalPath(fromURI)
	if local == "" {
		return "", nil
	}
	dir := filepath.Clean(filepath.Dir(local))
	paths, projGen := s.getProjectPaths(dir)
	var searchDirs []string
	var depDirs map[string][]string
	if paths != nil {
		searchDirs = paths.SearchDirs
		depDirs = paths.DepDirs
	}

	key := modResolveKey{dir: dir, modName: modName}
	if s.modResolveCache != nil {
		if cached, ok := s.modResolveCache[key]; ok && cached.projectGen == projGen {
			if cached.path != "" {
				if info, err := os.Stat(cached.path); err == nil && !info.IsDir() {
					return s.loadDiskDocAnalysis(cached.path, info)
				}
			} else {
				valid := true
				for d, st := range cached.dirStamps {
					info, err := os.Stat(d)
					if err != nil || !info.IsDir() || !st.matches(info) {
						valid = false
						break
					}
				}
				if valid {
					return "", nil
				}
			}
		}
	}

	if s.modResolveCache == nil {
		s.modResolveCache = make(map[modResolveKey]*modResolveCacheEntry)
	}
	if cand, ok := project.ResolveModuleFile(modName, dir, searchDirs, depDirs); ok {
		clean := filepath.Clean(cand)
		if info, err := os.Stat(clean); err == nil && !info.IsDir() {
			s.modResolveCache[key] = &modResolveCacheEntry{
				path:       clean,
				projectGen: projGen,
			}
			return s.loadDiskDocAnalysis(clean, info)
		}
	}

	// Record negative lookup with directory mtimes so newly added files invalidate automatically.
	now := time.Now()
	dirStamps := make(map[string]dirStamp, 1+len(searchDirs))
	recordDir := func(d string) {
		if d == "" {
			return
		}
		cleanD := filepath.Clean(d)
		if _, exists := dirStamps[cleanD]; exists {
			return
		}
		if info, err := os.Stat(cleanD); err == nil && info.IsDir() {
			dirStamps[cleanD] = dirStamp{modTime: info.ModTime(), capturedAt: now}
		}
	}
	recordDir(dir)
	for _, sd := range searchDirs {
		recordDir(sd)
	}
	for _, dirs := range depDirs {
		for _, dd := range dirs {
			recordDir(dd)
		}
	}
	s.modResolveCache[key] = &modResolveCacheEntry{
		path:       "",
		projectGen: projGen,
		dirStamps:  dirStamps,
	}
	return "", nil
}

func lspToSnakeCase(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c >= 'A' && c <= 'Z' {
			if i > 0 && s[i-1] != '.' && s[i-1] != '_' {
				b.WriteByte('_')
			}
			b.WriteByte(c + ('a' - 'A'))
		} else {
			b.WriteByte(c)
		}
	}
	return b.String()
}

func (s *LSPServer) resolveCrossFileDecl(uri string, entry *lspDocAnalysis, tokIdx int, symName string) (string, *lexicalDecl, *lspDocAnalysis) {
	if entry == nil || entry.scopes == nil {
		return "", nil, nil
	}
	// Qualified reference `Mod.member`
	if qual, ok := entry.scopes.tokToQual[tokIdx]; ok {
		parts := strings.SplitN(qual, ".", 2)
		if len(parts) == 2 {
			modName, member := parts[0], parts[1]
			if mm, ok := entry.scopes.modDecls[modName]; ok {
				if d, ok := mm[member]; ok {
					return uri, d, entry
				}
			}
			if tURI, tEntry := s.findModuleDocAnalysis(uri, modName); tEntry != nil && tEntry.scopes != nil {
				if mm, ok := tEntry.scopes.modDecls[modName]; ok {
					if d, ok := mm[member]; ok {
						return tURI, d, tEntry
					}
				}
				if d, ok := tEntry.scopes.topDecls[member]; ok {
					return tURI, d, tEntry
				}
			}
		}
	}
	// Opened module reference
	for _, modName := range entry.scopes.opens {
		if mm, ok := entry.scopes.modDecls[modName]; ok {
			if d, ok := mm[symName]; ok {
				return uri, d, entry
			}
		}
		if tURI, tEntry := s.findModuleDocAnalysis(uri, modName); tEntry != nil && tEntry.scopes != nil {
			if mm, ok := tEntry.scopes.modDecls[modName]; ok {
				if d, ok := mm[symName]; ok {
					return tURI, d, tEntry
				}
			}
			if d, ok := tEntry.scopes.topDecls[symName]; ok {
				return tURI, d, tEntry
			}
		}
	}
	return "", nil, nil
}
