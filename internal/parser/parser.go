// Package parser implements a recursive descent and Pratt precedence parser
// for FML. It lowers token streams directly into a flat ast.Arena.
// The parser reads the flat token array, resolves precedence in a Pratt loop,
// and writes 24-byte Node structs into the Arena without interface trees.
package parser

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"unsafe"

	"fml/internal/ast"
	"fml/internal/lexer"
	"fml/internal/project"
	"fml/internal/token"
)

// Parser lowers a flat token slice into an ast.Arena.
// It stores flat state: source bytes, token slice, current cursor, and Arena pointer.
type Parser struct {
	src                []byte
	tokens             []token.Token
	pos                int
	tokOffset          uint32
	Arena              *ast.Arena
	BaseDir            string
	SearchDirs         []string
	DepDirs            map[string][]string
	LoadedModules      map[string]bool
	visitingFiles      map[string]bool
	loadedFiles        map[string]bool
	openState          *openParseState
	Errors             []string
	placeholderParams  []ast.NodeID
	placeholderBase    int
	barePlaceholder    ast.NodeID
	scratch            []uint32
	byteBuf            []byte
	declaredTypes      map[token.StringID]struct{}
	declaredTypesBuilt bool
	sidArg0            token.StringID
	sidUnderscore      token.StringID
	sidUnit            token.StringID
	sidMatchArg        token.StringID
}

type openResolveKey struct {
	baseDir string
	modName string
}

type openResolveEntry struct {
	searchDirs []string
	depDirs    map[string][]string
	cand       string
	canon      string
	found      bool
}

// openParseState caches module resolution results, parsed canonical file AST
// blocks, and a reusable lexer token buffer across recursive parseOpen calls.
type openParseState struct {
	resolved    map[openResolveKey][]openResolveEntry
	parsedFiles map[string]ast.NodeID
	subTokBuf   []token.Token
}

func (p *Parser) ensureOpenState() *openParseState {
	if p.openState == nil {
		p.openState = &openParseState{
			resolved:    make(map[openResolveKey][]openResolveEntry, 16),
			parsedFiles: make(map[string]ast.NodeID, 8),
		}
	}
	return p.openState
}

func searchDirsEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	if len(a) == 0 {
		return true
	}
	if &a[0] == &b[0] {
		return true
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func depDirsEqual(a, b map[string][]string) bool {
	if len(a) != len(b) {
		return false
	}
	if len(a) == 0 {
		return true
	}
	for k, av := range a {
		bv, ok := b[k]
		if !ok || !searchDirsEqual(av, bv) {
			return false
		}
	}
	return true
}

// New creates a Parser over src and tokens writing into arena.
func New(src []byte, tokens []token.Token, arena *ast.Arena) *Parser {
	return newWithPath("", src, tokens, arena, false)
}

func newWithPath(path string, src []byte, tokens []token.Token, arena *ast.Arena, ownedTokens bool) *Parser {
	if arena == nil {
		nodeCap := max(256, len(tokens))
		extraCap := max(256, len(tokens)/2)
		byteCap := max(1024, len(src)/2)
		symCap := max(128, len(tokens)/4)
		arena = ast.NewArena(nodeCap, extraCap, token.NewLocalStringTable(byteCap, symCap))
	}
	var tokOffset uint32
	if ownedTokens {
		tokOffset = arena.AddOwnedSource(path, src, tokens)
	} else {
		tokOffset = arena.AddSource(path, src, tokens)
	}
	return &Parser{
		src:       src,
		tokens:    tokens,
		pos:       0,
		tokOffset: tokOffset,
		Arena:     arena,
		scratch:   make([]uint32, 0, 64),
	}
}

func (p *Parser) curTokIdx() uint32 {
	return p.tokOffset + uint32(p.pos)
}

func (p *Parser) prevTokIdx() uint32 {
	if p.pos <= 0 {
		return ast.NoToken
	}
	return p.tokOffset + uint32(p.pos-1)
}

func canonicalPath(path string) string {
	if path == "" {
		return ""
	}
	if abs, err := filepath.Abs(path); err == nil {
		path = abs
	}
	if resolved, err := filepath.EvalSymlinks(path); err == nil {
		return resolved
	}
	return filepath.Clean(path)
}

func appendSearchDir(dirs []string, dir string) []string {
	if dir == "" {
		return dirs
	}
	clean := filepath.Clean(dir)
	for _, d := range dirs {
		if d == dir || d == clean || filepath.Clean(d) == clean {
			return dirs
		}
	}
	out := make([]string, len(dirs)+1)
	copy(out, dirs)
	out[len(dirs)] = dir
	return out
}

// Source returns the raw byte buffer backing the parsed tokens.
func (p *Parser) Source() []byte { return p.src }

// Tokens returns the flat token slice produced by the lexer.
func (p *Parser) Tokens() []token.Token { return p.tokens }

// ParseSource is a convenience helper that lexes src (with off-side rules)
// and parses the full compilation unit into a fresh or provided Arena.
func ParseSource(src []byte, arena *ast.Arena) (*Parser, ast.NodeID, error) {
	return ParseSourceInDir(src, "", arena)
}

func (p *Parser) configureProjectPaths(startPath string) {
	if startPath == "" {
		return
	}
	manifest, err := project.Discover(startPath)
	if err != nil {
		p.Errors = append(p.Errors, fmt.Sprintf("fml.toml error: %v", err))
		return
	}
	if manifest == nil {
		return
	}
	paths, err := manifest.ResolvePaths()
	if err != nil {
		p.Errors = append(p.Errors, fmt.Sprintf("fml.toml error: %v", err))
		return
	}
	if paths == nil {
		return
	}
	p.SearchDirs = paths.SearchDirs
	p.DepDirs = paths.DepDirs
}

// ParseSourceInDir lexes and parses src with BaseDir configured for multi-file
// `open` module resolution and compile-time type provider file loading.
func ParseSourceInDir(src []byte, baseDir string, arena *ast.Arena) (*Parser, ast.NodeID, error) {
	lex := lexer.New(src, nil)
	toks := lex.ScanAll()
	p := newWithPath("", src, toks, arena, true)
	p.BaseDir = baseDir
	p.configureProjectPaths(baseDir)
	root := p.ParseProgram()
	if len(p.Errors) > 0 {
		return p, root, fmt.Errorf("parse error: %s", p.Errors[0])
	}
	return p, root, nil
}

// ParseSourceWithPaths lexes and parses src using pre-resolved project paths,
// skipping fml.toml discovery and manifest parsing. Pass paths == nil when no
// project manifest applies to avoid redundant upward directory walks.
func ParseSourceWithPaths(src []byte, baseDir string, paths *project.ResolutionPaths, arena *ast.Arena) (*Parser, ast.NodeID, error) {
	lex := lexer.New(src, nil)
	toks := lex.ScanAll()
	p := newWithPath("", src, toks, arena, true)
	p.BaseDir = baseDir
	if paths != nil {
		p.SearchDirs = paths.SearchDirs
		p.DepDirs = paths.DepDirs
	}
	root := p.ParseProgram()
	if len(p.Errors) > 0 {
		return p, root, fmt.Errorf("parse error: %s", p.Errors[0])
	}
	return p, root, nil
}

// ParseFile reads path from disk and parses it with multi-file `open` resolution
// rooted at filepath.Dir(path) and any discovered fml.toml manifest.
func ParseFile(path string, arena *ast.Arena) (*Parser, ast.NodeID, error) {
	return parseFileInternal(path, nil, true, arena)
}

// ParseFileWithPaths reads path from disk and parses it using pre-resolved
// project paths, skipping fml.toml discovery and manifest parsing.
func ParseFileWithPaths(path string, paths *project.ResolutionPaths, arena *ast.Arena) (*Parser, ast.NodeID, error) {
	return parseFileInternal(path, paths, false, arena)
}

func parseFileInternal(path string, paths *project.ResolutionPaths, discoverProject bool, arena *ast.Arena) (*Parser, ast.NodeID, error) {
	src, err := os.ReadFile(path)
	if err != nil {
		return nil, ast.NoNode, err
	}
	baseDir := filepath.Dir(path)
	lex := lexer.New(src, nil)
	toks := lex.ScanAll()
	p := newWithPath(path, src, toks, arena, true)
	p.BaseDir = baseDir
	if discoverProject {
		p.configureProjectPaths(path)
	} else if paths != nil {
		p.SearchDirs = paths.SearchDirs
		p.DepDirs = paths.DepDirs
	}
	baseName := filepath.Base(path)
	if ext := filepath.Ext(baseName); ext != "" {
		baseName = baseName[:len(baseName)-len(ext)]
	}
	if p.LoadedModules == nil {
		p.LoadedModules = make(map[string]bool, 8)
	}
	p.LoadedModules[baseName] = true
	canon := canonicalPath(path)
	p.visitingFiles = map[string]bool{canon: true}
	p.loadedFiles = make(map[string]bool, 8)
	root := p.ParseProgram()
	delete(p.visitingFiles, canon)
	p.loadedFiles[canon] = true
	if len(p.Errors) > 0 {
		return p, root, fmt.Errorf("parse error: %s", p.Errors[0])
	}
	return p, root, nil
}

// ParseProgram parses a full sequence of top-level declarations and expressions.
func (p *Parser) ParseProgram() ast.NodeID {
	mark := len(p.scratch)
	p.skipSeparators()
	for !p.isEOF() {
		stmt := p.parseTopLevelItem()
		if stmt != ast.NoNode {
			p.scratch = append(p.scratch, uint32(stmt))
		}
		p.skipSeparators()
	}
	start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
	p.scratch = p.scratch[:mark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindProgram,
		TokenIdx: ast.NoToken,
		Left:     start,
		Right:    count,
	})
}

func (p *Parser) parseTopLevelItem() ast.NodeID {
	p.skipSeparators()
	switch p.peek().Kind {
	case token.TokenLAttr:
		return p.parseAttributePrefixed()
	case token.TokenNamespace:
		return p.parseNamespace()
	case token.TokenModule:
		return p.parseModuleOrFunctor()
	case token.TokenOpen:
		return p.parseOpen()
	case token.TokenType:
		return p.parseTypeDecl(false)
	case token.TokenException:
		return p.parseExceptionDecl()
	case token.TokenLet, token.TokenUse:
		return p.parseLetOrUse()
	default:
		return p.parseExpr(0)
	}
}

func (p *Parser) parseBlockBody() ast.NodeID {
	if p.match(token.TokenIndent) {
		mark := len(p.scratch)
		p.skipSeparators()
		for !p.isEOF() && p.peek().Kind != token.TokenDedent {
			item := p.parseStatementOrExpr()
			if item != ast.NoNode {
				p.scratch = append(p.scratch, uint32(item))
			}
			p.skipSeparators()
		}
		p.match(token.TokenDedent)
		if len(p.scratch)-mark == 1 {
			res := ast.NodeID(p.scratch[mark])
			p.scratch = p.scratch[:mark]
			return res
		}
		start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindBlock,
			TokenIdx: ast.NoToken,
			Left:     start,
			Right:    count,
		})
	}
	return p.parseStatementOrExpr()
}

func (p *Parser) parseStatementOrExpr() ast.NodeID {
	p.skipSeparators()
	switch p.peek().Kind {
	case token.TokenLAttr:
		return p.parseAttributePrefixed()
	case token.TokenType:
		return p.parseTypeDecl(false)
	case token.TokenException:
		return p.parseExceptionDecl()
	case token.TokenModule:
		return p.parseModuleOrFunctor()
	case token.TokenOpen:
		return p.parseOpen()
	case token.TokenLet, token.TokenUse:
		return p.parseLetOrUse()
	case token.TokenLetBang, token.TokenDoBang, token.TokenUseBang:
		return p.parseBangBinding()
	case token.TokenReturn, token.TokenReturnBang, token.TokenYield, token.TokenYieldBang:
		return p.parseReturnOrYield()
	default:
		return p.parseExpr(0)
	}
}

// parseLetOrUse parses `let`, `let mutable`, `let rec`, `let use`, `use`, and
// Active Pattern definitions `let (|A|B|) x = ...`.
func (p *Parser) parseLetOrUse() ast.NodeID {
	tokIdx := p.curTokIdx()
	isUse := false
	if p.match(token.TokenUse) {
		isUse = true
	} else {
		p.expect(token.TokenLet)
		if p.match(token.TokenUse) {
			isUse = true
		}
	}

	isMutable := p.match(token.TokenMutable)
	isRec := p.match(token.TokenRec)

	// Check for Active Pattern: let (|Even|Odd|) x = ...
	if p.peek().Kind == token.TokenLActive {
		return p.parseActivePattern(tokIdx)
	}

	// Check for pattern destructuring: let (a, b) = ..., let { X = x } = ..., let h :: t = ..., let Some v = ...
	var patNode ast.NodeID
	var nameID token.StringID
	if p.looksLikeLetDestructuring() {
		patNode = p.parsePattern()
	} else {
		nameTok := p.expect(token.TokenIdent)
		nameID = p.internTok(nameTok)
	}

	// Collect optional curried parameters: let add x (y: int) = ...
	paramsMark := len(p.scratch)
	for !p.isEOF() && p.peek().Kind != token.TokenAssign && p.peek().Kind != token.TokenColon {
		param := p.parseParamPattern()
		if param == ast.NoNode {
			break
		}
		p.scratch = append(p.scratch, uint32(param))
	}
	paramsEnd := len(p.scratch)

	// Optional return type annotation: `: Type`
	var retType ast.NodeID
	if p.match(token.TokenColon) {
		retType = p.parseTypeExpr()
	}

	p.expect(token.TokenAssign)
	rhs := p.parseBlockBody()
	if retType != ast.NoNode {
		rhs = p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeAnnot,
			TokenIdx: tokIdx,
			Left:     uint32(rhs),
			Right:    uint32(retType),
		})
	}
	rhs = p.wrapLambdaParamsRaw(tokIdx, paramsMark, paramsEnd, rhs)
	p.scratch = p.scratch[:paramsMark]

	var inBody ast.NodeID
	if isRec && p.match(token.TokenAnd) {
		inBody = p.parseRecAndBinding()
	} else if p.match(token.TokenIn) {
		inBody = p.parseBlockBody()
	}

	kind := ast.KindLet
	var flags uint8
	if isUse {
		kind = ast.KindUse
		flags |= ast.FlagUse
	} else if isMutable {
		kind = ast.KindLetMutable
		flags |= ast.FlagMutable
	} else if isRec {
		kind = ast.KindLetRec
		flags |= ast.FlagRec
	}

	node := ast.Node{
		Kind:     kind,
		Flags:    flags,
		TokenIdx: tokIdx,
		Left:     uint32(rhs),
		Right:    uint32(inBody),
		Data:     uint64(nameID),
	}
	if patNode != ast.NoNode {
		node.Op = 1
		node.Left = p.Arena.AddExtra3(patNode, rhs, inBody)
	}
	return p.Arena.Add(node)
}

func (p *Parser) parseRecAndBinding() ast.NodeID {
	tokIdx := p.curTokIdx()
	nameTok := p.expect(token.TokenIdent)
	nameID := p.internTok(nameTok)

	paramsMark := len(p.scratch)
	for !p.isEOF() && p.peek().Kind != token.TokenAssign && p.peek().Kind != token.TokenColon {
		param := p.parseParamPattern()
		if param == ast.NoNode {
			break
		}
		p.scratch = append(p.scratch, uint32(param))
	}
	paramsEnd := len(p.scratch)
	var retType ast.NodeID
	if p.match(token.TokenColon) {
		retType = p.parseTypeExpr()
	}
	p.expect(token.TokenAssign)
	rhs := p.parseBlockBody()
	if retType != ast.NoNode {
		rhs = p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeAnnot,
			TokenIdx: tokIdx,
			Left:     uint32(rhs),
			Right:    uint32(retType),
		})
	}
	rhs = p.wrapLambdaParamsRaw(tokIdx, paramsMark, paramsEnd, rhs)
	p.scratch = p.scratch[:paramsMark]

	var inBody ast.NodeID
	if p.match(token.TokenAnd) {
		inBody = p.parseRecAndBinding()
	} else if p.match(token.TokenIn) {
		inBody = p.parseBlockBody()
	}
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindLetRec,
		Flags:    ast.FlagRec,
		TokenIdx: tokIdx,
		Left:     uint32(rhs),
		Right:    uint32(inBody),
		Data:     uint64(nameID),
	})
}

func (p *Parser) looksLikeLetDestructuring() bool {
	tk := p.peek()
	switch tk.Kind {
	case token.TokenLParen, token.TokenLBrace, token.TokenLBrack, token.TokenLArray,
		token.TokenMinus, token.TokenUnderscore,
		token.TokenSome, token.TokenNone, token.TokenOk, token.TokenError:
		return true
	case token.TokenIdent:
		next := p.peekAt(1).Kind
		if next == token.TokenCons || next == token.TokenAs || next == token.TokenAmp {
			return true
		}
		raw := tk.Slice(p.src)
		if len(raw) > 0 && raw[0] >= 'A' && raw[0] <= 'Z' {
			if next != token.TokenAssign && next != token.TokenColon {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func isDestructuredParamKind(k ast.NodeKind) bool {
	switch k {
	case ast.KindPatTuple, ast.KindPatRecord, ast.KindPatList, ast.KindPatCons, ast.KindPatDU,
		ast.KindPatAs, ast.KindPatAnd, ast.KindPatConst, ast.KindPatWildcard:
		return true
	default:
		return false
	}
}

func (p *Parser) wrapLambdaParamsRaw(tokIdx uint32, start, end int, body ast.NodeID) ast.NodeID {
	for i := end - 1; i >= start; i-- {
		paramNode := ast.NodeID(p.scratch[i])
		pn := *p.Arena.Get(paramNode)
		if isDestructuredParamKind(pn.Kind) {
			var buf [32]byte
			b := append(buf[:0], "__tup_arg_"...)
			b = strconv.AppendUint(b, uint64(tokIdx), 10)
			b = append(b, '_')
			b = strconv.AppendInt(b, int64(i-start), 10)
			synthSID := p.Arena.Strings.Intern(b)
			identNode := p.Arena.Add(ast.Node{
				Kind:     ast.KindIdent,
				TokenIdx: tokIdx,
				Data:     uint64(synthSID),
			})
			extraStart := p.Arena.AddExtra3(paramNode, identNode, body)
			body = p.Arena.Add(ast.Node{
				Kind:     ast.KindLet,
				Op:       1,
				TokenIdx: tokIdx,
				Left:     extraStart,
			})
			paramNode = identNode
			pn = *p.Arena.Get(paramNode)
		}
		body = p.Arena.Add(ast.Node{
			Kind:     ast.KindLambda,
			TokenIdx: tokIdx,
			Left:     uint32(paramNode),
			Right:    uint32(body),
			Data:     pn.Data,
		})
	}
	return body
}

func (p *Parser) parseParamPattern() ast.NodeID {
	tk := p.peek()
	switch tk.Kind {
	case token.TokenQMark:
		p.advance()
		idTok := p.expect(token.TokenIdent)
		sid := p.internTok(idTok)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			Op:       uint16(token.TokenQMark),
			TokenIdx: p.prevTokIdx(),
			Data:     uint64(sid),
		})
	case token.TokenIdent:
		p.advance()
		sid := p.internTok(tk)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: p.prevTokIdx(),
			Data:     uint64(sid),
		})
	case token.TokenUnderscore:
		p.advance()
		sid := p.getSidUnderscore()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: p.prevTokIdx(),
			Data:     uint64(sid),
		})
	case token.TokenUnit:
		p.advance()
		sid := p.getSidUnit()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindUnit,
			TokenIdx: p.prevTokIdx(),
			Data:     uint64(sid),
		})
	case token.TokenLBrace, token.TokenLBrack:
		return p.parseAtomicPattern()
	case token.TokenLParen:
		if p.peekAt(1).Kind == token.TokenRParen {
			tokIdx := p.curTokIdx()
			p.advance()
			p.advance()
			return p.Arena.Add(ast.Node{Kind: ast.KindUnit, TokenIdx: tokIdx})
		}
		if p.peekAt(1).Kind == token.TokenQMark && p.peekAt(2).Kind == token.TokenIdent {
			p.advance()
			p.advance()
			idTok := p.advance()
			idTokIdx := p.prevTokIdx()
			sid := p.internTok(idTok)
			identNode := p.Arena.Add(ast.Node{
				Kind:     ast.KindIdent,
				Op:       uint16(token.TokenQMark),
				TokenIdx: idTokIdx,
				Data:     uint64(sid),
			})
			if p.match(token.TokenColon) {
				tyNode := p.parseTypeExpr()
				p.expect(token.TokenRParen)
				return p.Arena.Add(ast.Node{
					Kind:     ast.KindTypeAnnot,
					Op:       uint16(token.TokenQMark),
					TokenIdx: idTokIdx,
					Left:     uint32(identNode),
					Right:    uint32(tyNode),
					Data:     uint64(sid),
				})
			}
			p.expect(token.TokenRParen)
			return identNode
		}
		if (p.peekAt(1).Kind == token.TokenIdent || p.peekAt(1).Kind == token.TokenUnderscore) &&
			(p.peekAt(2).Kind == token.TokenColon || p.peekAt(2).Kind == token.TokenRParen) {
			p.advance()
			idTok := p.advance()
			idTokIdx := p.prevTokIdx()
			var sid token.StringID
			if idTok.Kind == token.TokenUnderscore {
				sid = p.getSidUnderscore()
			} else {
				sid = p.internTok(idTok)
			}
			identNode := p.Arena.Add(ast.Node{
				Kind:     ast.KindIdent,
				TokenIdx: idTokIdx,
				Data:     uint64(sid),
			})
			if p.match(token.TokenColon) {
				tyNode := p.parseTypeExpr()
				p.expect(token.TokenRParen)
				return p.Arena.Add(ast.Node{
					Kind:     ast.KindTypeAnnot,
					TokenIdx: idTokIdx,
					Left:     uint32(identNode),
					Right:    uint32(tyNode),
					Data:     uint64(sid),
				})
			}
			p.expect(token.TokenRParen)
			return identNode
		}
		return p.parseAtomicPattern()
	default:
		return ast.NoNode
	}
}

// Helper methods for token navigation and interning.

func (p *Parser) peek() token.Token {
	if p.pos >= len(p.tokens) {
		return token.Token{Kind: token.TokenEOF}
	}
	return p.tokens[p.pos]
}

func (p *Parser) peekAt(offset int) token.Token {
	idx := p.pos + offset
	if idx < 0 || idx >= len(p.tokens) {
		return token.Token{Kind: token.TokenEOF}
	}
	return p.tokens[idx]
}

func (p *Parser) advance() token.Token {
	tok := p.peek()
	if p.pos < len(p.tokens) {
		p.pos++
	}
	return tok
}

func (p *Parser) isEOF() bool {
	return p.peek().Kind == token.TokenEOF
}

func (p *Parser) match(kind token.TokenKind) bool {
	if p.peek().Kind == kind {
		p.advance()
		return true
	}
	return false
}

func (p *Parser) expect(kind token.TokenKind) token.Token {
	tok := p.peek()
	if tok.Kind == kind {
		p.advance()
		return tok
	}
	p.errorf(tok, "expected token %s, got %s (%q)", kind, tok.Kind, tok.Slice(p.src))
	p.advance()
	return tok
}

func (p *Parser) skipSeparators() {
	for {
		k := p.peek().Kind
		if k == token.TokenSemi || k == token.TokenSemicolon {
			p.advance()
			continue
		}
		break
	}
}

func (p *Parser) internTok(tok token.Token) token.StringID {
	return p.Arena.Strings.Intern(tok.Slice(p.src))
}

func (p *Parser) getSidArg0() token.StringID {
	if p.sidArg0 == token.NoString {
		p.sidArg0 = p.Arena.Strings.InternString("__arg0")
	}
	return p.sidArg0
}

func (p *Parser) getPlaceholderArgSid(idx int) token.StringID {
	if idx == 0 {
		return p.getSidArg0()
	}
	var buf [24]byte
	b := append(buf[:0], "__arg"...)
	b = strconv.AppendInt(b, int64(idx), 10)
	return p.Arena.Strings.Intern(b)
}

func (p *Parser) hasPlaceholders() bool {
	return len(p.placeholderParams) > p.placeholderBase
}

func (p *Parser) getSidUnderscore() token.StringID {
	if p.sidUnderscore == token.NoString {
		p.sidUnderscore = p.Arena.Strings.InternString("_")
	}
	return p.sidUnderscore
}

func (p *Parser) getSidUnit() token.StringID {
	if p.sidUnit == token.NoString {
		p.sidUnit = p.Arena.Strings.InternString("()")
	}
	return p.sidUnit
}

func (p *Parser) getSidMatchArg() token.StringID {
	if p.sidMatchArg == token.NoString {
		p.sidMatchArg = p.Arena.Strings.InternString("__match_arg")
	}
	return p.sidMatchArg
}

func (p *Parser) internQualifiedFrom(first token.Token) token.StringID {
	if p.peek().Kind != token.TokenDot {
		return p.internTok(first)
	}
	p.byteBuf = append(p.byteBuf[:0], first.Slice(p.src)...)
	for p.match(token.TokenDot) {
		part := p.expect(token.TokenIdent)
		p.byteBuf = append(p.byteBuf, '.')
		p.byteBuf = append(p.byteBuf, part.Slice(p.src)...)
	}
	return p.Arena.Strings.Intern(p.byteBuf)
}

func (p *Parser) internTypeVar(tvTok token.Token) token.StringID {
	p.byteBuf = append(p.byteBuf[:0], '\'')
	p.byteBuf = append(p.byteBuf, tvTok.Slice(p.src)...)
	return p.Arena.Strings.Intern(p.byteBuf)
}

func (p *Parser) parseIntTok(tok token.Token) int64 {
	b := tok.Slice(p.src)
	if len(b) > 0 {
		// Fast zero-alloc decimal path (no base prefix or underscore separator)
		const cutoff = 922337203685477580 // math.MaxInt64 / 10
		var n int64
		ok := true
		for i := 0; i < len(b); i++ {
			d := b[i] - '0'
			if d > 9 || n > cutoff || (n == cutoff && d > 7) {
				ok = false
				break
			}
			n = n*10 + int64(d)
		}
		if ok {
			return n
		}
	}
	// Go's strconv.ParseInt(..., 0, 64) natively supports 0x, 0b, 0o, and '_' separators!
	s := unsafe.String(unsafe.SliceData(b), len(b))
	v, err := strconv.ParseInt(s, 0, 64)
	if err != nil {
		p.errorf(tok, "invalid integer literal: %v", err)
		return 0
	}
	return v
}

func (p *Parser) parseFloatTok(tok token.Token) float64 {
	b := tok.Slice(p.src)
	s := unsafe.String(unsafe.SliceData(b), len(b))
	v, err := strconv.ParseFloat(s, 64)
	if err != nil {
		p.errorf(tok, "invalid float literal: %v", err)
		return 0
	}
	return v
}

func (p *Parser) decodeStringTok(tok token.Token) token.StringID {
	raw := tok.Slice(p.src)
	// Triple-quoted raw string: """..."""
	if len(raw) >= 6 && raw[0] == '"' && raw[1] == '"' && raw[2] == '"' &&
		raw[len(raw)-1] == '"' && raw[len(raw)-2] == '"' && raw[len(raw)-3] == '"' {
		return p.Arena.Strings.Intern(raw[3 : len(raw)-3])
	}
	// Verbatim string: @"..." (doubled "" -> ")
	if len(raw) >= 3 && raw[0] == '@' && raw[1] == '"' && raw[len(raw)-1] == '"' {
		inner := raw[2 : len(raw)-1]
		out := p.byteBuf[:0]
		for i := 0; i < len(inner); i++ {
			if inner[i] == '"' && i+1 < len(inner) && inner[i+1] == '"' {
				out = append(out, '"')
				i++
			} else {
				out = append(out, inner[i])
			}
		}
		p.byteBuf = out
		return p.Arena.Strings.Intern(out)
	}
	// Char literal: 'a' or '\n'
	if len(raw) >= 3 && raw[0] == '\'' && raw[len(raw)-1] == '\'' {
		inner := p.unescapeStringBytes(raw[1 : len(raw)-1])
		return p.Arena.Strings.Intern(inner)
	}
	// Standard string: "..."
	if len(raw) >= 2 && raw[0] == '"' && raw[len(raw)-1] == '"' {
		raw = raw[1 : len(raw)-1]
	}
	raw = p.unescapeStringBytes(raw)
	return p.Arena.Strings.Intern(raw)
}

func (p *Parser) errorf(tok token.Token, format string, args ...any) {
	msg := fmt.Sprintf("line %d:%d: %s", tok.Line, tok.Col, fmt.Sprintf(format, args...))
	p.Errors = append(p.Errors, msg)
}
