package parser

import (
	"os"
	"path/filepath"

	"fml/internal/ast"
	"fml/internal/lexer"
	"fml/internal/project"
	"fml/internal/token"
)

// parseIf parses `if cond then t [elif c2 then t2] [else f]`.
func (p *Parser) parseIf() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenIf)
	cond := p.parseExpr(0)
	p.expect(token.TokenThen)
	thenBranch := p.parseBlockBody()

	var elseBranch ast.NodeID
	if p.match(token.TokenElif) {
		elseBranch = p.parseElifChain()
	} else if p.match(token.TokenElse) {
		elseBranch = p.parseBlockBody()
	}

	return p.Arena.Add(ast.Node{
		Kind:     ast.KindIf,
		TokenIdx: tokIdx,
		Left:     uint32(cond),
		Right:    uint32(thenBranch),
		Data:     uint64(elseBranch),
	})
}

func (p *Parser) parseElifChain() ast.NodeID {
	tokIdx := p.prevTokIdx()
	cond := p.parseExpr(0)
	p.expect(token.TokenThen)
	thenBranch := p.parseBlockBody()
	var elseBranch ast.NodeID
	if p.match(token.TokenElif) {
		elseBranch = p.parseElifChain()
	} else if p.match(token.TokenElse) {
		elseBranch = p.parseBlockBody()
	}
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindIf,
		TokenIdx: tokIdx,
		Left:     uint32(cond),
		Right:    uint32(thenBranch),
		Data:     uint64(elseBranch),
	})
}

// parseFor parses both `for x in xs do body` and `for i = start to|downto end do body`.
func (p *Parser) parseFor() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenFor)
	varTok := p.expect(token.TokenIdent)
	varID := p.internTok(varTok)

	if p.match(token.TokenIn) {
		coll := p.parseExpr(0)
		p.expect(token.TokenDo)
		body := p.parseBlockBody()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindForIn,
			TokenIdx: tokIdx,
			Left:     uint32(coll),
			Right:    uint32(body),
			Data:     uint64(varID),
		})
	}

	p.expect(token.TokenAssign)
	startExpr := p.parseExpr(0)
	var flags uint8
	if p.match(token.TokenDownto) {
		flags |= ast.FlagBackward
	} else {
		p.expect(token.TokenTo)
	}
	endExpr := p.parseExpr(0)
	p.expect(token.TokenDo)
	body := p.parseBlockBody()

	rangeNode := p.Arena.Add(ast.Node{
		Kind:     ast.KindRange,
		Flags:    flags,
		TokenIdx: tokIdx,
		Left:     uint32(startExpr),
		Right:    uint32(endExpr),
	})
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindForTo,
		Flags:    flags,
		TokenIdx: tokIdx,
		Left:     uint32(rangeNode),
		Right:    uint32(body),
		Data:     uint64(varID),
	})
}

// parseWhile parses `while cond do body`.
func (p *Parser) parseWhile() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenWhile)
	cond := p.parseExpr(0)
	p.expect(token.TokenDo)
	body := p.parseBlockBody()
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindWhile,
		TokenIdx: tokIdx,
		Left:     uint32(cond),
		Right:    uint32(body),
	})
}

// parseTry parses `try body with arms` or `try body finally cleanup`.
func (p *Parser) parseTry() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenTry)
	body := p.parseBlockBody()
	p.skipSeparators()

	if p.match(token.TokenFinally) {
		cleanup := p.parseBlockBody()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindTryFinally,
			TokenIdx: tokIdx,
			Left:     uint32(body),
			Right:    uint32(cleanup),
		})
	}

	p.expect(token.TokenWith)
	arms := p.parseMatchArms()
	tryWith := p.Arena.Add(ast.Node{
		Kind:     ast.KindTryWith,
		TokenIdx: tokIdx,
		Left:     uint32(body),
		Right:    uint32(arms),
	})
	if p.peekAfterSeparators().Kind == token.TokenFinally {
		p.skipSeparators()
		p.advance()
		cleanup := p.parseBlockBody()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindTryFinally,
			TokenIdx: tokIdx,
			Left:     uint32(tryWith),
			Right:    uint32(cleanup),
		})
	}
	return tryWith
}

// parseComputationExpr parses `seq { ... }`, `async { ... }`, `task { ... }`, or `builder { ... }`.
func (p *Parser) parseComputationExpr() ast.NodeID {
	tokIdx := p.curTokIdx()
	builderTok := p.advance()
	builderID := p.internTok(builderTok)
	p.expect(token.TokenLBrace)

	indented := p.match(token.TokenIndent)
	mark := len(p.scratch)
	p.skipSeparators()
	for !p.isEOF() && p.peek().Kind != token.TokenRBrace {
		if indented && p.peek().Kind == token.TokenDedent {
			p.advance()
			indented = false
			if p.peek().Kind == token.TokenRBrace {
				break
			}
		}
		stmt := p.parseStatementOrExpr()
		if stmt != ast.NoNode {
			p.scratch = append(p.scratch, uint32(stmt))
		}
		p.skipSeparators()
	}
	if indented {
		p.match(token.TokenDedent)
	}
	p.expect(token.TokenRBrace)

	start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
	p.scratch = p.scratch[:mark]
	block := p.Arena.Add(ast.Node{
		Kind:     ast.KindBlock,
		TokenIdx: ast.NoToken,
		Left:     start,
		Right:    count,
	})
	nodeKind := ast.KindCompExpr
	if builderTok.Kind == token.TokenSeq {
		nodeKind = ast.KindSeq
	}
	return p.Arena.Add(ast.Node{
		Kind:     nodeKind,
		TokenIdx: tokIdx,
		Left:     uint32(block),
		Data:     uint64(builderID),
	})
}

func (p *Parser) looksLikeCompExprBrace() bool {
	// Distinguish `builder { let! ... }` or `seq { 1 .. 10 }` from `f { Field = 1 }`
	// Record literals have `{ Ident = ... }` or `{ new ... }`.
	if p.peekAt(1).Kind != token.TokenLBrace {
		return false
	}
	idx := 2
	if p.peekAt(idx).Kind == token.TokenIndent {
		idx++
	}
	t1 := p.peekAt(idx)
	t2 := p.peekAt(idx + 1)
	if t1.Kind == token.TokenNew {
		return false
	}
	if t1.Kind == token.TokenIdent && (t2.Kind == token.TokenAssign || t2.Kind == token.TokenWith) {
		return false
	}
	return true
}

// parseBangBinding parses `let! x = expr`, `do! expr`, and `use! x = expr`.
func (p *Parser) parseBangBinding() ast.NodeID {
	tokIdx := p.curTokIdx()
	bangTok := p.advance()
	flags := ast.FlagBang
	if bangTok.Kind == token.TokenUseBang {
		flags |= ast.FlagUse
	}

	var nameID token.StringID
	var rhs ast.NodeID
	if bangTok.Kind == token.TokenDoBang {
		rhs = p.parseBlockBody()
	} else {
		nameTok := p.expect(token.TokenIdent)
		nameID = p.internTok(nameTok)
		p.expect(token.TokenAssign)
		rhs = p.parseBlockBody()
	}

	var inBody ast.NodeID
	if p.match(token.TokenIn) {
		inBody = p.parseBlockBody()
	}

	return p.Arena.Add(ast.Node{
		Kind:     ast.KindBindBang,
		Flags:    flags,
		Op:       uint16(bangTok.Kind),
		TokenIdx: tokIdx,
		Left:     uint32(rhs),
		Right:    uint32(inBody),
		Data:     uint64(nameID),
	})
}

func (p *Parser) parseReturnOrYield() ast.NodeID {
	tokIdx := p.curTokIdx()
	tk := p.advance()
	var flags uint8
	if tk.Kind == token.TokenReturnBang || tk.Kind == token.TokenYieldBang {
		flags |= ast.FlagBang
	}
	expr := p.parseExpr(0)
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindReturn,
		Flags:    flags,
		Op:       uint16(tk.Kind),
		TokenIdx: tokIdx,
		Left:     uint32(expr),
	})
}

// parseNamespace parses `namespace MyCompany.Project`.
func (p *Parser) parseNamespace() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenNamespace)
	nsID := p.parseQualifiedIdent()
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindNamespace,
		TokenIdx: tokIdx,
		Data:     uint64(nsID),
	})
}

// parseOpen parses `open ModuleName` and automatically loads external `<ModuleName>.fml`
// files from p.BaseDir, project source roots, and fml.toml dependencies if present.
func (p *Parser) parseOpen() ast.NodeID {
	localTokIdx := p.pos
	tokIdx := p.curTokIdx()
	p.expect(token.TokenOpen)
	modID := p.parseQualifiedIdent()

	var loadedModNode ast.NodeID
	if p.BaseDir != "" || len(p.SearchDirs) > 0 || len(p.DepDirs) > 0 {
		modName := p.Arena.Strings.String(modID)
		if p.LoadedModules == nil {
			p.LoadedModules = make(map[string]bool, 8)
		}
		if p.visitingFiles == nil {
			p.visitingFiles = make(map[string]bool, 8)
		}
		if p.loadedFiles == nil {
			p.loadedFiles = make(map[string]bool, 8)
		}
		state := p.ensureOpenState()
		rKey := openResolveKey{baseDir: p.BaseDir, modName: modName}
		var cand, canon string
		var ok, hit bool
		for _, ent := range state.resolved[rKey] {
			if searchDirsEqual(ent.searchDirs, p.SearchDirs) && depDirsEqual(ent.depDirs, p.DepDirs) {
				cand = ent.cand
				canon = ent.canon
				ok = ent.found
				hit = true
				break
			}
		}
		if !hit {
			cand, ok = project.ResolveModuleFile(modName, p.BaseDir, p.SearchDirs, p.DepDirs)
			if ok {
				canon = canonicalPath(cand)
			}
			state.resolved[rKey] = append(state.resolved[rKey], openResolveEntry{
				searchDirs: p.SearchDirs,
				depDirs:    p.DepDirs,
				cand:       cand,
				canon:      canon,
				found:      ok,
			})
		}

		if ok {
			if p.visitingFiles[canon] {
				if localTokIdx < len(p.tokens) {
					p.errorf(p.tokens[localTokIdx], "circular module import: %q", modName)
				} else {
					p.errorf(p.peek(), "circular module import: %q", modName)
				}
			} else if p.loadedFiles[canon] && p.LoadedModules[modName] {
				// Already loaded under this module name; avoid re-parsing.
			} else if bodyBlock, parsed := state.parsedFiles[canon]; p.loadedFiles[canon] && parsed && bodyBlock != ast.NoNode {
				// Canonical file already parsed under another module alias; reuse its AST block.
				p.LoadedModules[modName] = true
				loadedModNode = p.Arena.Add(ast.Node{
					Kind:     ast.KindModule,
					TokenIdx: tokIdx,
					Left:     uint32(bodyBlock),
					Data:     uint64(modID),
				})
			} else {
				raw, err := os.ReadFile(cand)
				if err == nil {
					p.visitingFiles[canon] = true
					subLex := lexer.New(raw, state.subTokBuf)
					subToks := subLex.ScanAll()
					tokOffset := p.Arena.AddSource(cand, raw, subToks)
					subSlice := p.Arena.Tokens[tokOffset : tokOffset+uint32(len(subToks))]
					state.subTokBuf = subToks[:0]

					scratchMark := len(p.scratch)
					subP := &Parser{
						src:           raw,
						tokens:        subSlice,
						pos:           0,
						tokOffset:     tokOffset,
						Arena:         p.Arena,
						BaseDir:       filepath.Dir(cand),
						SearchDirs:    appendSearchDir(p.SearchDirs, p.BaseDir),
						DepDirs:       p.DepDirs,
						LoadedModules: p.LoadedModules,
						visitingFiles: p.visitingFiles,
						loadedFiles:   p.loadedFiles,
						openState:     state,
						scratch:       p.scratch,
					}
					subRoot := subP.ParseProgram()
					p.scratch = subP.scratch[:scratchMark]
					delete(p.visitingFiles, canon)
					p.loadedFiles[canon] = true
					p.LoadedModules[modName] = true
					p.Errors = append(p.Errors, subP.Errors...)

					progNode := *p.Arena.Get(subRoot)
					bodyBlock := p.Arena.Add(ast.Node{
						Kind:     ast.KindBlock,
						TokenIdx: ast.NoToken,
						Left:     progNode.Left,
						Right:    progNode.Right,
					})
					state.parsedFiles[canon] = bodyBlock
					loadedModNode = p.Arena.Add(ast.Node{
						Kind:     ast.KindModule,
						TokenIdx: tokIdx,
						Left:     uint32(bodyBlock),
						Data:     uint64(modID),
					})
				} else {
					p.LoadedModules[modName] = false
				}
			}
		} else {
			p.LoadedModules[modName] = false
		}
	}

	return p.Arena.Add(ast.Node{
		Kind:     ast.KindOpen,
		TokenIdx: tokIdx,
		Left:     uint32(loadedModNode),
		Data:     uint64(modID),
	})
}

// parseModuleOrFunctor parses `module type S = sig ... end`, `module M [: S] [= ...]`,
// or SML-style parametric functor `module MakeMap (Ord: COMPARABLE) [: OUT] = ...`.
func (p *Parser) parseModuleOrFunctor() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenModule)

	// Module signature declaration: `module type S = sig ... end`
	if p.match(token.TokenType) {
		return p.parseModuleTypeSig(tokIdx)
	}

	nameID := p.parseQualifiedIdent()

	// Check for Parametric Module Functor parameter `(ArgMod: Sig)`
	if p.peek().Kind == token.TokenLParen {
		p.advance()
		argTok := p.expect(token.TokenIdent)
		argID := p.internTok(argTok)
		var sigID token.StringID
		if p.match(token.TokenColon) {
			sigID = p.parseQualifiedIdent()
		}
		p.expect(token.TokenRParen)
		var outSigNode ast.NodeID
		if p.match(token.TokenColon) {
			outSigNode = p.parseSigConstraint()
		}
		paramNode := p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: tokIdx,
			Left:     uint32(sigID),
			Right:    uint32(outSigNode),
			Data:     uint64(argID),
		})
		p.expect(token.TokenAssign)
		body := p.parseModuleBody()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindFunctor,
			TokenIdx: tokIdx,
			Left:     uint32(paramNode),
			Right:    uint32(body),
			Data:     uint64(nameID),
		})
	}

	var sigNode ast.NodeID
	if p.match(token.TokenColon) {
		sigNode = p.parseSigConstraint()
	}

	if p.match(token.TokenAssign) {
		// Support OCaml/SML functor expression: `module F = functor (X: Sig) [: OutSig] -> body`
		indentedFunctor := false
		if p.peek().Kind == token.TokenIndent && p.peekAt(1).Kind == token.TokenFunctor {
			p.advance()
			indentedFunctor = true
		}
		if p.match(token.TokenFunctor) {
			p.expect(token.TokenLParen)
			argTok := p.expect(token.TokenIdent)
			argID := p.internTok(argTok)
			var sigID token.StringID
			if p.match(token.TokenColon) {
				sigID = p.parseQualifiedIdent()
			}
			p.expect(token.TokenRParen)
			outSigNode := sigNode
			if p.match(token.TokenColon) {
				outSigNode = p.parseSigConstraint()
			}
			p.expect(token.TokenArrow)
			body := p.parseModuleBody()
			if indentedFunctor {
				p.skipSeparators()
				p.match(token.TokenDedent)
			}
			paramNode := p.Arena.Add(ast.Node{
				Kind:  ast.KindIdent,
				Left:  uint32(sigID),
				Right: uint32(outSigNode),
				Data:  uint64(argID),
			})
			return p.Arena.Add(ast.Node{
				Kind:     ast.KindFunctor,
				TokenIdx: tokIdx,
				Left:     uint32(paramNode),
				Right:    uint32(body),
				Data:     uint64(nameID),
			})
		}
		body := p.parseModuleBody()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindModule,
			TokenIdx: tokIdx,
			Left:     uint32(body),
			Right:    uint32(sigNode),
			Data:     uint64(nameID),
		})
	}

	return p.Arena.Add(ast.Node{
		Kind:     ast.KindModule,
		TokenIdx: tokIdx,
		Right:    uint32(sigNode),
		Data:     uint64(nameID),
	})
}

func (p *Parser) parseModuleTypeSig(tokIdx uint32) ast.NodeID {
	nameID := p.parseQualifiedIdent()
	p.expect(token.TokenAssign)
	outerIndent := p.match(token.TokenIndent)
	sigNode := p.parseSigBlock(tokIdx, nameID)
	if outerIndent {
		p.skipSeparators()
		p.match(token.TokenDedent)
	}
	return sigNode
}

func (p *Parser) parseSigConstraint() ast.NodeID {
	if p.peek().Kind == token.TokenSig {
		return p.parseSigBlock(p.curTokIdx(), token.NoString)
	}
	sigTokIdx := p.curTokIdx()
	sigName := p.parseQualifiedIdent()
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindIdent,
		TokenIdx: sigTokIdx,
		Data:     uint64(sigName),
	})
}

func (p *Parser) parseSigBlock(tokIdx uint32, nameID token.StringID) ast.NodeID {
	p.expect(token.TokenSig)
	indented := p.match(token.TokenIndent)
	mark := len(p.scratch)
	for !p.isEOF() && p.peek().Kind != token.TokenEnd {
		p.skipSeparators()
		if p.peek().Kind == token.TokenEnd {
			break
		}
		if indented && p.peek().Kind == token.TokenDedent {
			p.advance()
			indented = false
			continue
		}
		switch p.peek().Kind {
		case token.TokenVal:
			p.scratch = append(p.scratch, uint32(p.parseSigValDecl()))
		case token.TokenType:
			p.scratch = append(p.scratch, uint32(p.parseSigTypeSpec()))
		case token.TokenException:
			p.scratch = append(p.scratch, uint32(p.parseExceptionDecl()))
		default:
			p.errorf(p.peek(), "unexpected token %s in module signature", p.peek().Kind)
			p.advance()
		}
		p.skipSeparators()
	}
	if indented {
		p.match(token.TokenDedent)
	}
	p.expect(token.TokenEnd)
	start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
	p.scratch = p.scratch[:mark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindSig,
		TokenIdx: tokIdx,
		Left:     start,
		Right:    count,
		Data:     uint64(nameID),
	})
}

func (p *Parser) parseSigValDecl() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenVal)
	var flags uint8
	if p.match(token.TokenMutable) {
		flags |= ast.FlagMutable
	}
	nameTok := p.expect(token.TokenIdent)
	nameID := p.internTok(nameTok)
	p.expect(token.TokenColon)
	valType := p.parseTypeExpr()
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindValDecl,
		Flags:    flags,
		TokenIdx: tokIdx,
		Left:     uint32(valType),
		Data:     uint64(nameID),
	})
}

func (p *Parser) parseSigTypeSpec() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenType)
	nameID := p.parseQualifiedIdent()
	tpMark, tpEnd := p.parseTypeParams()
	if p.match(token.TokenAssign) {
		res := p.parseTypeDeclRHS(tokIdx, nameID, tpMark, tpEnd)
		p.scratch = p.scratch[:tpMark]
		return res
	}
	var paramBlock ast.NodeID
	if tpEnd > tpMark {
		start, count := p.Arena.AddExtraRaw(p.scratch[tpMark:tpEnd])
		paramBlock = p.Arena.Add(ast.Node{
			Kind:     ast.KindBlock,
			TokenIdx: ast.NoToken,
			Left:     start,
			Right:    count,
		})
	}
	p.scratch = p.scratch[:tpMark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindTypeAlias,
		Flags:    ast.FlagAbstract,
		TokenIdx: tokIdx,
		Left:     0,
		Right:    uint32(paramBlock),
		Data:     uint64(nameID),
	})
}

func (p *Parser) parseModuleBody() ast.NodeID {
	// Support SML/OCaml `struct ... end` module blocks
	if p.peek().Kind == token.TokenStruct {
		structTokIdx := p.curTokIdx()
		p.advance()
		indented := p.match(token.TokenIndent)
		mark := len(p.scratch)
		for !p.isEOF() && p.peek().Kind != token.TokenEnd {
			p.skipSeparators()
			if p.peek().Kind == token.TokenEnd {
				break
			}
			if indented && p.peek().Kind == token.TokenDedent {
				p.advance()
				indented = false
				continue
			}
			stmt := p.parseTopLevelItem()
			if stmt != ast.NoNode {
				p.scratch = append(p.scratch, uint32(stmt))
			}
			p.skipSeparators()
		}
		if indented {
			p.match(token.TokenDedent)
		}
		endTokIdx := p.curTokIdx()
		p.expect(token.TokenEnd)
		start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindBlock,
			Op:       uint16(token.TokenStruct),
			TokenIdx: structTokIdx,
			Left:     start,
			Right:    count,
			Data:     uint64(endTokIdx),
		})
	}
	// Support functor application `module M = MakeMap(IntOrd)`
	if p.peek().Kind == token.TokenIdent && p.peekAt(1).Kind == token.TokenLParen {
		fnTokIdx := p.curTokIdx()
		fnTok := p.advance()
		fnID := p.internTok(fnTok)
		p.expect(token.TokenLParen)
		argTokIdx := p.curTokIdx()
		argTok := p.expect(token.TokenIdent)
		argID := p.internTok(argTok)
		p.expect(token.TokenRParen)
		fnNode := p.Arena.Add(ast.Node{Kind: ast.KindIdent, TokenIdx: fnTokIdx, Data: uint64(fnID)})
		argNode := p.Arena.Add(ast.Node{Kind: ast.KindIdent, TokenIdx: argTokIdx, Data: uint64(argID)})
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindApply,
			TokenIdx: fnTokIdx,
			Left:     uint32(fnNode),
			Right:    uint32(argNode),
		})
	}
	return p.parseBlockBody()
}

func (p *Parser) parseQualifiedIdent() token.StringID {
	first := p.expect(token.TokenIdent)
	return p.internQualifiedFrom(first)
}

func (p *Parser) parseMemberList() ast.NodeID {
	indented := p.match(token.TokenIndent)
	mark := len(p.scratch)
	for !p.isEOF() {
		p.skipSeparators()
		if indented && p.peek().Kind == token.TokenDedent {
			break
		}
		if p.peek().Kind != token.TokenMember && p.peek().Kind != token.TokenAbstract &&
			p.peek().Kind != token.TokenStatic && p.peek().Kind != token.TokenInherit &&
			p.peek().Kind != token.TokenVal {
			break
		}
		p.scratch = append(p.scratch, uint32(p.parseSingleMember()))
		p.skipSeparators()
	}
	if indented {
		p.match(token.TokenDedent)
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

func (p *Parser) parseMemberListUntilBrace() ast.NodeID {
	p.skipSeparators()
	indentDepth := 0
	for p.match(token.TokenIndent) {
		indentDepth++
	}
	mark := len(p.scratch)
	for !p.isEOF() && p.peek().Kind != token.TokenRBrace {
		p.skipSeparators()
		if p.match(token.TokenIndent) {
			indentDepth++
			continue
		}
		if indentDepth > 0 && p.peek().Kind == token.TokenDedent {
			p.advance()
			indentDepth--
			continue
		}
		if p.peek().Kind == token.TokenRBrace {
			break
		}
		if p.peek().Kind == token.TokenMember || p.peek().Kind == token.TokenAbstract || p.peek().Kind == token.TokenStatic {
			p.scratch = append(p.scratch, uint32(p.parseSingleMember()))
		} else {
			break
		}
		p.skipSeparators()
	}
	for indentDepth > 0 && p.match(token.TokenDedent) {
		indentDepth--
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

func (p *Parser) parseSingleMember() ast.NodeID {
	tokIdx := p.curTokIdx()
	if p.match(token.TokenInherit) {
		baseExpr := p.parseExpr(0)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindMember,
			Flags:    ast.FlagAbstract,
			Op:       uint16(token.TokenInherit),
			TokenIdx: tokIdx,
			Left:     uint32(baseExpr),
		})
	}
	if p.match(token.TokenVal) {
		var flags uint8 = ast.FlagAbstract
		if p.match(token.TokenMutable) {
			flags |= ast.FlagMutable
		}
		nameTok := p.expect(token.TokenIdent)
		nameID := p.internTok(nameTok)
		p.expect(token.TokenColon)
		sig := p.parseTypeExpr()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindMember,
			Flags:    flags,
			Op:       uint16(token.TokenVal),
			TokenIdx: tokIdx,
			Left:     uint32(sig),
			Data:     uint64(nameID),
		})
	}
	var flags uint8
	if p.match(token.TokenStatic) {
		flags |= ast.FlagStatic
	}
	if p.match(token.TokenAbstract) {
		flags |= ast.FlagAbstract
		p.match(token.TokenMember)
		nameTok := p.expect(token.TokenIdent)
		nameID := p.internTok(nameTok)
		p.expect(token.TokenColon)
		sig := p.parseTypeExpr()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindMember,
			Flags:    flags,
			TokenIdx: tokIdx,
			Left:     uint32(sig),
			Data:     uint64(nameID),
		})
	}

	p.expect(token.TokenMember)
	// Parse `static member Name ...` (no self) or `this.Prop` / `_.Method()`
	var selfID token.StringID
	var memID token.StringID
	if (flags&ast.FlagStatic) != 0 && p.peek().Kind == token.TokenIdent && p.peekAt(1).Kind != token.TokenDot {
		memTok := p.advance()
		memID = p.internTok(memTok)
	} else {
		if p.peek().Kind == token.TokenUnderscore {
			p.advance()
		} else {
			selfTok := p.expect(token.TokenIdent)
			selfID = p.internTok(selfTok)
		}
		p.expect(token.TokenDot)
		memTok := p.expect(token.TokenIdent)
		memID = p.internTok(memTok)
	}

	// Optional parameters before `:` or `=`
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
	body := p.parseBlockBody()
	if retType != ast.NoNode {
		body = p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeAnnot,
			TokenIdx: tokIdx,
			Left:     uint32(body),
			Right:    uint32(retType),
		})
	}
	body = p.wrapLambdaParamsRaw(tokIdx, paramsMark, paramsEnd, body)
	p.scratch = p.scratch[:paramsMark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindMember,
		Flags:    flags,
		TokenIdx: tokIdx,
		Left:     uint32(body),
		Right:    uint32(selfID),
		Data:     uint64(memID),
	})
}

// parseAttributePrefixed parses `[<Measure>]` or `[<CLIMutable>]` followed by a declaration.
func (p *Parser) parseAttributePrefixed() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenLAttr)
	var attrID token.StringID
	isMeasure := false
	if p.peek().Kind == token.TokenMeasure {
		mTok := p.advance()
		isMeasure = true
		attrID = p.internTok(mTok)
	} else {
		attrTok := p.expect(token.TokenIdent)
		attrID = p.internTok(attrTok)
	}
	p.expect(token.TokenRAttr)
	p.skipSeparators()

	if isMeasure && p.peek().Kind == token.TokenType {
		return p.parseTypeDecl(true)
	}

	var target ast.NodeID
	if !p.isEOF() && p.peek().Kind != token.TokenDedent {
		if p.peek().Kind == token.TokenType {
			target = p.parseTypeDecl(false)
		} else if p.peek().Kind == token.TokenLet {
			target = p.parseLetOrUse()
		}
	}
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindAttr,
		TokenIdx: tokIdx,
		Left:     uint32(target),
		Data:     uint64(attrID),
	})
}

// parseQuotation parses `<@ expr @>`.
func (p *Parser) parseQuotation() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenLQuote)
	inner := p.parseExpr(0)
	p.expect(token.TokenRQuote)
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindQuote,
		TokenIdx: tokIdx,
		Left:     uint32(inner),
	})
}
