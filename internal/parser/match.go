package parser

import (
	"math"

	"fml/internal/ast"
	"fml/internal/token"
)

// parseMatch parses `match expr with | pat [when guard] -> body`.
func (p *Parser) parseMatch() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenMatch)
	scrutinee := p.parseExpr(0)
	p.expect(token.TokenWith)
	armsBlock := p.parseMatchArms()
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindMatch,
		TokenIdx: tokIdx,
		Left:     uint32(scrutinee),
		Right:    uint32(armsBlock),
	})
}

// parseFunctionMatchLambda parses `function | pat -> body` as a lambda over a match.
func (p *Parser) parseFunctionMatchLambda() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenFunction)
	argID := p.getSidMatchArg()
	paramNode := p.Arena.Add(ast.Node{
		Kind:     ast.KindIdent,
		TokenIdx: tokIdx,
		Data:     uint64(argID),
	})
	scrutinee := p.Arena.Add(ast.Node{
		Kind:     ast.KindIdent,
		TokenIdx: tokIdx,
		Data:     uint64(argID),
	})
	armsBlock := p.parseMatchArms()
	matchNode := p.Arena.Add(ast.Node{
		Kind:     ast.KindMatch,
		TokenIdx: tokIdx,
		Left:     uint32(scrutinee),
		Right:    uint32(armsBlock),
	})
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindLambda,
		TokenIdx: tokIdx,
		Left:     uint32(paramNode),
		Right:    uint32(matchNode),
		Data:     uint64(argID),
	})
}

func (p *Parser) peekAfterSeparators() token.Token {
	i := p.pos
	for i < len(p.tokens) && (p.tokens[i].Kind == token.TokenSemi || p.tokens[i].Kind == token.TokenSemicolon) {
		i++
	}
	if i >= len(p.tokens) {
		return token.Token{Kind: token.TokenEOF}
	}
	return p.tokens[i]
}

func (p *Parser) parseMatchArms() ast.NodeID {
	indented := p.match(token.TokenIndent)
	armsMark := len(p.scratch)

	for !p.isEOF() {
		if len(p.scratch) == armsMark {
			p.skipSeparators()
			if p.isEOF() || (indented && p.peek().Kind == token.TokenDedent) {
				break
			}
		} else {
			next := p.peekAfterSeparators()
			if indented && next.Kind == token.TokenDedent {
				p.skipSeparators()
				break
			}
			if next.Kind != token.TokenPipe {
				break
			}
			p.skipSeparators()
		}
		p.match(token.TokenPipe)

		firstPat := p.parsePattern()
		if p.peek().Kind != token.TokenPipe {
			var guard ast.NodeID
			if p.match(token.TokenWhen) {
				guardExpr := p.parseExpr(0)
				guard = p.Arena.Add(ast.Node{
					Kind:     ast.KindGuard,
					TokenIdx: ast.NoToken,
					Left:     uint32(guardExpr),
				})
			}
			p.expect(token.TokenArrow)
			body := p.parseBlockBody()
			p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
				Kind:     ast.KindMatchArm,
				TokenIdx: ast.NoToken,
				Left:     uint32(firstPat),
				Right:    uint32(body),
				Data:     uint64(guard),
			})))
			continue
		}

		patsMark := len(p.scratch)
		p.scratch = append(p.scratch, uint32(firstPat))
		for p.match(token.TokenPipe) {
			p.scratch = append(p.scratch, uint32(p.parsePattern()))
		}
		patsEnd := len(p.scratch)
		var guard ast.NodeID
		if p.match(token.TokenWhen) {
			guardExpr := p.parseExpr(0)
			guard = p.Arena.Add(ast.Node{
				Kind:     ast.KindGuard,
				TokenIdx: ast.NoToken,
				Left:     uint32(guardExpr),
			})
		}
		p.expect(token.TokenArrow)
		body := p.parseBlockBody()
		for i := patsMark; i < patsEnd; i++ {
			pat := ast.NodeID(p.scratch[i])
			var op uint16
			if i > patsMark {
				op = 1 // OR-pattern continuation arm
			}
			p.scratch[i] = uint32(p.Arena.Add(ast.Node{
				Kind:     ast.KindMatchArm,
				Op:       op,
				TokenIdx: ast.NoToken,
				Left:     uint32(pat),
				Right:    uint32(body),
				Data:     uint64(guard),
			}))
		}
	}

	if len(p.scratch) == armsMark {
		p.errorf(p.peek(), "expected at least one match arm")
	}

	if indented {
		p.match(token.TokenDedent)
	}
	start, count := p.Arena.AddExtraRaw(p.scratch[armsMark:])
	p.scratch = p.scratch[:armsMark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindBlock,
		TokenIdx: ast.NoToken,
		Left:     start,
		Right:    count,
	})
}

// parsePattern parses structural patterns: wildcards, variables, constants
// (including negative numbers), DU/Option constructors, tuples, lists,
// cons `h :: t`, records, `&` conjunctions, `as` aliases, and `: ?` type tests.
func (p *Parser) parsePattern() ast.NodeID {
	pat := p.parseAndPattern()
	for p.match(token.TokenAs) {
		tokIdx := p.prevTokIdx()
		aliasTok := p.expect(token.TokenIdent)
		aliasID := p.internTok(aliasTok)
		pat = p.Arena.Add(ast.Node{
			Kind:     ast.KindPatAs,
			TokenIdx: tokIdx,
			Left:     uint32(pat),
			Data:     uint64(aliasID),
		})
	}
	return pat
}

func (p *Parser) parseAndPattern() ast.NodeID {
	lhs := p.parseConsPattern()
	for p.match(token.TokenAmp) {
		tokIdx := p.prevTokIdx()
		rhs := p.parseConsPattern()
		lhs = p.Arena.Add(ast.Node{
			Kind:     ast.KindPatAnd,
			TokenIdx: tokIdx,
			Left:     uint32(lhs),
			Right:    uint32(rhs),
		})
	}
	return lhs
}

func (p *Parser) parseConsPattern() ast.NodeID {
	lhs := p.parseAtomicPattern()
	if p.match(token.TokenCons) {
		rhs := p.parseConsPattern()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatCons,
			TokenIdx: ast.NoToken,
			Left:     uint32(lhs),
			Right:    uint32(rhs),
		})
	}
	return lhs
}

func (p *Parser) parseAtomicPattern() ast.NodeID {
	tk := p.peek()
	tokIdx := p.curTokIdx()

	switch tk.Kind {
	case token.TokenUnderscore:
		p.advance()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatWildcard,
			TokenIdx: tokIdx,
		})
	case token.TokenMinus:
		p.advance()
		numTok := p.peek()
		if numTok.Kind == token.TokenInt {
			p.advance()
			v := -p.parseIntTok(numTok)
			c := p.Arena.Add(ast.Node{Kind: ast.KindInt, TokenIdx: tokIdx, Data: uint64(v)})
			return p.Arena.Add(ast.Node{
				Kind:     ast.KindPatConst,
				TokenIdx: tokIdx,
				Left:     uint32(c),
				Data:     uint64(v),
			})
		}
		if numTok.Kind == token.TokenFloat {
			p.advance()
			v := -p.parseFloatTok(numTok)
			bits := math.Float64bits(v)
			c := p.Arena.Add(ast.Node{Kind: ast.KindFloat, TokenIdx: tokIdx, Data: bits})
			return p.Arena.Add(ast.Node{
				Kind:     ast.KindPatConst,
				TokenIdx: tokIdx,
				Left:     uint32(c),
				Data:     bits,
			})
		}
		p.errorf(numTok, "expected numeric literal after '-' in pattern, got %s", numTok.Kind)
		return p.Arena.Add(ast.Node{Kind: ast.KindPatWildcard, TokenIdx: tokIdx})
	case token.TokenInt:
		p.advance()
		v := p.parseIntTok(tk)
		c := p.Arena.Add(ast.Node{Kind: ast.KindInt, TokenIdx: tokIdx, Data: uint64(v)})
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatConst,
			TokenIdx: tokIdx,
			Left:     uint32(c),
			Data:     uint64(v),
		})
	case token.TokenFloat:
		p.advance()
		v := p.parseFloatTok(tk)
		c := p.Arena.Add(ast.Node{Kind: ast.KindFloat, TokenIdx: tokIdx, Data: math.Float64bits(v)})
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatConst,
			TokenIdx: tokIdx,
			Left:     uint32(c),
			Data:     math.Float64bits(v),
		})
	case token.TokenString:
		p.advance()
		sid := p.decodeStringTok(tk)
		c := p.Arena.Add(ast.Node{Kind: ast.KindString, TokenIdx: tokIdx, Data: uint64(sid)})
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatConst,
			TokenIdx: tokIdx,
			Left:     uint32(c),
			Data:     uint64(sid),
		})
	case token.TokenTrue, token.TokenFalse:
		p.advance()
		var b uint64
		if tk.Kind == token.TokenTrue {
			b = 1
		}
		c := p.Arena.Add(ast.Node{Kind: ast.KindBool, TokenIdx: tokIdx, Data: b})
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatConst,
			TokenIdx: tokIdx,
			Left:     uint32(c),
			Data:     b,
		})
	case token.TokenUnit:
		p.advance()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatConst,
			TokenIdx: tokIdx,
		})
	case token.TokenNone:
		p.advance()
		sid := p.internTok(tk)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatDU,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		})
	case token.TokenSome, token.TokenOk, token.TokenError:
		p.advance()
		sid := p.internTok(tk)
		var subPat ast.NodeID
		if p.canStartSubPattern(p.peek().Kind) {
			subPat = p.parseAtomicPattern()
		}
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatDU,
			TokenIdx: tokIdx,
			Left:     uint32(subPat),
			Data:     uint64(sid),
		})
	case token.TokenColonQMark:
		p.advance()
		tyTok := p.expect(token.TokenIdent)
		sid := p.internQualifiedFrom(tyTok)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatTypeTest,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		})
	case token.TokenLParen:
		p.advance()
		if p.match(token.TokenRParen) {
			return p.Arena.Add(ast.Node{Kind: ast.KindPatConst, TokenIdx: tokIdx})
		}
		first := p.parsePattern()
		if p.match(token.TokenComma) {
			mark := len(p.scratch)
			p.scratch = append(p.scratch, uint32(first))
			for !p.isEOF() && p.peek().Kind != token.TokenRParen {
				p.scratch = append(p.scratch, uint32(p.parsePattern()))
				if !p.match(token.TokenComma) {
					break
				}
			}
			p.expect(token.TokenRParen)
			start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
			p.scratch = p.scratch[:mark]
			return p.Arena.Add(ast.Node{
				Kind:     ast.KindPatTuple,
				TokenIdx: tokIdx,
				Left:     start,
				Right:    count,
			})
		}
		p.expect(token.TokenRParen)
		return first
	case token.TokenLArray:
		p.advance()
		mark := len(p.scratch)
		for !p.isEOF() && p.peek().Kind != token.TokenRArray {
			p.scratch = append(p.scratch, uint32(p.parsePattern()))
			if !p.match(token.TokenSemicolon) && !p.match(token.TokenSemi) && !p.match(token.TokenComma) {
				break
			}
		}
		p.expect(token.TokenRArray)
		start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatArray,
			TokenIdx: tokIdx,
			Left:     start,
			Right:    count,
		})
	case token.TokenLBrack:
		p.advance()
		mark := len(p.scratch)
		for !p.isEOF() && p.peek().Kind != token.TokenRBrack {
			p.scratch = append(p.scratch, uint32(p.parsePattern()))
			if !p.match(token.TokenSemicolon) && !p.match(token.TokenSemi) && !p.match(token.TokenComma) {
				break
			}
		}
		p.expect(token.TokenRBrack)
		start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatList,
			TokenIdx: tokIdx,
			Left:     start,
			Right:    count,
		})
	case token.TokenLBrace:
		p.advance()
		mark := len(p.scratch)
		for !p.isEOF() && p.peek().Kind != token.TokenRBrace {
			p.skipSeparators()
			if p.peek().Kind == token.TokenRBrace {
				break
			}
			fTokIdx := p.curTokIdx()
			fTok := p.expect(token.TokenIdent)
			fID := p.internTok(fTok)
			var subPat ast.NodeID
			if p.match(token.TokenAssign) {
				subPat = p.parsePattern()
			} else {
				// Record pattern punning: `{ x; y }` desugars to `{ x = x; y = y }`.
				subPat = p.Arena.Add(ast.Node{
					Kind:     ast.KindPatVar,
					TokenIdx: fTokIdx,
					Data:     uint64(fID),
				})
			}
			p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
				Kind:     ast.KindRecordField,
				TokenIdx: fTokIdx,
				Left:     uint32(subPat),
				Data:     uint64(fID),
			})))
			p.skipSeparators()
		}
		p.expect(token.TokenRBrace)
		start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatRecord,
			TokenIdx: tokIdx,
			Left:     start,
			Right:    count,
		})
	case token.TokenIdent:
		p.advance()
		raw := tk.Slice(p.src)
		sid := p.Arena.Strings.Intern(raw)
		// Uppercase identifier is a DU or Active Pattern constructor
		if len(raw) > 0 && raw[0] >= 'A' && raw[0] <= 'Z' {
			mark := len(p.scratch)
			for p.canStartSubPattern(p.peek().Kind) {
				p.scratch = append(p.scratch, uint32(p.parseAtomicPattern()))
			}
			count := len(p.scratch) - mark
			var subPat ast.NodeID
			var argsBlock ast.NodeID
			if count == 1 {
				subPat = ast.NodeID(p.scratch[mark])
			} else if count >= 2 {
				start, nArgs := p.Arena.AddExtraRaw(p.scratch[mark : mark+count-1])
				argsBlock = p.Arena.Add(ast.Node{
					Kind:     ast.KindBlock,
					TokenIdx: ast.NoToken,
					Left:     start,
					Right:    nArgs,
				})
				subPat = ast.NodeID(p.scratch[mark+count-1])
			}
			p.scratch = p.scratch[:mark]
			return p.Arena.Add(ast.Node{
				Kind:     ast.KindPatDU,
				TokenIdx: tokIdx,
				Left:     uint32(subPat),
				Right:    uint32(argsBlock),
				Data:     uint64(sid),
			})
		}
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPatVar,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		})
	default:
		p.errorf(tk, "unexpected token in pattern: %s", tk.Kind)
		p.advance()
		return p.Arena.Add(ast.Node{Kind: ast.KindPatWildcard, TokenIdx: tokIdx})
	}
}

func (p *Parser) canStartSubPattern(k token.TokenKind) bool {
	switch k {
	case token.TokenIdent, token.TokenUnderscore, token.TokenMinus, token.TokenInt, token.TokenFloat,
		token.TokenString, token.TokenTrue, token.TokenFalse, token.TokenUnit,
		token.TokenLParen, token.TokenLBrack, token.TokenLArray, token.TokenLBrace,
		token.TokenSome, token.TokenNone, token.TokenOk, token.TokenError:
		return true
	default:
		return false
	}
}

// parseActivePattern parses `let (|Even|Odd|) n = body`.
func (p *Parser) parseActivePattern(tokIdx uint32) ast.NodeID {
	p.expect(token.TokenLActive)
	tagsMark := len(p.scratch)
	var flags uint8
	for !p.isEOF() && p.peek().Kind != token.TokenRActive {
		if p.match(token.TokenUnderscore) {
			flags |= ast.FlagPartialPat
		} else {
			tagTokIdx := p.curTokIdx()
			tagTok := p.expect(token.TokenIdent)
			tagID := p.internTok(tagTok)
			p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
				Kind:     ast.KindIdent,
				TokenIdx: tagTokIdx,
				Data:     uint64(tagID),
			})))
		}
		if !p.match(token.TokenPipe) {
			break
		}
	}
	p.expect(token.TokenRActive)

	paramsMark := len(p.scratch)
	for !p.isEOF() && p.peek().Kind != token.TokenAssign {
		param := p.parseParamPattern()
		if param == ast.NoNode {
			break
		}
		p.scratch = append(p.scratch, uint32(param))
	}
	paramsEnd := len(p.scratch)
	p.expect(token.TokenAssign)
	rhs := p.parseBlockBody()
	rhs = p.wrapLambdaParamsRaw(tokIdx, paramsMark, paramsEnd, rhs)
	p.scratch = p.scratch[:paramsMark]

	p.scratch = append(p.scratch, uint32(rhs))
	start, count := p.Arena.AddExtraRaw(p.scratch[tagsMark:])
	var firstTagName uint64
	if count > 1 {
		firstTagName = p.Arena.Get(ast.NodeID(p.scratch[tagsMark])).Data
	}
	p.scratch = p.scratch[:tagsMark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindActivePattern,
		Flags:    flags,
		TokenIdx: tokIdx,
		Left:     start,
		Right:    count,
		Data:     firstTagName,
	})
}
