package parser

import (
	"math"
	"unicode/utf8"

	"fml/internal/ast"
	"fml/internal/token"
)

// Precedence levels for Pratt expression parsing.
// One Pratt loop with a binding power table handles every operator from `<-`
// to function application without recursive precedence functions.
const (
	precNone       = 0
	precMutate     = 10 // <-
	precPipe       = 20 // |>, <|
	precCompose    = 25 // >>, <<
	precOr         = 30 // ||
	precAnd        = 35 // &&
	precCompare    = 40 // =, ==, <>, !=, <, <=, >, >=
	precConsAppend = 50 // ::, @, ..
	precSum        = 60 // +, -
	precProduct    = 70 // *, /, %
	precPower      = 75 // ^
	precPrefix     = 80 // unary -, not
	precApply      = 90 // function application f x
	precDot        = 95 // record/member field access r.Field
)

func (p *Parser) parseExpr(minPrec int) ast.NodeID {
	lhs := p.parsePrefix()
	if lhs == ast.NoNode {
		return ast.NoNode
	}

	for !p.isEOF() {
		tk := p.peek()

		// Field access: expr.Field (and optional method invocation)
		if tk.Kind == token.TokenDot && precDot >= minPrec {
			p.advance()
			fieldTok := p.expect(token.TokenIdent)
			fieldID := p.internTok(fieldTok)
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindFieldAccess,
				TokenIdx: p.prevTokIdx(),
				Left:     uint32(lhs),
				Data:     uint64(fieldID),
			})
			continue
		}

		// Juxtaposition function application: `f x`
		if precApply > minPrec && p.canStartApplicationArg(tk.Kind) {
			appTokIdx := p.curTokIdx()
			arg := p.parseAppArg()
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindApply,
				TokenIdx: appTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(arg),
			})
			continue
		}

		prec, rightAssoc := infixPrecedence(tk.Kind)
		if prec == precNone || prec <= minPrec {
			break
		}
		if prec < precOr && p.hasPlaceholders() {
			lhs = p.finishPlaceholderLambda(lhs)
		}

		opTokIdx := p.curTokIdx()
		opTok := p.advance()
		if opTok.Kind == token.TokenRange {
			mid := p.parseExpr(prec)
			var stepNode ast.NodeID
			endNode := mid
			if p.match(token.TokenRange) {
				stepNode = mid
				endNode = p.parseExpr(prec)
			}
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindRange,
				TokenIdx: opTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(endNode),
				Data:     uint64(stepNode),
			})
			continue
		}
		nextMinPrec := prec
		if rightAssoc {
			nextMinPrec = prec - 1
		}
		rhs := p.parseExpr(nextMinPrec)

		switch opTok.Kind {
		case token.TokenMutate:
			var targetName uint64
			if p.Arena.Get(lhs).Kind == ast.KindIdent {
				targetName = p.Arena.Get(lhs).Data
			}
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindMutate,
				TokenIdx: opTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(rhs),
				Data:     targetName,
			})
		case token.TokenPipeRight:
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindPipeRight,
				TokenIdx: opTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(rhs),
			})
		case token.TokenPipeLeft:
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindPipeLeft,
				Flags:    ast.FlagBackward,
				TokenIdx: opTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(rhs),
			})
		case token.TokenComposeRight:
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindCompose,
				TokenIdx: opTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(rhs),
			})
		case token.TokenComposeLeft:
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindCompose,
				Flags:    ast.FlagBackward,
				TokenIdx: opTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(rhs),
			})
		default:
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindInfix,
				Op:       uint16(opTok.Kind),
				TokenIdx: opTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(rhs),
			})
		}
	}

	if minPrec < precOr && p.hasPlaceholders() {
		lhs = p.finishPlaceholderLambda(lhs)
	}

	return lhs
}

func (p *Parser) parsePrefix() ast.NodeID {
	tk := p.peek()
	switch tk.Kind {
	case token.TokenLet, token.TokenUse:
		return p.parseLetOrUse()
	case token.TokenLetBang, token.TokenDoBang, token.TokenUseBang:
		return p.parseBangBinding()
	case token.TokenReturn, token.TokenReturnBang, token.TokenYield, token.TokenYieldBang:
		return p.parseReturnOrYield()
	case token.TokenFn:
		return p.parseLambda()
	case token.TokenFunction:
		return p.parseFunctionMatchLambda()
	case token.TokenMatch:
		return p.parseMatch()
	case token.TokenIf:
		return p.parseIf()
	case token.TokenFor:
		return p.parseFor()
	case token.TokenWhile:
		return p.parseWhile()
	case token.TokenTry:
		return p.parseTry()
	case token.TokenRaise:
		tokIdx := p.curTokIdx()
		p.advance()
		arg := p.parseExpr(precPrefix)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindRaise,
			TokenIdx: tokIdx,
			Left:     uint32(arg),
		})
	case token.TokenLazy:
		tokIdx := p.curTokIdx()
		p.advance()
		var arg ast.NodeID
		if p.peek().Kind == token.TokenIndent {
			arg = p.parseBlockBody()
		} else {
			arg = p.parseExpr(precPipe)
		}
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindLazy,
			TokenIdx: tokIdx,
			Left:     uint32(arg),
		})
	case token.TokenSeq, token.TokenAsync, token.TokenTask:
		if p.peekAt(1).Kind == token.TokenLBrace {
			return p.parseComputationExpr()
		}
		return p.parsePrimary()
	case token.TokenMinus, token.TokenNot:
		tokIdx := p.curTokIdx()
		opTok := p.advance()
		operand := p.parseExpr(precPrefix)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindPrefix,
			Op:       uint16(opTok.Kind),
			TokenIdx: tokIdx,
			Left:     uint32(operand),
		})
	case token.TokenSome, token.TokenNone:
		return p.parseOptionLiteral()
	case token.TokenOk, token.TokenError:
		return p.parseResultLiteral()
	default:
		return p.parsePrimary()
	}
}

func (p *Parser) parsePrimary() ast.NodeID {
	tk := p.peek()
	tokIdx := p.curTokIdx()

	switch tk.Kind {
	case token.TokenInt:
		p.advance()
		val := p.parseIntTok(tk)
		node := p.Arena.Add(ast.Node{
			Kind:     ast.KindInt,
			TokenIdx: tokIdx,
			Data:     uint64(val),
		})
		if p.peek().Kind == token.TokenLt && p.looksLikeMeasureSuffix(false) {
			p.advance()
			unitNode := p.parseMeasureUnitExpr()
			p.expectMeasureGt()
			node = p.Arena.Add(ast.Node{
				Kind:     ast.KindMeasure,
				TokenIdx: tokIdx,
				Left:     uint32(node),
				Right:    uint32(unitNode),
			})
		}
		return node
	case token.TokenFloat:
		p.advance()
		val := p.parseFloatTok(tk)
		node := p.Arena.Add(ast.Node{
			Kind:     ast.KindFloat,
			TokenIdx: tokIdx,
			Data:     math.Float64bits(val),
		})
		if p.peek().Kind == token.TokenLt && p.looksLikeMeasureSuffix(false) {
			p.advance()
			unitNode := p.parseMeasureUnitExpr()
			p.expectMeasureGt()
			node = p.Arena.Add(ast.Node{
				Kind:     ast.KindMeasure,
				TokenIdx: tokIdx,
				Left:     uint32(node),
				Right:    uint32(unitNode),
			})
		}
		return node
	case token.TokenString:
		p.advance()
		sid := p.decodeStringTok(tk)
		return p.parsePostfixDot(p.Arena.Add(ast.Node{
			Kind:     ast.KindString,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		}))
	case token.TokenInterpLiteral, token.TokenInterpStart:
		return p.parsePostfixDot(p.parseInterpolatedString())
	case token.TokenTrue:
		p.advance()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindBool,
			TokenIdx: tokIdx,
			Data:     1,
		})
	case token.TokenFalse:
		p.advance()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindBool,
			TokenIdx: tokIdx,
			Data:     0,
		})
	case token.TokenUnit:
		p.advance()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindUnit,
			TokenIdx: tokIdx,
		})
	case token.TokenNone:
		p.advance()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindOption,
			TokenIdx: tokIdx,
			Data:     0,
		})
	case token.TokenSome, token.TokenOk, token.TokenError:
		p.advance()
		sid := p.internTok(tk)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		})
	case token.TokenIllegal:
		p.errorf(tk, "lexical error: invalid or unterminated token %q", tk.Slice(p.src))
		p.advance()
		return ast.NoNode
	case token.TokenIdent, token.TokenSeq, token.TokenAsync, token.TokenTask:
		// Check for custom computation expression `builder { ... }`
		if p.peekAt(1).Kind == token.TokenLBrace && p.looksLikeCompExprBrace() {
			return p.parseComputationExpr()
		}
		p.advance()
		sid := p.internTok(tk)
		node := p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		})
		return p.parsePostfixDot(node)
	case token.TokenLParen:
		return p.parsePostfixDot(p.parseParenOrTuple())
	case token.TokenLBrack:
		return p.parsePostfixDot(p.parseListLiteral())
	case token.TokenLArray:
		return p.parsePostfixDot(p.parseArrayLiteral())
	case token.TokenLBrace:
		return p.parsePostfixDot(p.parseBraceRecordOrObjExpr())
	case token.TokenLQuote:
		return p.parseQuotation()
	case token.TokenUnderscore:
		return p.parseUnderscoreExpr()
	default:
		p.errorf(tk, "unexpected token in expression: %s (%q)", tk.Kind, tk.Slice(p.src))
		p.advance()
		return ast.NoNode
	}
}

func (p *Parser) parsePostfixDot(node ast.NodeID) ast.NodeID {
	for p.peek().Kind == token.TokenDot {
		p.advance()
		if p.peek().Kind == token.TokenLBrack {
			brackTokIdx := p.curTokIdx()
			p.advance()
			savedBase := p.placeholderBase
			savedBare := p.barePlaceholder
			p.placeholderBase = len(p.placeholderParams)
			p.barePlaceholder = ast.NoNode
			var startNode, endNode ast.NodeID
			if p.match(token.TokenRange) {
				if p.peek().Kind != token.TokenRBrack {
					endNode = p.parseExpr(0)
				}
			} else {
				startNode = p.parseExpr(precConsAppend)
				p.expect(token.TokenRange)
				if p.peek().Kind != token.TokenRBrack {
					endNode = p.parseExpr(0)
				}
			}
			p.placeholderParams = p.placeholderParams[:p.placeholderBase]
			p.placeholderBase = savedBase
			p.barePlaceholder = savedBare
			p.expect(token.TokenRBrack)
			node = p.Arena.Add(ast.Node{
				Kind:     ast.KindSlice,
				TokenIdx: brackTokIdx,
				Left:     uint32(node),
				Right:    uint32(startNode),
				Data:     uint64(endNode),
			})
			continue
		}
		fTok := p.expect(token.TokenIdent)
		fID := p.internTok(fTok)
		node = p.Arena.Add(ast.Node{
			Kind:     ast.KindFieldAccess,
			TokenIdx: p.prevTokIdx(),
			Left:     uint32(node),
			Data:     uint64(fID),
		})
	}
	return node
}

func (p *Parser) parseUnderscoreExpr() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.advance()
	argIdx := len(p.placeholderParams) - p.placeholderBase
	sid := p.getPlaceholderArgSid(argIdx)
	paramNode := p.Arena.Add(ast.Node{
		Kind:     ast.KindIdent,
		TokenIdx: tokIdx,
		Data:     uint64(sid),
	})
	p.placeholderParams = append(p.placeholderParams, paramNode)
	node := p.Arena.Add(ast.Node{
		Kind:     ast.KindIdent,
		TokenIdx: tokIdx,
		Data:     uint64(sid),
	})
	if p.peek().Kind != token.TokenDot {
		if argIdx == 0 {
			p.barePlaceholder = node
		}
		return node
	}
	return p.parsePostfixDot(node)
}

func (p *Parser) parseAppArg() ast.NodeID {
	savedBase := p.placeholderBase
	savedBare := p.barePlaceholder
	p.placeholderBase = len(p.placeholderParams)
	p.barePlaceholder = ast.NoNode
	arg := p.parsePrimary()
	if p.hasPlaceholders() {
		arg = p.finishPlaceholderLambda(arg)
	}
	p.placeholderParams = p.placeholderParams[:p.placeholderBase]
	p.placeholderBase = savedBase
	p.barePlaceholder = savedBare
	return arg
}

func (p *Parser) finishPlaceholderLambda(body ast.NodeID) ast.NodeID {
	base := p.placeholderBase
	count := len(p.placeholderParams) - base
	bareNode := p.barePlaceholder
	p.barePlaceholder = ast.NoNode
	if count == 0 {
		return body
	}
	if count == 1 && body == bareNode && bareNode != ast.NoNode {
		p.placeholderParams = p.placeholderParams[:base]
		tokIdx := p.Arena.Get(bareNode).TokenIdx
		var tk token.Token
		if tokIdx != ast.NoToken && int(tokIdx) < len(p.Arena.Tokens) {
			tk = p.Arena.Tokens[tokIdx]
		}
		p.errorf(tk, "unexpected wildcard '_' in expression")
		return ast.NoNode
	}
	res := body
	for i := len(p.placeholderParams) - 1; i >= base; i-- {
		paramNode := p.placeholderParams[i]
		pn := *p.Arena.Get(paramNode)
		res = p.Arena.Add(ast.Node{
			Kind:     ast.KindLambda,
			TokenIdx: pn.TokenIdx,
			Left:     uint32(paramNode),
			Right:    uint32(res),
			Data:     pn.Data,
		})
	}
	p.placeholderParams = p.placeholderParams[:base]
	return res
}

func (p *Parser) parseLambda() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenFn)
	paramsMark := len(p.scratch)
	for !p.isEOF() && p.peek().Kind != token.TokenArrow {
		param := p.parseParamPattern()
		if param == ast.NoNode {
			break
		}
		p.scratch = append(p.scratch, uint32(param))
	}
	paramsEnd := len(p.scratch)
	p.expect(token.TokenArrow)
	body := p.parseBlockBody()

	if paramsEnd == paramsMark {
		unitNode := p.Arena.Add(ast.Node{Kind: ast.KindUnit, TokenIdx: tokIdx})
		p.scratch = append(p.scratch, uint32(unitNode))
		paramsEnd++
	}
	res := p.wrapLambdaParamsRaw(tokIdx, paramsMark, paramsEnd, body)
	p.scratch = p.scratch[:paramsMark]
	return res
}

func (p *Parser) canStartApplicationArg(k token.TokenKind) bool {
	switch k {
	case token.TokenIdent, token.TokenInt, token.TokenFloat, token.TokenString,
		token.TokenInterpStart, token.TokenInterpLiteral,
		token.TokenTrue, token.TokenFalse, token.TokenUnit, token.TokenNone,
		token.TokenSome, token.TokenOk, token.TokenError,
		token.TokenLParen, token.TokenLBrack, token.TokenLArray, token.TokenLBrace,
		token.TokenLQuote:
		return true
	case token.TokenUnderscore:
		return p.peekAt(1).Kind == token.TokenDot
	default:
		return false
	}
}

func infixPrecedence(k token.TokenKind) (prec int, rightAssoc bool) {
	switch k {
	case token.TokenMutate:
		return precMutate, true
	case token.TokenPipeRight:
		return precPipe, false
	case token.TokenPipeLeft:
		return precPipe, true
	case token.TokenComposeRight, token.TokenComposeLeft:
		return precCompose, false
	case token.TokenOrOr:
		return precOr, false
	case token.TokenAndAnd:
		return precAnd, false
	case token.TokenAssign, token.TokenEq, token.TokenNeq,
		token.TokenLt, token.TokenLe, token.TokenGt, token.TokenGe:
		return precCompare, false
	case token.TokenCons, token.TokenAppend, token.TokenRange:
		return precConsAppend, true
	case token.TokenPlus, token.TokenMinus:
		return precSum, false
	case token.TokenStar, token.TokenSlash, token.TokenPercent:
		return precProduct, false
	case token.TokenCaret:
		return precPower, true
	default:
		return precNone, false
	}
}

func hexDigitVal(b byte) (byte, bool) {
	switch {
	case b >= '0' && b <= '9':
		return b - '0', true
	case b >= 'a' && b <= 'f':
		return b - 'a' + 10, true
	case b >= 'A' && b <= 'F':
		return b - 'A' + 10, true
	default:
		return 0, false
	}
}

func appendEscapeSeq(out []byte, raw []byte, i int) ([]byte, int) {
	switch raw[i] {
	case 'n':
		return append(out, '\n'), i
	case 't':
		return append(out, '\t'), i
	case 'r':
		return append(out, '\r'), i
	case '0':
		return append(out, 0), i
	case '"':
		return append(out, '"'), i
	case '\'':
		return append(out, '\''), i
	case '\\':
		return append(out, '\\'), i
	case 'x':
		if i+2 < len(raw) {
			if h1, ok1 := hexDigitVal(raw[i+1]); ok1 {
				if h2, ok2 := hexDigitVal(raw[i+2]); ok2 {
					return append(out, (h1<<4)|h2), i + 2
				}
			}
		}
		return append(out, raw[i]), i
	case 'u':
		if i+4 < len(raw) {
			h1, ok1 := hexDigitVal(raw[i+1])
			h2, ok2 := hexDigitVal(raw[i+2])
			h3, ok3 := hexDigitVal(raw[i+3])
			h4, ok4 := hexDigitVal(raw[i+4])
			if ok1 && ok2 && ok3 && ok4 {
				r := rune(uint32(h1)<<12 | uint32(h2)<<8 | uint32(h3)<<4 | uint32(h4))
				return utf8.AppendRune(out, r), i + 4
			}
		}
		return append(out, raw[i]), i
	default:
		return append(out, raw[i]), i
	}
}

func (p *Parser) unescapeStringBytes(raw []byte) []byte {
	hasEscape := false
	for _, b := range raw {
		if b == '\\' {
			hasEscape = true
			break
		}
	}
	if !hasEscape {
		return raw
	}
	out := p.byteBuf[:0]
	for i := 0; i < len(raw); i++ {
		if raw[i] == '\\' && i+1 < len(raw) {
			i++
			out, i = appendEscapeSeq(out, raw, i)
		} else {
			out = append(out, raw[i])
		}
	}
	p.byteBuf = out
	return out
}

func (p *Parser) unescapeInterpBytes(raw []byte) []byte {
	needsWork := false
	for i := 0; i < len(raw); i++ {
		if raw[i] == '\\' || ((raw[i] == '{' || raw[i] == '}') && i+1 < len(raw) && raw[i+1] == raw[i]) {
			needsWork = true
			break
		}
	}
	if !needsWork {
		return raw
	}
	out := p.byteBuf[:0]
	for i := 0; i < len(raw); i++ {
		if raw[i] == '\\' && i+1 < len(raw) {
			i++
			out, i = appendEscapeSeq(out, raw, i)
		} else if (raw[i] == '{' || raw[i] == '}') && i+1 < len(raw) && raw[i+1] == raw[i] {
			out = append(out, raw[i])
			i++
		} else {
			out = append(out, raw[i])
		}
	}
	p.byteBuf = out
	return out
}

func (p *Parser) appendInterpChunk(tk token.Token, idx uint32) {
	raw := p.unescapeInterpBytes(tk.Slice(p.src))
	if len(raw) == 0 {
		return
	}
	sid := p.Arena.Strings.Intern(raw)
	p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
		Kind:     ast.KindString,
		TokenIdx: idx,
		Data:     uint64(sid),
	})))
}

func (p *Parser) parseInterpolatedString() ast.NodeID {
	tokIdx := p.curTokIdx()
	first := p.advance()

	if first.Kind == token.TokenInterpLiteral {
		raw := p.unescapeInterpBytes(first.Slice(p.src))
		sid := p.Arena.Strings.Intern(raw)
		strNode := p.Arena.Add(ast.Node{
			Kind:     ast.KindString,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		})
		one := [1]uint32{uint32(strNode)}
		start, count := p.Arena.AddExtraRaw(one[:])
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindInterpolatedString,
			TokenIdx: tokIdx,
			Left:     start,
			Right:    count,
		})
	}

	mark := len(p.scratch)
	p.appendInterpChunk(first, tokIdx)

	for !p.isEOF() {
		holeTokIdx := p.curTokIdx()
		savedBase := p.placeholderBase
		savedBare := p.barePlaceholder
		p.placeholderBase = len(p.placeholderParams)
		p.barePlaceholder = ast.NoNode
		expr := p.parseExpr(0)
		p.placeholderParams = p.placeholderParams[:p.placeholderBase]
		p.placeholderBase = savedBase
		p.barePlaceholder = savedBare

		var fmtSID token.StringID
		if p.peek().Kind == token.TokenInterpFmt {
			fmtTok := p.advance()
			fmtSID = p.Arena.Strings.Intern(fmtTok.Slice(p.src))
		}

		p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
			Kind:     ast.KindInterpHole,
			TokenIdx: holeTokIdx,
			Left:     uint32(expr),
			Data:     uint64(fmtSID),
		})))

		if p.peek().Kind == token.TokenInterpMid {
			midIdx := p.curTokIdx()
			midTok := p.advance()
			p.appendInterpChunk(midTok, midIdx)
			continue
		}
		if p.peek().Kind == token.TokenInterpEnd {
			endIdx := p.curTokIdx()
			endTok := p.advance()
			p.appendInterpChunk(endTok, endIdx)
			break
		}
		p.errorf(p.peek(), "unterminated interpolated string")
		break
	}

	start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
	p.scratch = p.scratch[:mark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindInterpolatedString,
		TokenIdx: tokIdx,
		Left:     start,
		Right:    count,
	})
}
