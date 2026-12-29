package parser

import (
	"fml/internal/ast"
	"fml/internal/token"
)

// parseExceptionDecl parses `exception Ident` or `exception Ident of TypeExpr`.
func (p *Parser) parseExceptionDecl() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenException)
	nameTok := p.expect(token.TokenIdent)
	nameID := p.internTok(nameTok)

	var payload ast.NodeID
	if p.match(token.TokenOf) {
		payload = p.parseTypeExpr()
	}

	return p.Arena.Add(ast.Node{
		Kind:     ast.KindExceptionDecl,
		TokenIdx: tokIdx,
		Left:     uint32(payload),
		Data:     uint64(nameID),
	})
}

// parseTypeDecl parses F# `type` declarations:
// - `[<Measure>] type kg`
// - Records: `type Person = { Name: string; Age: int }`
// - Discriminated Unions: `type Shape = Circle of float | Rect of float * float`
// - Classes: `type MyClass(x: int) = member _.X = x`
// - Interfaces: `type IPrintable = abstract member Print: unit -> unit`
// - Type Extensions: `type System.Int32 with member this.IsEven = ...`
// - Type Providers: `type DB = SqlDataProvider<...>`
func (p *Parser) parseTypeDecl(isMeasure bool) ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenType)
	first := p.parseSingleTypeDeclBody(tokIdx, isMeasure)

	// Mutually recursive types: `type A = ... and B = ...`
	if !isMeasure && p.peekAfterSeparators().Kind == token.TokenAnd {
		mark := len(p.scratch)
		p.scratch = append(p.scratch, uint32(first))
		for p.peekAfterSeparators().Kind == token.TokenAnd {
			p.skipSeparators()
			andTokIdx := p.curTokIdx()
			p.advance() // consume `and`
			next := p.parseSingleTypeDeclBody(andTokIdx, false)
			p.scratch = append(p.scratch, uint32(next))
		}
		start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindBlock,
			Flags:    ast.FlagRec,
			TokenIdx: tokIdx,
			Left:     start,
			Right:    count,
		})
	}
	return first
}

func (p *Parser) parseSingleTypeDeclBody(tokIdx uint32, isMeasure bool) ast.NodeID {
	// Parse qualified type name (e.g., System.Int32 or Person)
	nameTok := p.expect(token.TokenIdent)
	nameID := p.internQualifiedFrom(nameTok)

	// Optional generic type parameters: `'a` or `<'a>` or `<'a, 'b>`
	tpMark, tpEnd := p.parseTypeParams()

	// Unit of Measure declaration: `[<Measure>] type kg`
	if isMeasure && p.peek().Kind != token.TokenAssign {
		p.scratch = p.scratch[:tpMark]
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindMeasure,
			TokenIdx: tokIdx,
			Data:     uint64(nameID),
		})
	}

	// Type extension: `type System.Int32 with member ...`
	if p.match(token.TokenWith) {
		p.scratch = p.scratch[:tpMark]
		members := p.parseMemberList()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeExt,
			TokenIdx: tokIdx,
			Left:     uint32(members),
			Data:     uint64(nameID),
		})
	}

	// Primary constructor class: `type MyClass(x: int) = ...` or `type MyClass() = ...`
	if p.peek().Kind == token.TokenLParen || p.peek().Kind == token.TokenUnit {
		p.scratch = p.scratch[:tpMark]
		ctorParam := p.parseParamPattern()
		p.expect(token.TokenAssign)
		members := p.parseMemberList()
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindClass,
			TokenIdx: tokIdx,
			Left:     uint32(ctorParam),
			Right:    uint32(members),
			Data:     uint64(nameID),
		})
	}

	if !p.match(token.TokenAssign) {
		p.scratch = p.scratch[:tpMark]
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindMeasure,
			TokenIdx: tokIdx,
			Data:     uint64(nameID),
		})
	}

	res := p.parseTypeDeclRHS(tokIdx, nameID, tpMark, tpEnd)
	p.scratch = p.scratch[:tpMark]
	return res
}

func (p *Parser) parseTypeParams() (int, int) {
	mark := len(p.scratch)
	if p.peek().Kind == token.TokenApostrophe {
		p.advance()
		tvTok := p.expect(token.TokenIdent)
		sid := p.internTypeVar(tvTok)
		p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeIdent,
			TokenIdx: p.prevTokIdx(),
			Data:     uint64(sid),
		})))
	} else if p.match(token.TokenLt) {
		for !p.isEOF() && p.peek().Kind != token.TokenGt {
			if p.match(token.TokenApostrophe) {
				tvTok := p.expect(token.TokenIdent)
				sid := p.internTypeVar(tvTok)
				p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
					Kind:     ast.KindTypeIdent,
					TokenIdx: p.prevTokIdx(),
					Data:     uint64(sid),
				})))
			} else if p.peek().Kind == token.TokenIdent {
				tvTok := p.advance()
				sid := p.internTok(tvTok)
				p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
					Kind:     ast.KindTypeIdent,
					TokenIdx: p.prevTokIdx(),
					Data:     uint64(sid),
				})))
			} else {
				p.advance()
			}
			p.match(token.TokenComma)
		}
		p.match(token.TokenGt)
	}
	return mark, len(p.scratch)
}

func (p *Parser) parseTypeDeclRHS(tokIdx uint32, nameID token.StringID, tpMark, tpEnd int) ast.NodeID {
	indented := p.match(token.TokenIndent)

	// Record type: `type Person = { Name: string; Age: int }`
	if p.peek().Kind == token.TokenLBrace {
		p.advance()
		braceIndented := p.match(token.TokenIndent)
		mark := len(p.scratch)
		for !p.isEOF() && p.peek().Kind != token.TokenRBrace {
			p.skipSeparators()
			if braceIndented && p.peek().Kind == token.TokenDedent {
				p.advance()
				braceIndented = false
				continue
			}
			if p.peek().Kind == token.TokenRBrace {
				break
			}
			fieldTokIdx := p.curTokIdx()
			fMut := p.match(token.TokenMutable)
			fTok := p.expect(token.TokenIdent)
			fID := p.internTok(fTok)
			p.expect(token.TokenColon)
			fType := p.parseTypeExpr()
			var flags uint8
			if fMut {
				flags |= ast.FlagMutable
			}
			p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
				Kind:     ast.KindRecordField,
				Flags:    flags,
				TokenIdx: fieldTokIdx,
				Left:     uint32(fType),
				Data:     uint64(fID),
			})))
			p.skipSeparators()
		}
		if braceIndented {
			p.match(token.TokenDedent)
		}
		p.expect(token.TokenRBrace)
		fieldCount := uint32(len(p.scratch) - mark)
		paramCount := uint16(tpEnd - tpMark)
		if paramCount > 0 {
			p.scratch = append(p.scratch, p.scratch[tpMark:tpEnd]...)
		}
		start, _ := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		if indented {
			p.match(token.TokenDedent)
		}
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindRecordType,
			Op:       paramCount,
			TokenIdx: tokIdx,
			Left:     start,
			Right:    fieldCount,
			Data:     uint64(nameID),
		})
	}

	// Interface / Abstract Member declaration: `type IPrintable = abstract member ...`
	if p.peek().Kind == token.TokenAbstract || p.peek().Kind == token.TokenInterface {
		members := p.parseMemberList()
		if indented {
			p.match(token.TokenDedent)
		}
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindInterface,
			TokenIdx: tokIdx,
			Left:     uint32(members),
			Data:     uint64(nameID),
		})
	}

	// Type Provider: `type DB = SqlDataProvider<...>`
	if p.looksLikeTypeProvider() {
		provTok := p.advance()
		provID := p.internTok(provTok)
		provNode := p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: p.prevTokIdx(),
			Data:     uint64(provID),
		})
		p.expect(token.TokenLt)
		var argNode ast.NodeID
		if p.peek().Kind != token.TokenGt {
			if p.peek().Kind == token.TokenRange || (p.peek().Kind == token.TokenDot && p.peekAt(1).Kind == token.TokenRange) {
				for !p.isEOF() && p.peek().Kind != token.TokenGt {
					p.advance()
				}
			} else {
				argNode = p.parsePrimary()
			}
		}
		p.expect(token.TokenGt)
		if indented {
			p.match(token.TokenDedent)
		}
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeProvider,
			TokenIdx: tokIdx,
			Left:     uint32(provNode),
			Right:    uint32(argNode),
			Data:     uint64(nameID),
		})
	}

	// Transparent Type Alias: `type Alias<'a> = TargetType`
	if p.looksLikeTypeAlias(tpEnd > tpMark) {
		targetType := p.parseTypeExpr()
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
		if indented {
			p.match(token.TokenDedent)
		}
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeAlias,
			TokenIdx: tokIdx,
			Left:     uint32(targetType),
			Right:    uint32(paramBlock),
			Data:     uint64(nameID),
		})
	}

	// Discriminated Union (ADT): `type Shape = Circle of float | Rect of float * float`
	hasPipe := p.peek().Kind == token.TokenPipe
	caseTokIdx := p.curTokIdx()
	p.match(token.TokenPipe)
	mark := len(p.scratch)
	for !p.isEOF() {
		if !hasPipe {
			caseTokIdx = p.curTokIdx()
		}
		caseTok := p.expect(token.TokenIdent)
		caseID := p.internTok(caseTok)
		var payloadType ast.NodeID
		if p.match(token.TokenOf) {
			payloadType = p.parseTypeExpr()
		}
		p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
			Kind:     ast.KindDUCase,
			TokenIdx: caseTokIdx,
			Left:     uint32(payloadType),
			Data:     uint64(caseID),
		})))
		if p.peek().Kind != token.TokenPipe {
			break
		}
		hasPipe = true
		caseTokIdx = p.curTokIdx()
		p.advance()
	}
	caseCount := uint32(len(p.scratch) - mark)
	paramCount := uint16(tpEnd - tpMark)
	if paramCount > 0 {
		p.scratch = append(p.scratch, p.scratch[tpMark:tpEnd]...)
	}
	start, _ := p.Arena.AddExtraRaw(p.scratch[mark:])
	p.scratch = p.scratch[:mark]
	if indented {
		p.match(token.TokenDedent)
	}
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindDUType,
		Op:       paramCount,
		TokenIdx: tokIdx,
		Left:     start,
		Right:    caseCount,
		Data:     uint64(nameID),
	})
}

func (p *Parser) looksLikeTypeProvider() bool {
	if p.peek().Kind != token.TokenIdent || p.peekAt(1).Kind != token.TokenLt {
		return false
	}
	t2 := p.peekAt(2).Kind
	if t2 == token.TokenString || t2 == token.TokenRange || t2 == token.TokenDot {
		return true
	}
	raw := p.peek().Slice(p.src)
	return len(raw) >= 8 && string(raw[len(raw)-8:]) == "Provider"
}

func (p *Parser) looksLikeTypeAlias(hasTypeParams bool) bool {
	if p.peek().Kind == token.TokenPipe {
		return false
	}
	if p.peek().Kind == token.TokenIdent && (p.peekAt(1).Kind == token.TokenOf || p.peekAt(1).Kind == token.TokenPipe) {
		return false
	}
	if hasTypeParams || p.peek().Kind == token.TokenApostrophe || p.peek().Kind == token.TokenLParen {
		return true
	}
	if p.peek().Kind == token.TokenIdent {
		t1 := p.peekAt(1)
		if t1.Kind == token.TokenStar || t1.Kind == token.TokenArrow || t1.Kind == token.TokenLt || t1.Kind == token.TokenDot {
			return true
		}
		if t1.Kind == token.TokenIdent && t1.Line == p.peek().Line {
			return true
		}
		raw := p.peek().Slice(p.src)
		if len(raw) > 0 && raw[0] >= 'a' && raw[0] <= 'z' {
			return true
		}
		return p.isDeclaredOrBuiltinType(raw)
	}
	return false
}

func (p *Parser) isDeclaredOrBuiltinType(raw []byte) bool {
	switch string(raw) {
	case "Option", "Result", "List", "Array", "Seq", "Async", "Task", "Expr":
		return true
	}
	if !p.declaredTypesBuilt {
		p.declaredTypesBuilt = true
		p.declaredTypes = make(map[token.StringID]struct{}, 16)
		for i := 0; i+1 < len(p.tokens); i++ {
			if p.tokens[i].Kind == token.TokenType && p.tokens[i+1].Kind == token.TokenIdent {
				sid := p.internTok(p.tokens[i+1])
				p.declaredTypes[sid] = struct{}{}
			}
		}
	}
	sid, ok := p.Arena.Strings.Lookup(raw)
	if !ok {
		return false
	}
	_, found := p.declaredTypes[sid]
	return found
}

func (p *Parser) expectTypeGt() {
	tk := p.peek()
	if tk.Kind == token.TokenGt {
		p.advance()
		return
	}
	if tk.Kind == token.TokenComposeRight {
		p.tokens[p.pos].Kind = token.TokenGt
		p.tokens[p.pos].Start++
		p.tokens[p.pos].Col++
		return
	}
	if tk.Kind == token.TokenRAttr {
		p.tokens[p.pos].Kind = token.TokenRBrack
		p.tokens[p.pos].Start++
		p.tokens[p.pos].Col++
		return
	}
	p.expect(token.TokenGt)
}

func (p *Parser) expectMeasureGt() {
	tk := p.peek()
	if tk.Kind == token.TokenGt {
		p.advance()
		return
	}
	if tk.Kind == token.TokenRAttr {
		p.tokens[p.pos].Kind = token.TokenRBrack
		p.tokens[p.pos].Start++
		p.tokens[p.pos].Col++
		return
	}
	p.expect(token.TokenGt)
}

func (p *Parser) parseTypeExpr() ast.NodeID {
	lhs := p.parseAtomicType()
	// Tuple type: `T1 * T2`
	if p.peek().Kind == token.TokenStar {
		mark := len(p.scratch)
		p.scratch = append(p.scratch, uint32(lhs))
		for p.match(token.TokenStar) {
			p.scratch = append(p.scratch, uint32(p.parseAtomicType()))
		}
		start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		lhs = p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeTuple,
			TokenIdx: ast.NoToken,
			Left:     start,
			Right:    count,
		})
	}
	// Function arrow type: `T1 -> T2`
	if p.match(token.TokenArrow) {
		arrowTokIdx := p.prevTokIdx()
		rhs := p.parseTypeExpr()
		lhs = p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeArrow,
			TokenIdx: arrowTokIdx,
			Left:     uint32(lhs),
			Right:    uint32(rhs),
		})
	}
	return lhs
}

func (p *Parser) parseAtomicType() ast.NodeID {
	startLine := p.peek().Line
	var base ast.NodeID
	if p.match(token.TokenApostrophe) {
		tvTokIdx := p.prevTokIdx()
		tvTok := p.expect(token.TokenIdent)
		sid := p.internTypeVar(tvTok)
		base = p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeIdent,
			TokenIdx: tvTokIdx,
			Data:     uint64(sid),
		})
	} else if p.match(token.TokenLParen) {
		base = p.parseTypeExpr()
		p.expect(token.TokenRParen)
	} else {
		baseTokIdx := p.curTokIdx()
		var tk token.Token
		if p.peek().Kind == token.TokenLazy {
			tk = p.advance()
		} else {
			tk = p.expect(token.TokenIdent)
		}
		rawName := tk.Slice(p.src)
		sid := p.internQualifiedFrom(tk)
		base = p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeIdent,
			TokenIdx: baseTokIdx,
			Data:     uint64(sid),
		})
		// Check for generic or unit-of-measure application: `float<kg>` or `Result<'a, string>`
		if p.peek().Kind == token.TokenLt {
			if (string(rawName) == "float" || string(rawName) == "int") && p.looksLikeMeasureSuffix(true) {
				p.advance()
				unitOrArg := p.parseMeasureUnitExpr()
				p.expectTypeGt()
				base = p.Arena.Add(ast.Node{
					Kind:     ast.KindTypeApp,
					TokenIdx: baseTokIdx,
					Left:     uint32(base),
					Right:    uint32(unitOrArg),
					Data:     uint64(sid),
				})
			} else {
				p.advance()
				firstArg := p.parseTypeExpr()
				argNode := firstArg
				if p.match(token.TokenComma) {
					mark := len(p.scratch)
					p.scratch = append(p.scratch, uint32(firstArg))
					for !p.isEOF() && p.peek().Kind != token.TokenGt && p.peek().Kind != token.TokenComposeRight {
						p.scratch = append(p.scratch, uint32(p.parseTypeExpr()))
						if !p.match(token.TokenComma) {
							break
						}
					}
					start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
					p.scratch = p.scratch[:mark]
					argNode = p.Arena.Add(ast.Node{
						Kind:     ast.KindBlock,
						TokenIdx: ast.NoToken,
						Left:     start,
						Right:    count,
					})
				}
				p.expectTypeGt()
				base = p.Arena.Add(ast.Node{
					Kind:     ast.KindTypeApp,
					TokenIdx: baseTokIdx,
					Left:     uint32(base),
					Right:    uint32(argNode),
					Data:     uint64(sid),
				})
			}
		}
	}
	// Postfix type constructors on the same line: e.g. `int list`, `'a option`, `int lazy`, `A list`
	for (p.peek().Kind == token.TokenIdent || p.peek().Kind == token.TokenLazy) && p.peek().Line == startLine {
		ctorTokIdx := p.curTokIdx()
		ctorTok := p.advance()
		ctorSID := p.internTok(ctorTok)
		ctorNode := p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeIdent,
			TokenIdx: ctorTokIdx,
			Data:     uint64(ctorSID),
		})
		base = p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeApp,
			TokenIdx: ctorTokIdx,
			Left:     uint32(ctorNode),
			Right:    uint32(base),
			Data:     uint64(ctorSID),
		})
	}
	return base
}

func (p *Parser) parseMeasureUnitExpr() ast.NodeID {
	lhs := p.parseMeasureAtom()
	for {
		tk := p.peek()
		if tk.Kind == token.TokenStar || tk.Kind == token.TokenSlash {
			opTokIdx := p.curTokIdx()
			op := p.advance()
			rhs := p.parseMeasureAtom()
			lhs = p.Arena.Add(ast.Node{
				Kind:     ast.KindMeasureUnit,
				Op:       uint16(op.Kind),
				TokenIdx: opTokIdx,
				Left:     uint32(lhs),
				Right:    uint32(rhs),
			})
			continue
		}
		break
	}
	return lhs
}

func (p *Parser) parseMeasureAtom() ast.NodeID {
	atomTokIdx := p.curTokIdx()
	tk := p.peek()
	var atom ast.NodeID
	if p.match(token.TokenLParen) {
		atom = p.parseMeasureUnitExpr()
		p.expect(token.TokenRParen)
	} else if tk.Kind == token.TokenApostrophe {
		p.advance()
		tvTok := p.expect(token.TokenIdent)
		sid := p.internTypeVar(tvTok)
		atom = p.Arena.Add(ast.Node{
			Kind:     ast.KindMeasureUnit,
			TokenIdx: atomTokIdx,
			Data:     uint64(sid),
		})
	} else if tk.Kind == token.TokenInt {
		p.advance()
		val := p.parseIntTok(tk)
		atom = p.Arena.Add(ast.Node{
			Kind:     ast.KindInt,
			TokenIdx: atomTokIdx,
			Data:     uint64(val),
		})
	} else {
		idTok := p.expect(token.TokenIdent)
		sid := p.internTok(idTok)
		atom = p.Arena.Add(ast.Node{
			Kind:     ast.KindMeasureUnit,
			TokenIdx: atomTokIdx,
			Data:     uint64(sid),
		})
	}
	if p.match(token.TokenCaret) {
		caretTokIdx := p.prevTokIdx()
		neg := p.match(token.TokenMinus)
		expTokIdx := p.curTokIdx()
		expTok := p.expect(token.TokenInt)
		expVal := p.parseIntTok(expTok)
		if neg {
			expVal = -expVal
		}
		expNode := p.Arena.Add(ast.Node{
			Kind:     ast.KindInt,
			TokenIdx: expTokIdx,
			Data:     uint64(expVal),
		})
		atom = p.Arena.Add(ast.Node{
			Kind:     ast.KindMeasureUnit,
			Op:       uint16(token.TokenCaret),
			TokenIdx: caretTokIdx,
			Left:     uint32(atom),
			Right:    uint32(expNode),
		})
	}
	return atom
}

func (p *Parser) looksLikeMeasureSuffix(allowSplitGt bool) bool {
	// Look ahead from `<` for matching `>` (or `>>` in nested generic types, or `>]` at list end)
	// on the same line containing only valid measure tokens.
	if p.peek().Kind != token.TokenLt {
		return false
	}
	line := p.peek().Line
	parenDepth := 0
	prevKind := token.TokenLt
	for i := 1; i <= 64; i++ {
		tk := p.peekAt(i)
		if tk.Kind == token.TokenEOF || tk.Line != line {
			return false
		}
		if tk.Kind == token.TokenGt || tk.Kind == token.TokenRAttr || (allowSplitGt && tk.Kind == token.TokenComposeRight) {
			return i > 1 && parenDepth == 0
		}
		switch tk.Kind {
		case token.TokenIdent, token.TokenInt, token.TokenStar, token.TokenSlash, token.TokenCaret, token.TokenApostrophe:
			prevKind = tk.Kind
		case token.TokenMinus:
			// Only allow unary minus directly after `^` (e.g. `s^-2`) so comparisons like `1 < x - y` aren't misparsed.
			if prevKind != token.TokenCaret {
				return false
			}
			prevKind = tk.Kind
		case token.TokenLParen:
			parenDepth++
			prevKind = tk.Kind
		case token.TokenRParen:
			if parenDepth == 0 {
				return false
			}
			parenDepth--
			prevKind = tk.Kind
		default:
			return false
		}
	}
	return false
}

func (p *Parser) parseParenOrTuple() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenLParen)
	if p.match(token.TokenRParen) {
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindUnit,
			TokenIdx: tokIdx,
		})
	}
	savedBase := p.placeholderBase
	savedBare := p.barePlaceholder
	p.placeholderBase = len(p.placeholderParams)
	p.barePlaceholder = ast.NoNode
	first := p.parseExpr(0)
	if p.match(token.TokenColon) {
		tyNode := p.parseTypeExpr()
		p.expect(token.TokenRParen)
		p.placeholderParams = p.placeholderParams[:p.placeholderBase]
		p.placeholderBase = savedBase
		p.barePlaceholder = savedBare
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindTypeAnnot,
			TokenIdx: tokIdx,
			Left:     uint32(first),
			Right:    uint32(tyNode),
		})
	}
	if p.match(token.TokenComma) {
		mark := len(p.scratch)
		p.scratch = append(p.scratch, uint32(first))
		for !p.isEOF() && p.peek().Kind != token.TokenRParen {
			p.scratch = append(p.scratch, uint32(p.parseExpr(0)))
			if !p.match(token.TokenComma) {
				break
			}
		}
		p.expect(token.TokenRParen)
		start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
		p.scratch = p.scratch[:mark]
		p.placeholderParams = p.placeholderParams[:p.placeholderBase]
		p.placeholderBase = savedBase
		p.barePlaceholder = savedBare
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindTuple,
			TokenIdx: tokIdx,
			Left:     start,
			Right:    count,
		})
	}
	p.expect(token.TokenRParen)
	p.placeholderParams = p.placeholderParams[:p.placeholderBase]
	p.placeholderBase = savedBase
	p.barePlaceholder = savedBare
	return first
}

func (p *Parser) parseListLiteral() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenLBrack)
	mark := len(p.scratch)
	p.skipSeparators()
	for !p.isEOF() && p.peek().Kind != token.TokenRBrack {
		expr := p.parseExpr(0)
		p.scratch = append(p.scratch, uint32(expr))
		if !p.match(token.TokenSemicolon) && !p.match(token.TokenSemi) && !p.match(token.TokenComma) {
			break
		}
		p.skipSeparators()
	}
	p.expect(token.TokenRBrack)
	start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
	p.scratch = p.scratch[:mark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindList,
		TokenIdx: tokIdx,
		Left:     start,
		Right:    count,
	})
}

func (p *Parser) parseArrayLiteral() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenLArray)
	mark := len(p.scratch)
	p.skipSeparators()
	for !p.isEOF() && p.peek().Kind != token.TokenRArray {
		expr := p.parseExpr(0)
		p.scratch = append(p.scratch, uint32(expr))
		if !p.match(token.TokenSemicolon) && !p.match(token.TokenSemi) && !p.match(token.TokenComma) {
			break
		}
		p.skipSeparators()
	}
	p.expect(token.TokenRArray)
	start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
	p.scratch = p.scratch[:mark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindArray,
		TokenIdx: tokIdx,
		Left:     start,
		Right:    count,
	})
}

func (p *Parser) parseBraceRecordOrObjExpr() ast.NodeID {
	tokIdx := p.curTokIdx()
	p.expect(token.TokenLBrace)
	braceIndented := p.match(token.TokenIndent)
	p.skipSeparators()

	// Object expression: `{ new IPrintable with member _.Print() = ... }`
	if p.match(token.TokenNew) {
		ifaceTok := p.expect(token.TokenIdent)
		ifaceID := p.internQualifiedFrom(ifaceTok)
		if !p.match(token.TokenUnit) && p.match(token.TokenLParen) {
			for !p.isEOF() && p.peek().Kind != token.TokenRParen {
				_ = p.parseExpr(0)
				if !p.match(token.TokenComma) {
					break
				}
			}
			p.expect(token.TokenRParen)
		}
		p.skipSeparators()
		p.match(token.TokenWith)
		members := p.parseMemberListUntilBrace()
		p.skipSeparators()
		if braceIndented {
			p.match(token.TokenDedent)
		}
		p.skipSeparators()
		p.expect(token.TokenRBrace)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindObjExpr,
			TokenIdx: tokIdx,
			Left:     uint32(members),
			Data:     uint64(ifaceID),
		})
	}

	// Record literal: `{ Name = "Alice"; Age = 30 }`, `{ x; y }`, or `{ r with Age = 31; x }`
	var baseExpr ast.NodeID
	p.skipSeparators()
	if p.looksLikeRecordUpdateBase() {
		baseExpr = p.parseExpr(0)
		p.expect(token.TokenWith)
		if !braceIndented {
			braceIndented = p.match(token.TokenIndent)
		}
	}
	mark := len(p.scratch)
	for !p.isEOF() && p.peek().Kind != token.TokenRBrace {
		p.skipSeparators()
		if braceIndented && p.peek().Kind == token.TokenDedent {
			p.advance()
			braceIndented = false
			continue
		}
		if p.peek().Kind == token.TokenRBrace {
			break
		}
		fieldTokIdx := p.curTokIdx()
		fTok := p.expect(token.TokenIdent)
		fID := p.internTok(fTok)
		var val ast.NodeID
		if p.match(token.TokenAssign) {
			val = p.parseExpr(0)
		} else {
			// Record field punning: `{ x; y }` desugars to `{ x = x; y = y }`.
			val = p.Arena.Add(ast.Node{
				Kind:     ast.KindIdent,
				TokenIdx: fieldTokIdx,
				Data:     uint64(fID),
			})
		}
		p.scratch = append(p.scratch, uint32(p.Arena.Add(ast.Node{
			Kind:     ast.KindRecordField,
			TokenIdx: fieldTokIdx,
			Left:     uint32(val),
			Data:     uint64(fID),
		})))
		p.skipSeparators()
	}
	if braceIndented {
		p.match(token.TokenDedent)
	}
	p.expect(token.TokenRBrace)
	start, count := p.Arena.AddExtraRaw(p.scratch[mark:])
	p.scratch = p.scratch[:mark]
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindRecordLit,
		TokenIdx: tokIdx,
		Left:     start,
		Right:    count,
		Data:     uint64(baseExpr),
	})
}

// looksLikeRecordUpdateBase scans forward from the current token inside `{ ... }`
// to distinguish record copy-and-update (`{ baseExpr with field = ... }`) from
// record literals with explicit assignments (`{ a = 1 }`) or punned fields (`{ x; y }`).
func (p *Parser) looksLikeRecordUpdateBase() bool {
	k := p.peek().Kind
	if k == token.TokenRBrace || k == token.TokenDedent || k == token.TokenEOF {
		return false
	}
	depth := 0
	for off := 0; ; off++ {
		tk := p.peekAt(off)
		switch tk.Kind {
		case token.TokenEOF:
			return false
		case token.TokenLParen, token.TokenLBrack, token.TokenLArray, token.TokenLBrace:
			depth++
		case token.TokenRParen, token.TokenRBrack, token.TokenRArray:
			if depth > 0 {
				depth--
			}
		case token.TokenRBrace:
			if depth == 0 {
				return false
			}
			depth--
		case token.TokenWith:
			if depth == 0 {
				return true
			}
		case token.TokenAssign, token.TokenSemicolon:
			if depth == 0 {
				return false
			}
		case token.TokenSemi:
			if depth == 0 {
				// Allow newline before `with`, otherwise multiline punned fields.
				if p.peekAt(off+1).Kind != token.TokenWith {
					return false
				}
			}
		}
	}
}

func (p *Parser) parseOptionLiteral() ast.NodeID {
	tokIdx := p.curTokIdx()
	tk := p.advance()
	if tk.Kind == token.TokenNone {
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindOption,
			TokenIdx: tokIdx,
			Data:     0,
		})
	}
	if !p.canStartApplicationArg(p.peek().Kind) {
		sid := p.internTok(tk)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		})
	}
	payload := p.parseExpr(precApply)
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindOption,
		TokenIdx: tokIdx,
		Left:     uint32(payload),
		Data:     1,
	})
}

func (p *Parser) parseResultLiteral() ast.NodeID {
	tokIdx := p.curTokIdx()
	tk := p.advance()
	if !p.canStartApplicationArg(p.peek().Kind) {
		sid := p.internTok(tk)
		return p.Arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: tokIdx,
			Data:     uint64(sid),
		})
	}
	var tag uint64
	if tk.Kind == token.TokenOk {
		tag = 1
	}
	payload := p.parseExpr(precApply)
	return p.Arena.Add(ast.Node{
		Kind:     ast.KindResult,
		TokenIdx: tokIdx,
		Left:     uint32(payload),
		Data:     tag,
	})
}
