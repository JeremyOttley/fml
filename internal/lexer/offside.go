package lexer

import "fml/internal/token"

const (
	tfOpenDelim   uint8 = 1 << 0
	tfCloseDelim  uint8 = 1 << 1
	tfInterpOpen  uint8 = 1 << 2
	tfInterpClose uint8 = 1 << 3
	tfBlockOpener uint8 = 1 << 4
	tfContPrev    uint8 = 1 << 5
	tfContStart   uint8 = 1 << 6
)

var tokFlags [256]uint8

func init() {
	// Open delimiters
	for _, k := range []token.TokenKind{
		token.TokenLParen, token.TokenLBrack, token.TokenLArray, token.TokenLBrace,
		token.TokenLAttr, token.TokenLQuote, token.TokenLActive,
	} {
		tokFlags[k] |= tfOpenDelim | tfInterpOpen
	}
	tokFlags[token.TokenInterpStart] |= tfOpenDelim

	// Close delimiters
	for _, k := range []token.TokenKind{
		token.TokenRParen, token.TokenRBrack, token.TokenRArray, token.TokenRBrace,
		token.TokenRAttr, token.TokenRQuote, token.TokenRActive,
	} {
		tokFlags[k] |= tfCloseDelim | tfInterpClose
	}
	tokFlags[token.TokenInterpEnd] |= tfCloseDelim

	// Block openers
	for _, k := range []token.TokenKind{
		token.TokenAssign, token.TokenArrow, token.TokenDo, token.TokenThen,
		token.TokenElse, token.TokenWith, token.TokenTry, token.TokenFinally,
		token.TokenLBrace, token.TokenModule, token.TokenStruct, token.TokenSig,
	} {
		tokFlags[k] |= tfBlockOpener
	}

	// Continuation previous tokens
	for _, k := range []token.TokenKind{
		token.TokenAssign, token.TokenArrow, token.TokenPipeRight, token.TokenPipeLeft,
		token.TokenComposeRight, token.TokenComposeLeft, token.TokenPlus, token.TokenMinus,
		token.TokenStar, token.TokenSlash, token.TokenAndAnd, token.TokenOrOr,
		token.TokenComma, token.TokenSemicolon, token.TokenSemi, token.TokenIndent,
		token.TokenIn, token.TokenThen, token.TokenElse, token.TokenWith,
		token.TokenDo, token.TokenLet, token.TokenMatch, token.TokenIf, token.TokenLBrace,
	} {
		tokFlags[k] |= tfContPrev
	}

	// Continuation starting tokens (matches original startsWithContinuation exactly,
	// including TokenDoBang and excluding TokenRAttr/TokenRQuote).
	for _, k := range []token.TokenKind{
		token.TokenPipe, token.TokenPipeRight, token.TokenRArray, token.TokenRActive, token.TokenOrOr,
		token.TokenRBrace, token.TokenRParen, token.TokenRBrack,
		token.TokenPipeLeft, token.TokenComposeLeft, token.TokenComposeRight, token.TokenArrow,
		token.TokenIn, token.TokenThen, token.TokenElse, token.TokenElif,
		token.TokenWith, token.TokenFinally, token.TokenEnd, token.TokenAnd,
		token.TokenDo, token.TokenDoBang, token.TokenTo, token.TokenDownto,
	} {
		tokFlags[k] |= tfContStart
	}
}

// handleOffsideNewlineAt processes column alignment after a newline using the
// pre-scan token start coordinates and already-classified nextKind.
func (l *Lexer) handleOffsideNewlineAt(startPos int, startLine, startCol uint16, nextKind token.TokenKind) {
	prev := l.lastKind
	if prev == token.TokenEOF {
		return
	}

	currentIndent := uint16(1)
	if l.indentDepth > 0 {
		currentIndent = l.indentStack[l.indentDepth-1]
	}

	prevFlags := tokFlags[prev]
	if (prevFlags&tfBlockOpener) != 0 && startCol > currentIndent {
		if l.indentDepth < len(l.indentStack) {
			l.indentStack[l.indentDepth] = startCol
			l.indentDepth++
			l.Tokens = append(l.Tokens, token.Token{
				Kind:  token.TokenIndent,
				Line:  startLine,
				Col:   startCol,
				Start: uint32(startPos),
				End:   uint32(startPos),
			})
		}
		return
	}

	// Pop dedents when indentation retreats to an outer column
	for l.indentDepth > 0 && startCol < l.indentStack[l.indentDepth-1] {
		l.indentDepth--
		l.Tokens = append(l.Tokens, token.Token{
			Kind:  token.TokenDedent,
			Line:  startLine,
			Col:   startCol,
			Start: uint32(startPos),
			End:   uint32(startPos),
		})
	}

	// Emit synthetic TokenSemi when aligned at the active block column
	// (or top-level column 1) and neither previous nor next token is a continuation
	activeCol := uint16(1)
	if l.indentDepth > 0 {
		activeCol = l.indentStack[l.indentDepth-1]
	}
	if startCol == activeCol && (prevFlags&tfContPrev) == 0 && (tokFlags[nextKind]&tfContStart) == 0 {
		l.Tokens = append(l.Tokens, token.Token{
			Kind:  token.TokenSemi,
			Line:  startLine,
			Col:   startCol,
			Start: uint32(startPos),
			End:   uint32(startPos),
		})
	}
}

func (l *Lexer) flushOffsideAtEOF() {
	for l.indentDepth > 0 {
		l.indentDepth--
		l.Tokens = append(l.Tokens, token.Token{
			Kind:  token.TokenDedent,
			Line:  l.line,
			Col:   l.col,
			Start: uint32(l.pos),
			End:   uint32(l.pos),
		})
	}
}

func (l *Lexer) updateBracketDepth(k token.TokenKind) {
	flags := tokFlags[k]
	if (flags & tfOpenDelim) != 0 {
		if l.delimDepth < len(l.delimStack) {
			l.delimStack[l.delimDepth] = uint8(l.indentDepth)
			l.delimDepth++
		}
		return
	}
	if (flags & tfCloseDelim) != 0 {
		if l.delimDepth > 0 {
			l.delimDepth--
			targetDepth := int(l.delimStack[l.delimDepth])
			for l.indentDepth > targetDepth {
				l.indentDepth--
				l.Tokens = append(l.Tokens, token.Token{
					Kind:  token.TokenDedent,
					Line:  l.line,
					Col:   l.col,
					Start: uint32(l.pos),
					End:   uint32(l.pos),
				})
			}
		}
	}
}
