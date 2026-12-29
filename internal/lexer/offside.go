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
		token.TokenLazy, token.TokenLBrace, token.TokenModule, token.TokenStruct, token.TokenSig,
	} {
		tokFlags[k] |= tfBlockOpener
	}

	// Continuation previous tokens (note: TokenGt is excluded because '>' also
	// closes unit-of-measure suffixes like 5.0<kg> and generic types like Option<int>).
	for _, k := range []token.TokenKind{
		token.TokenAssign, token.TokenMutate, token.TokenArrow, token.TokenPipeRight, token.TokenPipeLeft,
		token.TokenComposeRight, token.TokenComposeLeft, token.TokenCons, token.TokenAppend, token.TokenRange,
		token.TokenPlus, token.TokenMinus, token.TokenStar, token.TokenSlash, token.TokenPercent, token.TokenCaret,
		token.TokenEq, token.TokenNeq, token.TokenLt, token.TokenLe, token.TokenGe,
		token.TokenAndAnd, token.TokenOrOr,
		token.TokenComma, token.TokenSemicolon, token.TokenSemi, token.TokenIndent,
		token.TokenIn, token.TokenThen, token.TokenElse, token.TokenElif, token.TokenWith,
		token.TokenTry, token.TokenFinally, token.TokenWhen, token.TokenWhile, token.TokenFor,
		token.TokenDo, token.TokenLet, token.TokenMatch, token.TokenIf, token.TokenLazy, token.TokenLBrace,
	} {
		tokFlags[k] |= tfContPrev
	}

	// Continuation starting tokens (matches original startsWithContinuation plus binary
	// continuation operators, including TokenDoBang and excluding TokenRAttr/TokenRQuote).
	for _, k := range []token.TokenKind{
		token.TokenPipe, token.TokenPipeRight, token.TokenRArray, token.TokenRActive, token.TokenOrOr,
		token.TokenRBrace, token.TokenRParen, token.TokenRBrack,
		token.TokenPipeLeft, token.TokenComposeLeft, token.TokenComposeRight, token.TokenArrow,
		token.TokenCons, token.TokenAppend, token.TokenPercent, token.TokenCaret, token.TokenMutate,
		token.TokenEq, token.TokenNeq, token.TokenLt, token.TokenLe, token.TokenGt, token.TokenGe,
		token.TokenAndAnd, token.TokenWhen,
		token.TokenIn, token.TokenThen, token.TokenElse, token.TokenElif,
		token.TokenWith, token.TokenFinally, token.TokenEnd, token.TokenAnd,
		token.TokenDo, token.TokenDoBang, token.TokenTo, token.TokenDownto,
	} {
		tokFlags[k] |= tfContStart
	}
}

// handleOffsideNewlineAt processes column alignment after a newline using the
// pre-scan token start coordinates and already-classified nextKind.
func (l *Lexer) handleOffsideNewlineAt(startPos int, startLine, startCol uint32, nextKind token.TokenKind) {
	prev := l.lastKind
	if prev == token.TokenEOF {
		return
	}

	currentIndent := uint32(1)
	if n := len(l.indentStack); n > 0 {
		currentIndent = l.indentStack[n-1]
	}

	prevFlags := tokFlags[prev]
	if (prevFlags&tfBlockOpener) != 0 && startCol > currentIndent {
		l.indentStack = append(l.indentStack, startCol)
		l.Tokens = append(l.Tokens, makeTok(token.TokenIndent, startLine, startCol, startPos, startPos))
		return
	}

	// Pop dedents when indentation retreats to an outer column
	for len(l.indentStack) > 0 && startCol < l.indentStack[len(l.indentStack)-1] {
		l.indentStack = l.indentStack[:len(l.indentStack)-1]
		l.Tokens = append(l.Tokens, makeTok(token.TokenDedent, startLine, startCol, startPos, startPos))
	}

	// Emit synthetic TokenSemi when aligned at the active block column
	// (or top-level column 1) and neither previous nor next token is a continuation
	activeCol := uint32(1)
	if n := len(l.indentStack); n > 0 {
		activeCol = l.indentStack[n-1]
	}
	if startCol == activeCol && (prevFlags&tfContPrev) == 0 && (tokFlags[nextKind]&tfContStart) == 0 {
		l.Tokens = append(l.Tokens, makeTok(token.TokenSemi, startLine, startCol, startPos, startPos))
	}
}

func (l *Lexer) flushOffsideAtEOF() {
	for len(l.indentStack) > 0 {
		l.indentStack = l.indentStack[:len(l.indentStack)-1]
		l.Tokens = append(l.Tokens, makeTok(token.TokenDedent, l.line, l.col, l.pos, l.pos))
	}
}

func (l *Lexer) updateBracketDepth(k token.TokenKind) {
	flags := tokFlags[k]
	if (flags & tfOpenDelim) != 0 {
		l.delimStack = append(l.delimStack, len(l.indentStack))
		return
	}
	if (flags & tfCloseDelim) != 0 {
		if n := len(l.delimStack); n > 0 {
			targetDepth := l.delimStack[n-1]
			l.delimStack = l.delimStack[:n-1]
			for len(l.indentStack) > targetDepth {
				l.indentStack = l.indentStack[:len(l.indentStack)-1]
				l.Tokens = append(l.Tokens, makeTok(token.TokenDedent, l.line, l.col, l.pos, l.pos))
			}
		}
	}
}
