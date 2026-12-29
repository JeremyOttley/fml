// Package lexer implements a zero-allocation byte-slice state machine and
// F# off-side indentation tracker for FML.
// The lexer reads a []byte slice and records start and end byte offsets
// instead of allocating strings for each identifier.
package lexer

import (
	"math"
	"unicode/utf8"

	"fml/internal/token"
)

const (
	clsIdentStart uint8 = 1 << 0
	clsIdentCont  uint8 = 1 << 1
	clsDigit      uint8 = 1 << 2
)

var charClass [256]uint8

func init() {
	for c := 'a'; c <= 'z'; c++ {
		charClass[c] = clsIdentStart | clsIdentCont
	}
	for c := 'A'; c <= 'Z'; c++ {
		charClass[c] = clsIdentStart | clsIdentCont
	}
	charClass['_'] = clsIdentStart | clsIdentCont
	for c := '0'; c <= '9'; c++ {
		charClass[c] = clsDigit | clsIdentCont
	}
}

// Lexer scans a raw []byte source buffer into a flat slice of token.Token.
// It walks forward through contiguous bytes and writes 16-byte structs into
// a slice without regular expressions, heap strings, or channels.
type Lexer struct {
	src           []byte
	pos           int
	Tokens        []token.Token
	indentBuf     [64]uint32
	delimBuf      [64]int
	interpBuf     [16]uint16
	indentStack   []uint32
	delimStack    []int
	interpStack   []uint16
	line          uint32
	col           uint32
	enableOffside bool
	lastKind      token.TokenKind
}

// New creates a Lexer over src using an optional pre-allocated token buffer.
func New(src []byte, buf []token.Token) *Lexer {
	if buf == nil {
		buf = make([]token.Token, 0, len(src)/4+16)
	} else {
		buf = buf[:0]
	}
	l := &Lexer{
		src:           src,
		pos:           0,
		line:          1,
		col:           1,
		Tokens:        buf,
		enableOffside: true,
		lastKind:      token.TokenEOF,
	}
	l.indentStack = l.indentBuf[:0]
	l.delimStack = l.delimBuf[:0]
	l.interpStack = l.interpBuf[:0]
	return l
}

// Reset re-initializes the Lexer on src, reusing the existing token slice capacity.
func (l *Lexer) Reset(src []byte, enableOffside bool) {
	l.src = src
	l.pos = 0
	l.line = 1
	l.col = 1
	l.Tokens = l.Tokens[:0]
	l.indentStack = l.indentBuf[:0]
	l.delimStack = l.delimBuf[:0]
	l.interpStack = l.interpBuf[:0]
	l.enableOffside = enableOffside
	l.lastKind = token.TokenEOF
}

// ScanRaw tokenizes src without synthetic off-side indentation tokens.
func (l *Lexer) ScanRaw() []token.Token {
	l.enableOffside = false
	return l.scanLoop()
}

// ScanAll tokenizes src with F# off-side rule indentation tracking enabled.
func (l *Lexer) ScanAll() []token.Token {
	l.enableOffside = true
	return l.scanLoop()
}

func (l *Lexer) scanLoop() []token.Token {
	src := l.src
	n := len(src)
	for l.pos < n {
		crossedNewline := l.skipWhitespaceAndComments()
		if l.pos >= n {
			break
		}

		startPos := l.pos
		startLine := l.line
		startCol := l.col
		ch := src[startPos]

		// Interpolated string closing brace or format specifier at depth 0
		if len(l.interpStack) > 0 && l.interpStack[len(l.interpStack)-1] == 0 {
			if ch == '}' {
				if l.enableOffside && crossedNewline {
					l.handleOffsideNewlineAt(startPos, startLine, startCol, token.TokenRBrace)
				}
				l.pos++
				l.col++
				l.scanInterpChunk(startLine, startCol, false)
				continue
			}
			if ch == ':' && (l.pos+1 >= n || (src[l.pos+1] != ':' && src[l.pos+1] != '?')) {
				if l.enableOffside && crossedNewline {
					l.handleOffsideNewlineAt(startPos, startLine, startCol, token.TokenInterpFmt)
				}
				l.pos++
				l.col++
				fmtStart := l.pos
				for l.pos < n && src[l.pos] != '}' && src[l.pos] != '\n' {
					l.pos++
					l.col++
				}
				if l.pos >= n || src[l.pos] != '}' {
					l.emitToken(makeTok(token.TokenIllegal, startLine, startCol, startPos, l.pos))
					continue
				}
				l.emitToken(makeTok(token.TokenInterpFmt, startLine, startCol, fmtStart, l.pos))
				endLine, endCol := l.line, l.col
				l.pos++
				l.col++
				l.scanInterpChunk(endLine, endCol, false)
				continue
			}
		}

		// Interpolated string literal ($"...")
		if ch == '$' && startPos+1 < n && src[startPos+1] == '"' {
			if l.enableOffside && crossedNewline {
				l.handleOffsideNewlineAt(startPos, startLine, startCol, token.TokenInterpStart)
			}
			l.pos += 2
			l.col += 2
			l.scanInterpChunk(startLine, startCol, true)
			continue
		}

		var tok token.Token
		cc := charClass[ch]
		if (cc & clsIdentStart) != 0 {
			tok = l.scanIdentOrKeyword(startPos, startLine, startCol)
		} else if (cc & clsDigit) != 0 {
			tok = l.scanNumber(startPos, startLine, startCol)
		} else if ch == '"' {
			tok = l.scanString(startPos, startLine, startCol)
		} else if ch == '@' && startPos+1 < n && src[startPos+1] == '"' {
			tok = l.scanVerbatimString(startPos, startLine, startCol)
		} else if ch == '\'' && l.looksLikeCharLiteral(startPos) {
			tok = l.scanCharLiteral(startPos, startLine, startCol)
		} else {
			tok = l.scanOperatorOrDelim(startPos, startLine, startCol)
		}

		if l.enableOffside && crossedNewline {
			l.handleOffsideNewlineAt(startPos, startLine, startCol, tok.Kind)
		}
		l.emitToken(tok)
	}

	if l.enableOffside {
		l.flushOffsideAtEOF()
	}

	l.Tokens = append(l.Tokens, makeTok(token.TokenEOF, l.line, l.col, l.pos, l.pos))
	return l.Tokens
}

func (l *Lexer) emitToken(tok token.Token) {
	if len(l.interpStack) > 0 {
		flags := tokFlags[tok.Kind]
		if (flags & tfInterpOpen) != 0 {
			l.interpStack[len(l.interpStack)-1]++
		} else if (flags & tfInterpClose) != 0 {
			if l.interpStack[len(l.interpStack)-1] > 0 {
				l.interpStack[len(l.interpStack)-1]--
			}
		}
	}
	if l.enableOffside {
		l.updateBracketDepth(tok.Kind)
	}
	l.Tokens = append(l.Tokens, tok)
	l.lastKind = tok.Kind
}

func (l *Lexer) skipWhitespaceAndComments() bool {
	crossedNewline := false
	src := l.src
	n := len(src)
	pos := l.pos
	line := l.line
	col := l.col
	for pos < n {
		ch := src[pos]
		if ch == ' ' {
			pos++
			col++
			continue
		}
		if ch == '\n' {
			pos++
			line++
			col = 1
			crossedNewline = true
			continue
		}
		if ch == '\t' {
			pos++
			col += 4
			continue
		}
		if ch == '\r' {
			pos++
			continue
		}
		// Line comment //
		if ch == '/' && pos+1 < n && src[pos+1] == '/' {
			pos += 2
			col += 2
			for pos < n && src[pos] != '\n' {
				pos++
				col++
			}
			continue
		}
		// Block comment (* ... *)
		if ch == '(' && pos+1 < n && src[pos+1] == '*' {
			commentStart := pos
			commentLine := line
			commentCol := col
			pos += 2
			col += 2
			depth := 1
			for pos < n && depth > 0 {
				c := src[pos]
				if c == '(' && pos+1 < n && src[pos+1] == '*' {
					depth++
					pos += 2
					col += 2
					continue
				}
				if c == '*' && pos+1 < n && src[pos+1] == ')' {
					depth--
					pos += 2
					col += 2
					continue
				}
				if c == '\n' {
					line++
					col = 1
					crossedNewline = true
				} else {
					col++
				}
				pos++
			}
			if depth > 0 {
				l.pos = pos
				l.line = line
				l.col = col
				l.emitToken(makeTok(token.TokenIllegal, commentLine, commentCol, commentStart, pos))
				return crossedNewline
			}
			continue
		}
		break
	}
	l.pos = pos
	l.line = line
	l.col = col
	return crossedNewline
}

func (l *Lexer) scanIdentOrKeyword(startPos int, startLine, startCol uint32) token.Token {
	src := l.src
	n := len(src)
	pos := startPos + 1
	for pos < n && (charClass[src[pos]]&clsIdentCont) != 0 {
		pos++
	}
	word := src[startPos:pos]

	// Check for monadic bang suffix (let!, do!, use!, return!, yield!)
	if pos < n && src[pos] == '!' {
		switch string(word) {
		case "let":
			pos++
			l.pos = pos
			l.col = startCol + uint32(pos-startPos)
			return makeTok(token.TokenLetBang, startLine, startCol, startPos, pos)
		case "do":
			pos++
			l.pos = pos
			l.col = startCol + uint32(pos-startPos)
			return makeTok(token.TokenDoBang, startLine, startCol, startPos, pos)
		case "use":
			pos++
			l.pos = pos
			l.col = startCol + uint32(pos-startPos)
			return makeTok(token.TokenUseBang, startLine, startCol, startPos, pos)
		case "return":
			pos++
			l.pos = pos
			l.col = startCol + uint32(pos-startPos)
			return makeTok(token.TokenReturnBang, startLine, startCol, startPos, pos)
		case "yield":
			pos++
			l.pos = pos
			l.col = startCol + uint32(pos-startPos)
			return makeTok(token.TokenYieldBang, startLine, startCol, startPos, pos)
		}
	}

	l.pos = pos
	l.col = startCol + uint32(pos-startPos)
	kind := classifyKeyword(word)
	return makeTok(kind, startLine, startCol, startPos, pos)
}

func isHexDigit(b byte) bool {
	return (b >= '0' && b <= '9') || (b >= 'a' && b <= 'f') || (b >= 'A' && b <= 'F')
}

func (l *Lexer) scanNumber(startPos int, startLine, startCol uint32) token.Token {
	src := l.src
	n := len(src)
	pos := startPos + 1
	kind := token.TokenInt

	// Base-prefixed integer literals: 0xFF, 0b1010, 0o755 (with optional '_' separators)
	if src[startPos] == '0' && pos < n {
		switch src[pos] {
		case 'x', 'X':
			if pos+1 < n && (isHexDigit(src[pos+1]) || src[pos+1] == '_') {
				pos++
				digits := 0
				for pos < n && (isHexDigit(src[pos]) || src[pos] == '_') {
					if src[pos] != '_' {
						digits++
					}
					pos++
				}
				l.pos = pos
				l.col = startCol + uint32(pos-startPos)
				if digits == 0 {
					return makeTok(token.TokenIllegal, startLine, startCol, startPos, pos)
				}
				return makeTok(token.TokenInt, startLine, startCol, startPos, pos)
			}
		case 'b', 'B':
			if pos+1 < n && (src[pos+1] == '0' || src[pos+1] == '1' || src[pos+1] == '_') {
				pos++
				digits := 0
				for pos < n && (src[pos] == '0' || src[pos] == '1' || src[pos] == '_') {
					if src[pos] != '_' {
						digits++
					}
					pos++
				}
				l.pos = pos
				l.col = startCol + uint32(pos-startPos)
				if digits == 0 {
					return makeTok(token.TokenIllegal, startLine, startCol, startPos, pos)
				}
				return makeTok(token.TokenInt, startLine, startCol, startPos, pos)
			}
		case 'o', 'O':
			if pos+1 < n && ((src[pos+1] >= '0' && src[pos+1] <= '7') || src[pos+1] == '_') {
				pos++
				digits := 0
				for pos < n && ((src[pos] >= '0' && src[pos] <= '7') || src[pos] == '_') {
					if src[pos] != '_' {
						digits++
					}
					pos++
				}
				l.pos = pos
				l.col = startCol + uint32(pos-startPos)
				if digits == 0 {
					return makeTok(token.TokenIllegal, startLine, startCol, startPos, pos)
				}
				return makeTok(token.TokenInt, startLine, startCol, startPos, pos)
			}
		}
	}

	for pos < n && ((charClass[src[pos]]&clsDigit) != 0 || src[pos] == '_') {
		pos++
	}
	// Check for a fractional part and make sure it is not the '..' range operator.
	if pos+1 < n && src[pos] == '.' && (charClass[src[pos+1]]&clsDigit) != 0 {
		kind = token.TokenFloat
		pos += 2
		for pos < n && ((charClass[src[pos]]&clsDigit) != 0 || src[pos] == '_') {
			pos++
		}
	}
	if pos < n && (src[pos] == 'e' || src[pos] == 'E') {
		expPos := pos + 1
		if expPos < n && (src[expPos] == '+' || src[expPos] == '-') {
			expPos++
		}
		if expPos < n && (charClass[src[expPos]]&clsDigit) != 0 {
			kind = token.TokenFloat
			pos = expPos + 1
			for pos < n && ((charClass[src[pos]]&clsDigit) != 0 || src[pos] == '_') {
				pos++
			}
		}
	}
	l.pos = pos
	l.col = startCol + uint32(pos-startPos)
	return makeTok(kind, startLine, startCol, startPos, pos)
}

func (l *Lexer) scanString(startPos int, startLine, startCol uint32) token.Token {
	src := l.src
	n := len(src)
	// Triple-quoted multiline raw string: """..."""
	if startPos+2 < n && src[startPos+1] == '"' && src[startPos+2] == '"' {
		pos := startPos + 3
		line := startLine
		col := startCol + 3
		closed := false
		for pos < n {
			if src[pos] == '"' && pos+2 < n && src[pos+1] == '"' && src[pos+2] == '"' {
				pos += 3
				col += 3
				closed = true
				break
			}
			if src[pos] == '\n' {
				line++
				col = 1
			} else {
				col++
			}
			pos++
		}
		l.pos = pos
		l.line = line
		l.col = col
		if !closed {
			return makeTok(token.TokenIllegal, startLine, startCol, startPos, pos)
		}
		return makeTok(token.TokenString, startLine, startCol, startPos, pos)
	}
	pos := startPos + 1 // skip opening '"'
	line := startLine
	col := startCol + 1
	closed := false
	for pos < n {
		ch := src[pos]
		if ch == '\\' && pos+1 < n {
			if src[pos+1] == '\n' {
				line++
				col = 1
			} else {
				col += 2
			}
			pos += 2
			continue
		}
		if ch == '"' {
			pos++
			col++
			closed = true
			break
		}
		if ch == '\n' {
			line++
			col = 1
		} else {
			col++
		}
		pos++
	}
	l.pos = pos
	l.line = line
	l.col = col
	if !closed {
		return makeTok(token.TokenIllegal, startLine, startCol, startPos, pos)
	}
	return makeTok(token.TokenString, startLine, startCol, startPos, pos)
}

func (l *Lexer) scanVerbatimString(startPos int, startLine, startCol uint32) token.Token {
	src := l.src
	n := len(src)
	pos := startPos + 2 // skip @"
	line := startLine
	col := startCol + 2
	closed := false
	for pos < n {
		ch := src[pos]
		if ch == '"' {
			if pos+1 < n && src[pos+1] == '"' {
				pos += 2
				col += 2
				continue
			}
			pos++
			col++
			closed = true
			break
		}
		if ch == '\n' {
			line++
			col = 1
		} else {
			col++
		}
		pos++
	}
	l.pos = pos
	l.line = line
	l.col = col
	if !closed {
		return makeTok(token.TokenIllegal, startLine, startCol, startPos, pos)
	}
	return makeTok(token.TokenString, startLine, startCol, startPos, pos)
}

func (l *Lexer) looksLikeCharLiteral(startPos int) bool {
	src := l.src
	n := len(src)
	if startPos+2 >= n {
		return false
	}
	if src[startPos+1] == '\\' {
		if startPos+3 < n && src[startPos+3] == '\'' {
			return true
		}
		if startPos+5 < n && src[startPos+2] == 'x' &&
			isHexDigit(src[startPos+3]) && isHexDigit(src[startPos+4]) &&
			src[startPos+5] == '\'' {
			return true
		}
		if startPos+7 < n && src[startPos+2] == 'u' &&
			isHexDigit(src[startPos+3]) && isHexDigit(src[startPos+4]) &&
			isHexDigit(src[startPos+5]) && isHexDigit(src[startPos+6]) &&
			src[startPos+7] == '\'' {
			return true
		}
		return false
	}
	if src[startPos+1] == '\'' || src[startPos+1] == '\n' || src[startPos+1] == '\r' {
		return false
	}
	_, size := utf8.DecodeRune(src[startPos+1:])
	return size > 0 && startPos+1+size < n && src[startPos+1+size] == '\''
}

func (l *Lexer) scanCharLiteral(startPos int, startLine, startCol uint32) token.Token {
	src := l.src
	n := len(src)
	pos := startPos + 1
	if src[pos] == '\\' {
		if pos+4 < n && src[pos+1] == 'x' && isHexDigit(src[pos+2]) && isHexDigit(src[pos+3]) && src[pos+4] == '\'' {
			pos += 5 // \xNN'
		} else if pos+6 < n && src[pos+1] == 'u' &&
			isHexDigit(src[pos+2]) && isHexDigit(src[pos+3]) &&
			isHexDigit(src[pos+4]) && isHexDigit(src[pos+5]) && src[pos+6] == '\'' {
			pos += 7 // \uNNNN'
		} else {
			pos += 3 // \c'
		}
	} else {
		_, size := utf8.DecodeRune(src[pos:])
		pos += size + 1
	}
	l.pos = pos
	l.col = startCol + uint32(pos-startPos)
	return makeTok(token.TokenString, startLine, startCol, startPos, pos)
}

func (l *Lexer) scanInterpChunk(startLine, startCol uint32, isStart bool) {
	src := l.src
	n := len(src)
	chunkStart := l.pos
	for l.pos < n {
		ch := src[l.pos]
		if ch == '\\' && l.pos+1 < n {
			if src[l.pos+1] == '\n' {
				l.line++
				l.col = 1
			} else {
				l.col += 2
			}
			l.pos += 2
			continue
		}
		if ch == '{' {
			if l.pos+1 < n && src[l.pos+1] == '{' {
				l.pos += 2
				l.col += 2
				continue
			}
			chunkEnd := l.pos
			l.pos++
			l.col++
			if isStart {
				l.interpStack = append(l.interpStack, 0)
				l.emitToken(makeTok(token.TokenInterpStart, startLine, startCol, chunkStart, chunkEnd))
			} else {
				if len(l.interpStack) > 0 {
					l.interpStack[len(l.interpStack)-1] = 0
				}
				l.emitToken(makeTok(token.TokenInterpMid, startLine, startCol, chunkStart, chunkEnd))
			}
			return
		}
		if ch == '}' {
			if l.pos+1 < n && src[l.pos+1] == '}' {
				l.pos += 2
				l.col += 2
				continue
			}
			l.pos++
			l.col++
			continue
		}
		if ch == '"' {
			chunkEnd := l.pos
			l.pos++
			l.col++
			if isStart {
				l.emitToken(makeTok(token.TokenInterpLiteral, startLine, startCol, chunkStart, chunkEnd))
			} else {
				if len(l.interpStack) > 0 {
					l.interpStack = l.interpStack[:len(l.interpStack)-1]
				}
				l.emitToken(makeTok(token.TokenInterpEnd, startLine, startCol, chunkStart, chunkEnd))
			}
			return
		}
		if ch == '\n' {
			l.line++
			l.col = 1
		} else {
			l.col++
		}
		l.pos++
	}
	// Unterminated interpolated string
	if !isStart && len(l.interpStack) > 0 {
		l.interpStack = l.interpStack[:len(l.interpStack)-1]
	}
	l.emitToken(makeTok(token.TokenIllegal, startLine, startCol, chunkStart, l.pos))
}

func (l *Lexer) scanOperatorOrDelim(startPos int, startLine, startCol uint32) token.Token {
	src := l.src
	n := len(src)
	ch := src[startPos]
	var next byte
	if startPos+1 < n {
		next = src[startPos+1]
	}

	count := 1
	var kind token.TokenKind
	switch ch {
	case '(':
		if next == ')' {
			count, kind = 2, token.TokenUnit
		} else if next == '|' {
			count, kind = 2, token.TokenLActive
		} else {
			kind = token.TokenLParen
		}
	case ')':
		kind = token.TokenRParen
	case '[':
		if next == '|' {
			count, kind = 2, token.TokenLArray
		} else if next == '<' {
			count, kind = 2, token.TokenLAttr
		} else {
			kind = token.TokenLBrack
		}
	case ']':
		kind = token.TokenRBrack
	case '{':
		kind = token.TokenLBrace
	case '}':
		kind = token.TokenRBrace
	case '|':
		switch next {
		case '>':
			count, kind = 2, token.TokenPipeRight
		case ']':
			count, kind = 2, token.TokenRArray
		case ')':
			count, kind = 2, token.TokenRActive
		case '|':
			count, kind = 2, token.TokenOrOr
		default:
			kind = token.TokenPipe
		}
	case '<':
		switch next {
		case '-':
			count, kind = 2, token.TokenMutate
		case '|':
			count, kind = 2, token.TokenPipeLeft
		case '<':
			count, kind = 2, token.TokenComposeLeft
		case '@':
			count, kind = 2, token.TokenLQuote
		case '=':
			count, kind = 2, token.TokenLe
		case '>':
			count, kind = 2, token.TokenNeq
		default:
			kind = token.TokenLt
		}
	case '>':
		switch next {
		case '>':
			count, kind = 2, token.TokenComposeRight
		case ']':
			count, kind = 2, token.TokenRAttr
		case '=':
			count, kind = 2, token.TokenGe
		default:
			kind = token.TokenGt
		}
	case '-':
		if next == '>' {
			count, kind = 2, token.TokenArrow
		} else {
			kind = token.TokenMinus
		}
	case '=':
		if next == '=' {
			count, kind = 2, token.TokenEq
		} else {
			kind = token.TokenAssign
		}
	case '!':
		if next == '=' {
			count, kind = 2, token.TokenNeq
		} else {
			kind = token.TokenNot
		}
	case ':':
		if next == ':' {
			count, kind = 2, token.TokenCons
		} else if next == '?' {
			count, kind = 2, token.TokenColonQMark
		} else {
			kind = token.TokenColon
		}
	case '.':
		if next == '.' {
			count, kind = 2, token.TokenRange
		} else {
			kind = token.TokenDot
		}
	case '@':
		if next == '>' {
			count, kind = 2, token.TokenRQuote
		} else {
			kind = token.TokenAppend
		}
	case '&':
		if next == '&' {
			count, kind = 2, token.TokenAndAnd
		} else {
			kind = token.TokenAmp
		}
	case '+':
		kind = token.TokenPlus
	case '*':
		kind = token.TokenStar
	case '/':
		kind = token.TokenSlash
	case '%':
		kind = token.TokenPercent
	case '^':
		kind = token.TokenCaret
	case '?':
		kind = token.TokenQMark
	case ',':
		kind = token.TokenComma
	case ';':
		kind = token.TokenSemicolon
	case '\'':
		kind = token.TokenApostrophe
	default:
		kind = token.TokenIllegal
	}

	endPos := startPos + count
	l.pos = endPos
	l.col = startCol + uint32(count)
	return makeTok(kind, startLine, startCol, startPos, endPos)
}

func clampUint16(v uint32) uint16 {
	if v > math.MaxUint16 {
		return math.MaxUint16
	}
	return uint16(v)
}

func makeTok(kind token.TokenKind, line, col uint32, start, end int) token.Token {
	return token.Token{
		Kind:  kind,
		Line:  clampUint16(line),
		Col:   clampUint16(col),
		Start: uint32(start),
		End:   uint32(end),
	}
}

func classifyKeyword(w []byte) token.TokenKind {
	switch len(w) {
	case 1:
		if w[0] == '_' {
			return token.TokenUnderscore
		}
	case 2:
		switch w[0] {
		case 'a':
			if w[1] == 's' {
				return token.TokenAs
			}
		case 'd':
			if w[1] == 'o' {
				return token.TokenDo
			}
		case 'f':
			if w[1] == 'n' {
				return token.TokenFn
			}
		case 'i':
			if w[1] == 'f' {
				return token.TokenIf
			}
			if w[1] == 'n' {
				return token.TokenIn
			}
		case 'o':
			if w[1] == 'f' {
				return token.TokenOf
			}
		case 't':
			if w[1] == 'o' {
				return token.TokenTo
			}
		case 'O':
			if w[1] == 'k' {
				return token.TokenOk
			}
		}
	case 3:
		switch w[0] {
		case 'a':
			if string(w) == "and" {
				return token.TokenAnd
			}
		case 'e':
			if string(w) == "end" {
				return token.TokenEnd
			}
		case 'f':
			if string(w) == "for" {
				return token.TokenFor
			}
		case 'l':
			if string(w) == "let" {
				return token.TokenLet
			}
		case 'n':
			if string(w) == "new" {
				return token.TokenNew
			}
			if string(w) == "not" {
				return token.TokenNot
			}
		case 'r':
			if string(w) == "rec" {
				return token.TokenRec
			}
		case 's':
			if string(w) == "seq" {
				return token.TokenSeq
			}
			if string(w) == "sig" {
				return token.TokenSig
			}
		case 't':
			if string(w) == "try" {
				return token.TokenTry
			}
		case 'u':
			if string(w) == "use" {
				return token.TokenUse
			}
		case 'v':
			if string(w) == "val" {
				return token.TokenVal
			}
		}
	case 4:
		switch w[0] {
		case 'e':
			if string(w) == "else" {
				return token.TokenElse
			}
			if string(w) == "elif" {
				return token.TokenElif
			}
		case 'l':
			if string(w) == "lazy" {
				return token.TokenLazy
			}
		case 'o':
			if string(w) == "open" {
				return token.TokenOpen
			}
		case 't':
			if string(w) == "then" {
				return token.TokenThen
			}
			if string(w) == "true" {
				return token.TokenTrue
			}
			if string(w) == "type" {
				return token.TokenType
			}
			if string(w) == "task" {
				return token.TokenTask
			}
		case 'w':
			if string(w) == "with" {
				return token.TokenWith
			}
			if string(w) == "when" {
				return token.TokenWhen
			}
		case 'N':
			if string(w) == "None" {
				return token.TokenNone
			}
		case 'S':
			if string(w) == "Some" {
				return token.TokenSome
			}
		}
	case 5:
		switch w[0] {
		case 'a':
			if string(w) == "async" {
				return token.TokenAsync
			}
		case 'f':
			if string(w) == "false" {
				return token.TokenFalse
			}
		case 'm':
			if string(w) == "match" {
				return token.TokenMatch
			}
		case 'r':
			if string(w) == "raise" {
				return token.TokenRaise
			}
		case 'w':
			if string(w) == "while" {
				return token.TokenWhile
			}
		case 'y':
			if string(w) == "yield" {
				return token.TokenYield
			}
		case 'E':
			if string(w) == "Error" {
				return token.TokenError
			}
		}
	case 6:
		switch w[0] {
		case 'd':
			if string(w) == "downto" {
				return token.TokenDownto
			}
		case 'm':
			if string(w) == "module" {
				return token.TokenModule
			}
			if string(w) == "member" {
				return token.TokenMember
			}
		case 'r':
			if string(w) == "return" {
				return token.TokenReturn
			}
		case 's':
			if string(w) == "struct" {
				return token.TokenStruct
			}
			if string(w) == "static" {
				return token.TokenStatic
			}
		}
	case 7:
		switch w[0] {
		case 'f':
			if string(w) == "finally" {
				return token.TokenFinally
			}
			if string(w) == "functor" {
				return token.TokenFunctor
			}
		case 'i':
			if string(w) == "inherit" {
				return token.TokenInherit
			}
		case 'm':
			if string(w) == "mutable" {
				return token.TokenMutable
			}
		case 'M':
			if string(w) == "Measure" {
				return token.TokenMeasure
			}
		}
	case 8:
		switch w[0] {
		case 'a':
			if string(w) == "abstract" {
				return token.TokenAbstract
			}
		case 'f':
			if string(w) == "function" {
				return token.TokenFunction
			}
		}
	case 9:
		switch w[0] {
		case 'e':
			if string(w) == "exception" {
				return token.TokenException
			}
		case 'i':
			if string(w) == "interface" {
				return token.TokenInterface
			}
		case 'n':
			if string(w) == "namespace" {
				return token.TokenNamespace
			}
		}
	}
	return token.TokenIdent
}
