package types

import (
	"bytes"
	"fmt"
	"strings"

	"fml/internal/ast"
	"fml/internal/token"
)

const maxFindTokenDepth = 64

// AttachSource binds the source buffer and token slice to c.
// Type inference and exhaustiveness errors use token line, column, and byte
// offsets to slice the source line and underline the target token.
func (c *Checker) AttachSource(src []byte, tokens []token.Token) {
	c.Source = src
	c.Tokens = tokens
}

func (c *Checker) diagnosticTokens() []token.Token {
	if c.AST != nil && len(c.AST.Tokens) > 0 && len(c.AST.Tokens) >= len(c.Tokens) {
		return c.AST.Tokens
	}
	return c.Tokens
}

func (c *Checker) findNodeToken(id ast.NodeID) (uint32, token.Token, bool) {
	tokens := c.diagnosticTokens()
	if len(tokens) == 0 || c.AST == nil {
		return ast.NoToken, token.Token{}, false
	}
	return c.findNodeTokenDepth(id, tokens, 0)
}

func (c *Checker) findNodeTokenDepth(id ast.NodeID, tokens []token.Token, depth int) (uint32, token.Token, bool) {
	if id == ast.NoNode || int(id) >= len(c.AST.Nodes) || depth > maxFindTokenDepth {
		return ast.NoToken, token.Token{}, false
	}
	n := *c.AST.Get(id)
	if n.TokenIdx != ast.NoToken && uint64(n.TokenIdx) < uint64(len(tokens)) {
		// Synthetic container nodes (KindProgram, KindBlock) do not own token 0;
		// recurse into their true child NodeIDs instead when TokenIdx == 0.
		if n.TokenIdx > 0 || (n.Kind != ast.KindProgram && n.Kind != ast.KindBlock) {
			tk := tokens[n.TokenIdx]
			if tk.Line > 0 {
				return n.TokenIdx, tk, true
			}
		}
	}

	nextDepth := depth + 1
	tryChild := func(child ast.NodeID) (uint32, token.Token, bool) {
		if child == ast.NoNode || child == id {
			return ast.NoToken, token.Token{}, false
		}
		return c.findNodeTokenDepth(child, tokens, nextDepth)
	}
	tryExtra := func(start, count uint32) (uint32, token.Token, bool) {
		if count == 0 || uint64(start)+uint64(count) > uint64(len(c.AST.Extra)) {
			return ast.NoToken, token.Token{}, false
		}
		for _, ch := range c.AST.ExtraSlice(start, count) {
			if tokIdx, tk, ok := tryChild(ast.NodeID(ch)); ok {
				return tokIdx, tk, true
			}
		}
		return ast.NoToken, token.Token{}, false
	}

	switch n.Kind {
	// Leaf nodes: Left/Right are never child NodeIDs.
	case ast.KindInvalid, ast.KindIdent, ast.KindInt, ast.KindFloat,
		ast.KindString, ast.KindBool, ast.KindUnit,
		ast.KindPatWildcard, ast.KindPatVar, ast.KindPatTypeTest,
		ast.KindNamespace, ast.KindTypeIdent:
		return ast.NoToken, token.Token{}, false

	// Nodes whose Left/Right are (start, count) indices into Arena.Extra.
	case ast.KindProgram, ast.KindBlock, ast.KindTuple,
		ast.KindRecordType, ast.KindDUType,
		ast.KindList, ast.KindArray,
		ast.KindPatTuple, ast.KindPatList, ast.KindPatArray, ast.KindPatRecord,
		ast.KindTypeTuple, ast.KindInterpolatedString, ast.KindSig,
		ast.KindActivePattern:
		return tryExtra(n.Left, n.Right)

	case ast.KindRecordLit:
		if n.Data != 0 {
			if tokIdx, tk, ok := tryChild(ast.NodeID(n.Data)); ok {
				return tokIdx, tk, true
			}
		}
		return tryExtra(n.Left, n.Right)

	// Bindings: Op == 1 stores [pat, rhs, inBody] in Extra[Left:Left+3].
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			return tryExtra(n.Left, 3)
		}
		if tokIdx, tk, ok := tryChild(ast.NodeID(n.Left)); ok {
			return tokIdx, tk, true
		}
		return tryChild(ast.NodeID(n.Right))

	case ast.KindMeasureUnit:
		if n.Op == 0 {
			return ast.NoToken, token.Token{}, false
		}
		if tokIdx, tk, ok := tryChild(ast.NodeID(n.Left)); ok {
			return tokIdx, tk, true
		}
		return tryChild(ast.NodeID(n.Right))

	// Nodes with a single child NodeID in Left (Right is unused or a StringID).
	case ast.KindPrefix, ast.KindFieldAccess, ast.KindRecordField, ast.KindDUCase,
		ast.KindOption, ast.KindResult, ast.KindPatAs, ast.KindPatConst,
		ast.KindGuard, ast.KindRaise, ast.KindLazy, ast.KindMember,
		ast.KindCompExpr, ast.KindSeq, ast.KindReturn, ast.KindOpen,
		ast.KindQuote, ast.KindAttr, ast.KindExceptionDecl, ast.KindInterpHole,
		ast.KindValDecl, ast.KindInterface, ast.KindObjExpr, ast.KindTypeExt:
		return tryChild(ast.NodeID(n.Left))

	// Nodes with child NodeIDs in Left and Right (and optional Data for If / MatchArm / Range).
	case ast.KindMutate, ast.KindLambda, ast.KindApply, ast.KindInfix,
		ast.KindPipeRight, ast.KindPipeLeft, ast.KindCompose,
		ast.KindMeasure, ast.KindMatch,
		ast.KindPatCons, ast.KindPatAnd, ast.KindPatDU,
		ast.KindForIn, ast.KindForTo, ast.KindWhile,
		ast.KindTryWith, ast.KindTryFinally, ast.KindBindBang,
		ast.KindModule, ast.KindFunctor,
		ast.KindTypeAnnot, ast.KindTypeArrow, ast.KindTypeApp, ast.KindTypeAlias,
		ast.KindClass, ast.KindTypeProvider:
		if tokIdx, tk, ok := tryChild(ast.NodeID(n.Left)); ok {
			return tokIdx, tk, true
		}
		return tryChild(ast.NodeID(n.Right))

	case ast.KindIf, ast.KindMatchArm, ast.KindRange, ast.KindSlice:
		if tokIdx, tk, ok := tryChild(ast.NodeID(n.Left)); ok {
			return tokIdx, tk, true
		}
		if tokIdx, tk, ok := tryChild(ast.NodeID(n.Right)); ok {
			return tokIdx, tk, true
		}
		if n.Data != 0 {
			return tryChild(ast.NodeID(n.Data))
		}
		return ast.NoToken, token.Token{}, false

	default:
		return ast.NoToken, token.Token{}, false
	}
}

// diagNodeError records the innermost AST NodeID where an inference error
// originated so recursive inferNode unwinding skips repeated FormatDiagnostic
// calls and formats the diagnostic once at the top-level Infer entry point.
type diagNodeError struct {
	nodeID ast.NodeID
	err    error
}

func (e *diagNodeError) Error() string { return e.err.Error() }
func (e *diagNodeError) Unwrap() error { return e.err }

// extractSourceLine slices the 1-based lineNum from src without allocating
// an intermediate [][]byte slice over the entire source buffer.
func extractSourceLine(src []byte, lineNum int) (string, bool) {
	if lineNum < 1 {
		return "", false
	}
	start := 0
	for curLine := 1; curLine < lineNum; curLine++ {
		nl := bytes.IndexByte(src[start:], '\n')
		if nl < 0 {
			return "", false
		}
		start += nl + 1
	}
	end := bytes.IndexByte(src[start:], '\n')
	if end < 0 {
		return string(src[start:]), true
	}
	return string(src[start : start+end]), true
}

// FormatDiagnostic formats err with a source snippet and `^~~~` caret underline
// pointing at the token of nodeID.
func (c *Checker) FormatDiagnostic(nodeID ast.NodeID, err error) error {
	if err == nil {
		return err
	}
	tokens := c.diagnosticTokens()
	if len(tokens) == 0 {
		return err
	}
	msg := err.Error()
	if strings.Contains(msg, "\n  --> ") || strings.Contains(msg, "--> line ") {
		return err
	}
	tokIdx, tk, ok := c.findNodeToken(nodeID)
	if !ok || tk.Line == 0 {
		return err
	}

	src := c.Source
	filePath := ""
	if c.AST != nil {
		if sf, found := c.AST.Sources.Lookup(tokIdx); found {
			if len(sf.Source) > 0 {
				src = sf.Source
			}
			filePath = sf.Path
		}
	}
	if len(src) == 0 {
		return err
	}

	col := int(tk.Col)
	if col < 1 {
		col = 1
	}
	loc := fmt.Sprintf("line %d, col %d", tk.Line, col)
	if filePath != "" {
		loc = fmt.Sprintf("%s: line %d, col %d", filePath, tk.Line, col)
	}

	srcLine, ok := extractSourceLine(src, int(tk.Line))
	if !ok {
		return fmt.Errorf("%w\n  --> %s", err, loc)
	}
	spanLen := int(tk.End) - int(tk.Start)
	if spanLen < 1 {
		spanLen = 1
	}
	caret := "^"
	if spanLen > 1 {
		caret += strings.Repeat("~", spanLen-1)
	}
	pad := strings.Repeat(" ", col-1)

	return fmt.Errorf("%w\n  --> %s\n  %4d | %s\n       | %s%s",
		err, loc, tk.Line, srcLine, pad, caret)
}
