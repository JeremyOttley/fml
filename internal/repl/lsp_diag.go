package repl

import (
	"fml/internal/ast"
	"fml/internal/token"
	"fml/internal/types"
	"fmt"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

var diagLineColRe = regexp.MustCompile(`line (\d+)(?:, col |:)(\d+)`)

func parseDiagPos(msg string, lines []string) (int, int) {
	lineIdx, colIdx := 0, 0
	if m := diagLineColRe.FindStringSubmatch(msg); len(m) == 3 {
		if l, e1 := strconv.Atoi(m[1]); e1 == nil && l > 0 {
			lineIdx = l - 1
		}
		if c, e2 := strconv.Atoi(m[2]); e2 == nil && c > 0 {
			if lineIdx >= 0 && lineIdx < len(lines) {
				colIdx = lexerColToUTF16(lines[lineIdx], c)
			} else {
				colIdx = c - 1
			}
		}
	}
	return lineIdx, colIdx
}

func (s *LSPServer) analyzeAndPublishDiagnostics(uri, text string) {
	diags := make([]lspDiagnostic, 0)
	s.Docs[uri] = text
	entry := s.getDocAnalysis(uri)
	var err error
	var warnings []string
	if entry != nil {
		if entry.parseErr != nil {
			err = entry.parseErr
		} else {
			err = entry.inferErr
			warnings = entry.warnings
		}
	}
	lines := strings.Split(text, "\n")
	if err != nil {
		lineIdx, colIdx := parseDiagPos(err.Error(), lines)
		diags = append(diags, lspDiagnostic{
			Range: lspRange{
				Start: lspPosition{Line: lineIdx, Character: colIdx},
				End:   lspPosition{Line: lineIdx, Character: colIdx + 1},
			},
			Severity: 1,
			Source:   "fml",
			Message:  err.Error(),
		})
	}
	for _, w := range warnings {
		lineIdx, colIdx := parseDiagPos(w, lines)
		diags = append(diags, lspDiagnostic{
			Range: lspRange{
				Start: lspPosition{Line: lineIdx, Character: colIdx},
				End:   lspPosition{Line: lineIdx, Character: colIdx + 1},
			},
			Severity: 2,
			Source:   "fml",
			Message:  w,
		})
	}
	s.sendNotification("textDocument/publishDiagnostics", map[string]any{
		"uri":         uri,
		"diagnostics": diags,
	})
}

func (s *LSPServer) computeInlayHints(uri string, rng lspRange) []lspInlayHint {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil || entry.root == ast.NoNode {
		return nil
	}
	p, chk := entry.parser, entry.checker
	if chk == nil {
		return nil
	}

	toks := p.Tokens()
	src := p.Source()
	filterRange := rng.End.Line > 0 || rng.End.Character > 0

	var hints []lspInlayHint
	seenPos := make(map[[2]int]bool)
	addHint := func(pos lspPosition, label string) {
		if filterRange && (pos.Line < rng.Start.Line || pos.Line > rng.End.Line) {
			return
		}
		key := [2]int{pos.Line, pos.Character}
		if seenPos[key] {
			return
		}
		seenPos[key] = true
		hints = append(hints, lspInlayHint{
			Position: pos,
			Label:    label,
			Kind:     1, // InlayHintKind.Type
		})
	}

	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			if n.Op == 1 || n.Data == 0 {
				continue
			}
			symName := p.Arena.Strings.String(token.StringID(n.Data))
			if symName == "" || symName == "_" || strings.HasPrefix(symName, "__") {
				continue
			}
			lhsID := ast.NodeID(n.Left)
			if lhsID != ast.NoNode {
				lhsKind := p.Arena.Get(lhsID).Kind
				if lhsKind == ast.KindLambda || lhsKind == ast.KindTypeAnnot {
					continue
				}
			}
			nameTokIdx := -1
			startIdx := int(n.TokenIdx)
			for i := startIdx; i < len(toks) && i <= startIdx+5; i++ {
				if string(toks[i].Slice(src)) == symName {
					nameTokIdx = i
					break
				}
			}
			if nameTokIdx < 0 || (nameTokIdx+1 < len(toks) && toks[nameTokIdx+1].Kind == token.TokenColon) {
				continue
			}
			if id < len(chk.NodeTypes) && chk.NodeTypes[id] != types.NoType {
				tyStr := chk.Types.Format(chk.NodeTypes[id])
				tk := toks[nameTokIdx]
				addHint(tokenSpanUTF16(src, tk, symName).End, ": "+tyStr)
			}

		case ast.KindLambda:
			paramID := ast.NodeID(n.Left)
			if paramID == ast.NoNode {
				continue
			}
			paramNode := p.Arena.Get(paramID)
			if paramNode.Kind != ast.KindIdent || paramNode.Data == 0 {
				continue
			}
			paramName := p.Arena.Strings.String(token.StringID(paramNode.Data))
			if paramName == "" || paramName == "_" || strings.HasPrefix(paramName, "__") {
				continue
			}
			pTokIdx := int(paramNode.TokenIdx)
			if pTokIdx < 0 || pTokIdx >= len(toks) {
				continue
			}
			if id < len(chk.NodeTypes) && chk.NodeTypes[id] != types.NoType {
				lamTy := chk.Types.Find(chk.NodeTypes[id])
				if lamTy != types.NoType && int(lamTy) < len(chk.Types.Nodes) {
					tNode := chk.Types.Nodes[lamTy]
					if tNode.Kind == types.TyArrow {
						paramTy := chk.Types.Find(types.TypeID(tNode.Left))
						tyStr := chk.Types.Format(paramTy)
						tk := toks[pTokIdx]
						addHint(tokenSpanUTF16(src, tk, paramName).End, ": "+tyStr)
					}
				}
			}
		}
	}

	sort.Slice(hints, func(i, j int) bool {
		if hints[i].Position.Line != hints[j].Position.Line {
			return hints[i].Position.Line < hints[j].Position.Line
		}
		return hints[i].Position.Character < hints[j].Position.Character
	})
	return hints
}

// computeWorkspaceSymbols and computeSemanticTokens are implemented in lsp_ide.go.

func (s *LSPServer) computeCodeLenses(uri string) []lspCodeLens {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil || entry.root == ast.NoNode {
		return []lspCodeLens{}
	}
	p, root, chk := entry.parser, entry.root, entry.checker

	progNode := p.Arena.Get(root)
	var stmts []uint32
	if progNode.Kind == ast.KindProgram || progNode.Kind == ast.KindBlock {
		stmts = p.Arena.ExtraSlice(progNode.Left, progNode.Right)
	} else {
		stmts = []uint32{uint32(root)}
	}

	out := make([]lspCodeLens, 0, len(stmts))
	for _, rawID := range stmts {
		id := ast.NodeID(rawID)
		n := p.Arena.Get(id)
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			sym := token.StringID(n.Data)
			if sym == token.NoString {
				continue
			}
			name := p.Arena.Strings.String(sym)
			rng := tokenRangeForDecl(p, int(n.TokenIdx), name)
			if chk != nil && int(id) < len(chk.NodeTypes) && chk.NodeTypes[id] != types.NoType {
				tyStr := chk.Types.Format(chk.NodeTypes[id])
				out = append(out, lspCodeLens{
					Range: rng,
					Command: &lspCommand{
						Title:   fmt.Sprintf("val %s : %s", name, tyStr),
						Command: "fml.showType",
					},
				})
			}
			if strings.HasPrefix(name, "test_") {
				out = append(out, lspCodeLens{
					Range: rng,
					Command: &lspCommand{
						Title:     "Run test",
						Command:   "fml.runTest",
						Arguments: []any{uri, name},
					},
				})
			} else if strings.HasPrefix(name, "bench_") {
				out = append(out, lspCodeLens{
					Range: rng,
					Command: &lspCommand{
						Title:     "Run benchmark",
						Command:   "fml.runBench",
						Arguments: []any{uri, name},
					},
				})
			}
		}
	}
	return out
}
