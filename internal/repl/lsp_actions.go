package repl

import (
	"bytes"
	"fml/internal/ast"
	"fml/internal/token"
	"fml/internal/types"
	"fmt"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

func (s *LSPServer) computeRename(uri string, pos lspPosition, newName string) *lspWorkspaceEdit {
	if !isValidFMLIdentifier(newName) {
		return nil
	}
	locs := s.computeReferences(uri, pos)
	if len(locs) == 0 {
		return nil
	}
	changes := make(map[string][]lspTextEdit)
	for _, loc := range locs {
		changes[loc.URI] = append(changes[loc.URI], lspTextEdit{
			Range:   loc.Range,
			NewText: newName,
		})
	}
	return &lspWorkspaceEdit{
		Changes: changes,
	}
}

func (s *LSPServer) computeFormatting(uri string) []lspTextEdit {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	formatted, err := FormatSource([]byte(text), 80)
	if err != nil {
		return nil
	}
	lines := strings.Split(text, "\n")
	endLine := len(lines) - 1
	if endLine < 0 {
		endLine = 0
	}
	endChar := 0
	if len(lines) > 0 {
		endChar = utf16Len(lines[len(lines)-1])
	}
	return []lspTextEdit{
		{
			Range: lspRange{
				Start: lspPosition{Line: 0, Character: 0},
				End:   lspPosition{Line: endLine, Character: endChar},
			},
			NewText: formatted,
		},
	}
}

var missingADTRe = regexp.MustCompile(`missing constructor\(s\) \[([^\]]+)\]`)

func (s *LSPServer) computeCodeActions(uri string, rng lspRange) []lspCodeAction {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return nil
	}
	p := entry.parser
	chk := entry.checker
	err := entry.inferErr
	if chk == nil {
		chk = types.NewChecker(p.Arena, nil)
		chk.AttachSource(p.Source(), p.Tokens())
		_, err = chk.Infer(entry.root)
	}

	toks := p.Tokens()
	src := p.Source()
	lines := strings.Split(text, "\n")
	filterRange := rng.End.Line > 0 || rng.End.Character > 0

	var actions []lspCodeAction
	if err != nil && strings.Contains(err.Error(), "non-exhaustive") {
		errMsg := err.Error()
		errLine := -1
		if m := diagLineColRe.FindStringSubmatch(errMsg); len(m) == 3 {
			if l, e1 := strconv.Atoi(m[1]); e1 == nil && l > 0 {
				errLine = l - 1
			}
		}

		// Locate the offending KindMatch AST node so we insert arms at its end rather
		// than blindly targeting the last `|` anywhere in the file.
		mStart, mEnd := -1, -1
		bestSpan := 1<<30 - 1
		bounds := entry.getLineBounds()
		pickMatch := func(checkErrLine bool) {
			for id := 1; id < len(p.Arena.Nodes); id++ {
				if p.Arena.Nodes[id].Kind != ast.KindMatch {
					continue
				}
				lo, hi := int(bounds[id].min), int(bounds[id].max)
				if lo < 0 || hi < lo {
					continue
				}
				if hi >= len(lines) {
					hi = len(lines) - 1
				}
				if checkErrLine {
					if errLine < lo || errLine > hi {
						continue
					}
				} else if filterRange {
					if rng.End.Line < lo || rng.Start.Line > hi {
						continue
					}
				}
				span := hi - lo
				if mStart < 0 || span < bestSpan {
					mStart, mEnd, bestSpan = lo, hi, span
				}
			}
		}
		if errLine >= 0 {
			pickMatch(true)
		}
		if mStart < 0 {
			pickMatch(false)
		}

		targetText := text
		scanStart, scanEnd := 0, len(lines)-1
		if mStart >= 0 && mEnd >= mStart && mEnd < len(lines) {
			scanStart, scanEnd = mStart, mEnd
			targetText = strings.Join(lines[mStart:mEnd+1], "\n")
		}

		var missingPats []string
		if m := missingADTRe.FindStringSubmatch(errMsg); len(m) == 2 {
			names := strings.Fields(m[1])
			sort.Strings(names)
			for _, ctorName := range names {
				cID := p.Arena.Strings.InternString(ctorName)
				if info, hasCtor := chk.Constructors[cID]; hasCtor && info.Payload != types.NoType {
					missingPats = append(missingPats, ctorName+" _")
				} else {
					missingPats = append(missingPats, ctorName)
				}
			}
		} else if strings.Contains(errMsg, "non-exhaustive option match") {
			if !strings.Contains(targetText, "| None") {
				missingPats = append(missingPats, "None")
			} else {
				missingPats = append(missingPats, "Some _")
			}
		} else if strings.Contains(errMsg, "non-exhaustive Result match") {
			if !strings.Contains(targetText, "| Error") {
				missingPats = append(missingPats, "Error _")
			} else {
				missingPats = append(missingPats, "Ok _")
			}
		} else if strings.Contains(errMsg, "non-exhaustive boolean match") {
			if !strings.Contains(targetText, "| false") {
				missingPats = append(missingPats, "false")
			} else {
				missingPats = append(missingPats, "true")
			}
		} else {
			missingPats = append(missingPats, "_")
		}

		insertLine := scanEnd + 1
		if mStart < 0 {
			insertLine = len(lines) - 1
		}
		indent := "    "
		if scanStart >= 0 && scanStart < len(lines) {
			leadLen := len(lines[scanStart]) - len(strings.TrimLeft(lines[scanStart], " \t"))
			indent = lines[scanStart][:leadLen]
		}
		rhsDefault := "0"
		for i := scanEnd; i >= scanStart; i-- {
			trimmed := strings.TrimSpace(lines[i])
			if strings.HasPrefix(trimmed, "|") {
				if mStart < 0 {
					insertLine = i + 1
				}
				leadLen := len(lines[i]) - len(strings.TrimLeft(lines[i], " \t"))
				indent = lines[i][:leadLen]
				if arrowIdx := strings.Index(trimmed, "->"); arrowIdx >= 0 {
					rhsSample := strings.TrimSpace(trimmed[arrowIdx+2:])
					if strings.HasPrefix(rhsSample, "\"") {
						rhsDefault = "\"\""
					} else if rhsSample == "true" || rhsSample == "false" {
						rhsDefault = "false"
					} else if strings.Contains(rhsSample, ".") {
						rhsDefault = "0.0"
					}
				}
				break
			}
		}

		if !filterRange || mStart < 0 || (rng.End.Line >= mStart && rng.Start.Line <= mEnd) {
			var stub strings.Builder
			for _, pat := range missingPats {
				fmt.Fprintf(&stub, "%s| %s -> %s\n", indent, pat, rhsDefault)
			}

			pos := lspPosition{Line: insertLine, Character: 0}
			actions = append(actions, lspCodeAction{
				Title: fmt.Sprintf("Add missing match case(s): %s", strings.Join(missingPats, ", ")),
				Kind:  "quickfix",
				Edit: &lspWorkspaceEdit{
					Changes: map[string][]lspTextEdit{
						uri: {
							{
								Range:   lspRange{Start: pos, End: pos},
								NewText: stub.String(),
							},
						},
					},
				},
			})
		}
	}

	paramNodeIDs := make(map[ast.NodeID]bool)
	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		if n.Kind == ast.KindLambda && ast.NodeID(n.Left) != ast.NoNode {
			paramNodeIDs[ast.NodeID(n.Left)] = true
		}
	}

	identUses := make(map[token.StringID]int)
	for id := 1; id < len(p.Arena.Nodes); id++ {
		if paramNodeIDs[ast.NodeID(id)] {
			continue
		}
		n := p.Arena.Nodes[id]
		if n.Kind == ast.KindIdent && n.Data != 0 {
			identUses[token.StringID(n.Data)]++
		}
	}

	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			if n.Op == 1 || n.Data == 0 {
				continue
			}
			sym := token.StringID(n.Data)
			symName := p.Arena.Strings.String(sym)
			if symName == "" || strings.HasPrefix(symName, "_") {
				continue
			}
			nameTokIdx := -1
			startIdx := int(n.TokenIdx)
			for i := startIdx; i < len(toks) && i <= startIdx+5; i++ {
				if string(toks[i].Slice(src)) == symName {
					nameTokIdx = i
					break
				}
			}
			if nameTokIdx < 0 {
				continue
			}
			tk := toks[nameTokIdx]
			declLine := max(0, int(tk.Line)-1)
			if filterRange && (declLine < rng.Start.Line || declLine > rng.End.Line) {
				continue
			}

			// 1. Add explicit type annotation refactor action
			if id < len(chk.NodeTypes) && chk.NodeTypes[id] != types.NoType {
				lhsID := ast.NodeID(n.Left)
				if lhsID != ast.NoNode && p.Arena.Get(lhsID).Kind == ast.KindLambda {
					var paramEdits []lspTextEdit
					currLam := lhsID
					currTy := chk.Types.Find(chk.NodeTypes[id])
					for currLam != ast.NoNode && int(currLam) < len(p.Arena.Nodes) {
						ln := p.Arena.Get(currLam)
						if ln.Kind != ast.KindLambda {
							break
						}
						if int(currTy) >= len(chk.Types.Nodes) || chk.Types.Nodes[currTy].Kind != types.TyArrow {
							break
						}
						paramTy := chk.Types.Find(types.TypeID(chk.Types.Nodes[currTy].Left))
						currTy = chk.Types.Find(types.TypeID(chk.Types.Nodes[currTy].Right))
						paramID := ast.NodeID(ln.Left)
						if paramID != ast.NoNode {
							pn := p.Arena.Get(paramID)
							pIdx := int(pn.TokenIdx)
							if pn.Kind == ast.KindIdent && pIdx >= 0 && pIdx < len(toks) {
								pName := p.Arena.Strings.String(token.StringID(pn.Data))
								pTyStr := chk.Types.Format(paramTy)
								if pName != "" && pName != "_" && !strings.HasPrefix(pName, "__") && !strings.Contains(pTyStr, "'t") {
									if pIdx+1 >= len(toks) || toks[pIdx+1].Kind != token.TokenColon {
										ptk := toks[pIdx]
										paramEdits = append(paramEdits, lspTextEdit{
											Range:   tokenSpanUTF16(src, ptk, pName),
											NewText: fmt.Sprintf("(%s: %s)", pName, pTyStr),
										})
									}
								}
							}
						}
						currLam = ast.NodeID(ln.Right)
					}
					if len(paramEdits) > 0 {
						actions = append(actions, lspCodeAction{
							Title: fmt.Sprintf("Add explicit type annotations to '%s'", symName),
							Kind:  "refactor.rewrite",
							Edit: &lspWorkspaceEdit{
								Changes: map[string][]lspTextEdit{
									uri: paramEdits,
								},
							},
						})
					}
				} else if lhsID != ast.NoNode && p.Arena.Get(lhsID).Kind != ast.KindTypeAnnot {
					tyStr := chk.Types.Format(chk.NodeTypes[id])
					if nameTokIdx+1 < len(toks) && toks[nameTokIdx+1].Kind != token.TokenColon && !strings.Contains(tyStr, "'t") {
						pos := tokenSpanUTF16(src, tk, symName).End
						actions = append(actions, lspCodeAction{
							Title: fmt.Sprintf("Add explicit type annotation ': %s' to '%s'", tyStr, symName),
							Kind:  "refactor.rewrite",
							Edit: &lspWorkspaceEdit{
								Changes: map[string][]lspTextEdit{
									uri: {
										{
											Range:   lspRange{Start: pos, End: pos},
											NewText: ": " + tyStr,
										},
									},
								},
							},
						})
					}
				}
			}

			// 2. Prefix unused binding with '_' quickfix
			if identUses[sym] == 0 && !strings.HasPrefix(symName, "test_") && !strings.HasPrefix(symName, "bench_") {
				actions = append(actions, lspCodeAction{
					Title: fmt.Sprintf("Prefix unused binding '%s' with '_'", symName),
					Kind:  "quickfix",
					Edit: &lspWorkspaceEdit{
						Changes: map[string][]lspTextEdit{
							uri: {
								{
									Range:   tokenRangeForDecl(p, int(n.TokenIdx), symName),
									NewText: "_" + symName,
								},
							},
						},
					},
				})
			}

			// 3. Inline immutable variable (`refactor.inline`)
			lhsID := ast.NodeID(n.Left)
			if n.Kind == ast.KindLet && identUses[sym] > 0 && lhsID != ast.NoNode && p.Arena.Get(lhsID).Kind != ast.KindLambda &&
				declLine >= 0 && declLine < len(lines) {
				lineStr := lines[declLine]
				eqIdx := -1
				for i := nameTokIdx + 1; i < len(toks); i++ {
					if int(toks[i].Line)-1 != declLine {
						break
					}
					if toks[i].Kind == token.TokenAssign {
						eqIdx = i
						break
					}
				}
				if eqIdx >= 0 {
					eqEndOff := int(toks[eqIdx].End)
					lineStartOff := 0
					if eqEndOff <= len(src) {
						lineStartOff = bytes.LastIndexByte(src[:eqEndOff], '\n') + 1
					}
					eqByteInLine := eqEndOff - lineStartOff
					if eqByteInLine > 0 && eqByteInLine <= len(lineStr) {
						rhsText := strings.TrimSpace(lineStr[eqByteInLine:])
						rhsText = strings.TrimSuffix(rhsText, " in")
						rhsText = strings.TrimSpace(rhsText)
						if rhsText != "" && !strings.HasPrefix(rhsText, "fn ") && !strings.HasPrefix(rhsText, "match ") {
							subText := rhsText
							if strings.ContainsAny(rhsText, " +-*/<>|&") && !(strings.HasPrefix(rhsText, "(") && strings.HasSuffix(rhsText, ")")) {
								subText = "(" + rhsText + ")"
							}
							var inlineEdits []lspTextEdit
							declEndPos := lspPosition{Line: declLine, Character: utf16Len(lineStr)}
							if declLine+1 < len(lines) {
								declEndPos = lspPosition{Line: declLine + 1, Character: 0}
							}
							inlineEdits = append(inlineEdits, lspTextEdit{
								Range: lspRange{
									Start: lspPosition{Line: declLine, Character: 0},
									End:   declEndPos,
								},
								NewText: "",
							})
							for i := eqIdx + 1; i < len(toks); i++ {
								if int(toks[i].Line)-1 == declLine {
									continue
								}
								if toks[i].Kind == token.TokenIdent && string(toks[i].Slice(src)) == symName {
									inlineEdits = append(inlineEdits, lspTextEdit{
										Range:   tokenIdxRange(src, toks, i, symName),
										NewText: subText,
									})
								}
							}
							if len(inlineEdits) > 1 {
								actions = append(actions, lspCodeAction{
									Title: fmt.Sprintf("Inline variable '%s'", symName),
									Kind:  "refactor.inline",
									Edit: &lspWorkspaceEdit{
										Changes: map[string][]lspTextEdit{
											uri: inlineEdits,
										},
									},
								})
							}
						}
					}
				}
			}
		}
	}

	// 4. Extract selected expression to local variable (`refactor.extract`)
	if rng.Start != rng.End && rng.Start.Line == rng.End.Line && rng.Start.Line >= 0 && rng.Start.Line < len(lines) {
		line := lines[rng.Start.Line]
		startByte := utf16ColToUTF8ByteOffset(line, rng.Start.Character)
		endByte := utf16ColToUTF8ByteOffset(line, rng.End.Character)
		if rng.Start.Character >= 0 && startByte < endByte && endByte <= len(line) {
			sel := strings.TrimSpace(line[startByte:endByte])
			if sel != "" && !strings.HasPrefix(sel, "let ") && !strings.HasPrefix(sel, "type ") {
				indentLen := len(line) - len(strings.TrimLeft(line, " \t"))
				indent := line[:indentLen]
				actions = append(actions, lspCodeAction{
					Title: "Extract expression to 'extracted'",
					Kind:  "refactor.extract",
					Edit: &lspWorkspaceEdit{
						Changes: map[string][]lspTextEdit{
							uri: {
								{
									Range: lspRange{
										Start: lspPosition{Line: rng.Start.Line, Character: 0},
										End:   lspPosition{Line: rng.Start.Line, Character: 0},
									},
									NewText: fmt.Sprintf("%slet extracted = %s\n", indent, sel),
								},
								{
									Range:   rng,
									NewText: "extracted",
								},
							},
						},
					},
				})
			}
		}
	}

	// 5. Convert `if/else` <-> `match` (`refactor.rewrite`)
	startLine := 0
	endLine := len(lines) - 1
	if filterRange {
		startLine = max(0, rng.Start.Line)
		endLine = min(len(lines)-1, rng.End.Line)
	}
	for lineIdx := startLine; lineIdx <= endLine; lineIdx++ {
		lineStr := lines[lineIdx]
		if ifIdx := strings.Index(lineStr, "if "); ifIdx >= 0 &&
			(ifIdx == 0 || lineStr[ifIdx-1] == ' ' || lineStr[ifIdx-1] == '\t' || lineStr[ifIdx-1] == '=' || lineStr[ifIdx-1] == '(') {
			thenIdx := strings.Index(lineStr[ifIdx:], " then ")
			if thenIdx > 3 {
				thenAbs := ifIdx + thenIdx
				elseIdx := strings.Index(lineStr[thenAbs:], " else ")
				if elseIdx > 6 {
					elseAbs := thenAbs + elseIdx
					condStr := strings.TrimSpace(lineStr[ifIdx+3 : thenAbs])
					thenStr := strings.TrimSpace(lineStr[thenAbs+6 : elseAbs])
					elseStr := strings.TrimSpace(lineStr[elseAbs+6:])
					if condStr != "" && thenStr != "" && elseStr != "" {
						actions = append(actions, lspCodeAction{
							Title: "Convert 'if/else' to 'match'",
							Kind:  "refactor.rewrite",
							Edit: &lspWorkspaceEdit{
								Changes: map[string][]lspTextEdit{
									uri: {
										{
											Range: lspRange{
												Start: lspPosition{Line: lineIdx, Character: utf8ByteOffsetToUTF16(lineStr, ifIdx)},
												End:   lspPosition{Line: lineIdx, Character: utf16Len(lineStr)},
											},
											NewText: fmt.Sprintf("match %s with | true -> %s | false -> %s", condStr, thenStr, elseStr),
										},
									},
								},
							},
						})
					}
				}
			}
		}
		if matchIdx := strings.Index(lineStr, "match "); matchIdx >= 0 &&
			(matchIdx == 0 || lineStr[matchIdx-1] == ' ' || lineStr[matchIdx-1] == '\t' || lineStr[matchIdx-1] == '=' || lineStr[matchIdx-1] == '(') {
			withIdx := strings.Index(lineStr[matchIdx:], " with | true -> ")
			if withIdx > 6 {
				withAbs := matchIdx + withIdx
				falseIdx := strings.Index(lineStr[withAbs:], " | false -> ")
				if falseIdx > 16 {
					falseAbs := withAbs + falseIdx
					condStr := strings.TrimSpace(lineStr[matchIdx+6 : withAbs])
					thenStr := strings.TrimSpace(lineStr[withAbs+16 : falseAbs])
					elseStr := strings.TrimSpace(lineStr[falseAbs+12:])
					if condStr != "" && thenStr != "" && elseStr != "" {
						actions = append(actions, lspCodeAction{
							Title: "Convert 'match' to 'if/else'",
							Kind:  "refactor.rewrite",
							Edit: &lspWorkspaceEdit{
								Changes: map[string][]lspTextEdit{
									uri: {
										{
											Range: lspRange{
												Start: lspPosition{Line: lineIdx, Character: utf8ByteOffsetToUTF16(lineStr, matchIdx)},
												End:   lspPosition{Line: lineIdx, Character: utf16Len(lineStr)},
											},
											NewText: fmt.Sprintf("if %s then %s else %s", condStr, thenStr, elseStr),
										},
									},
								},
							},
						})
					}
				}
			}
		}
	}

	return actions
}
