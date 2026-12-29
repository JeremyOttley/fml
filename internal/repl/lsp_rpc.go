package repl

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"strconv"
	"strings"
)

type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

type rpcResponse struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Result  any             `json:"result"`
}

type rpcErrorResponse struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Error   *rpcError       `json:"error"`
}

type rpcMessage struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method,omitempty"`
	Params  json.RawMessage `json:"params,omitempty"`
	Result  any             `json:"result,omitempty"`
	Error   any             `json:"error,omitempty"`
}

// RunLSP runs the Language Server Protocol JSON-RPC loop over in and out.
func RunLSP(in io.Reader, out io.Writer) error {
	srv := NewLSPServer(out)
	reader := bufio.NewReader(in)

	for {
		payload, err := readLSPPayload(reader)
		if err != nil {
			if err == io.EOF {
				return nil
			}
			return err
		}
		if exit := srv.HandleJSONRPC(payload); exit {
			if srv.ExitCode != 0 {
				return fmt.Errorf("LSP server exited without prior shutdown (exit code %d)", srv.ExitCode)
			}
			return nil
		}
	}
}

const maxLSPPayloadBytes = 16 << 20

func readLSPPayload(r *bufio.Reader) ([]byte, error) {
	contentLen := -1
	for {
		line, err := r.ReadString('\n')
		if err != nil {
			if err == io.EOF && len(strings.TrimSpace(line)) > 0 {
				trimmed := strings.TrimSpace(line)
				if strings.HasPrefix(trimmed, "{") {
					return []byte(trimmed), nil
				}
			}
			return nil, err
		}
		trimmed := strings.TrimSpace(line)
		if trimmed == "" {
			if contentLen >= 0 {
				break
			}
			continue
		}
		// Support raw line-delimited JSON-RPC in addition to Content-Length headers
		if contentLen < 0 && strings.HasPrefix(trimmed, "{") {
			return []byte(trimmed), nil
		}
		if strings.HasPrefix(strings.ToLower(trimmed), "content-length:") {
			valStr := strings.TrimSpace(trimmed[len("content-length:"):])
			n, err := strconv.Atoi(valStr)
			if err != nil || n < 0 {
				return nil, fmt.Errorf("invalid Content-Length header: %q", valStr)
			}
			if n > maxLSPPayloadBytes {
				return nil, fmt.Errorf("Content-Length %d exceeds limit %d", n, maxLSPPayloadBytes)
			}
			contentLen = n
		}
	}
	buf := make([]byte, contentLen)
	if _, err := io.ReadFull(r, buf); err != nil {
		return nil, err
	}
	return buf, nil
}

func hasRequestID(id json.RawMessage) bool {
	trimmed := bytes.TrimSpace(id)
	return len(trimmed) > 0 && !bytes.Equal(trimmed, []byte("null"))
}

// HandleJSONRPC processes a single JSON-RPC 2.0 request/notification payload
// and returns true if the server received an `exit` notification.
func (s *LSPServer) HandleJSONRPC(payload []byte) bool {
	s.mu.Lock()
	defer s.mu.Unlock()

	var msg rpcMessage
	if err := json.Unmarshal(payload, &msg); err != nil {
		s.sendError(json.RawMessage("null"), -32700, "parse error")
		return false
	}

	if msg.Method == "exit" {
		if s.shuttingDown {
			s.ExitCode = 0
		} else {
			s.ExitCode = 1
		}
		return true
	}

	if s.shuttingDown {
		if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32600, "invalid request: server is shutting down")
		}
		return false
	}

	switch msg.Method {
	case "initialize":
		var initParams struct {
			RootURI          string `json:"rootUri"`
			RootPath         string `json:"rootPath"`
			WorkspaceFolders []struct {
				URI string `json:"uri"`
			} `json:"workspaceFolders"`
		}
		trimmedParams := bytes.TrimSpace(msg.Params)
		if len(trimmedParams) > 0 && !bytes.Equal(trimmedParams, []byte("null")) {
			if err := json.Unmarshal(msg.Params, &initParams); err != nil {
				if hasRequestID(msg.ID) {
					s.sendError(msg.ID, -32602, "invalid params for initialize")
				}
				return false
			}
		}
		addRoot := func(p string) {
			if p == "" {
				return
			}
			for _, existing := range s.WorkspaceRoots {
				if existing == p {
					return
				}
			}
			s.WorkspaceRoots = append(s.WorkspaceRoots, p)
		}
		for _, wf := range initParams.WorkspaceFolders {
			addRoot(uriToLocalPath(wf.URI))
		}
		if initParams.RootURI != "" {
			addRoot(uriToLocalPath(initParams.RootURI))
		}
		if initParams.RootPath != "" {
			addRoot(initParams.RootPath)
		}
		s.sendResponse(msg.ID, map[string]any{
			"capabilities": map[string]any{
				"textDocumentSync":           1,
				"hoverProvider":              true,
				"definitionProvider":         true,
				"documentSymbolProvider":     true,
				"referencesProvider":         true,
				"renameProvider":             true,
				"documentFormattingProvider": true,
				"codeActionProvider":         true,
				"inlayHintProvider":          true,
				"workspaceSymbolProvider":    true,
				"foldingRangeProvider":       true,
				"callHierarchyProvider":      true,
				"documentHighlightProvider":  true,
				"selectionRangeProvider":     true,
				"documentLinkProvider": map[string]any{
					"resolveProvider": false,
				},
				"codeLensProvider": map[string]any{
					"resolveProvider": false,
				},
				"semanticTokensProvider": map[string]any{
					"legend": map[string]any{
						"tokenTypes": []string{
							"keyword",
							"type",
							"enumMember",
							"function",
							"parameter",
							"variable",
							"number",
							"string",
							"operator",
							"namespace",
							"comment",
						},
						"tokenModifiers": []string{
							"declaration",
							"readonly",
						},
					},
					"full":  true,
					"range": true,
				},
				"signatureHelpProvider": map[string]any{
					"triggerCharacters": []string{" ", "(", ","},
				},
				"completionProvider": map[string]any{
					"triggerCharacters": []string{".", " "},
				},
			},
			"serverInfo": map[string]any{
				"name":    "fml-lsp",
				"version": "1.0.0",
			},
		})

	case "initialized":
		// No response required for notification

	case "textDocument/didOpen":
		var params struct {
			TextDocument struct {
				URI     string `json:"uri"`
				Version int    `json:"version"`
				Text    string `json:"text"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			s.Docs[params.TextDocument.URI] = params.TextDocument.Text
			if s.Versions == nil {
				s.Versions = make(map[string]int)
			}
			s.Versions[params.TextDocument.URI] = params.TextDocument.Version
			s.invalidateCache(params.TextDocument.URI)
			s.analyzeAndPublishDiagnostics(params.TextDocument.URI, params.TextDocument.Text)
		}

	case "textDocument/didChange":
		var params struct {
			TextDocument struct {
				URI     string `json:"uri"`
				Version int    `json:"version"`
			} `json:"textDocument"`
			ContentChanges []struct {
				Text string `json:"text"`
			} `json:"contentChanges"`
		}
		if json.Unmarshal(msg.Params, &params) == nil && len(params.ContentChanges) > 0 {
			latest := params.ContentChanges[len(params.ContentChanges)-1].Text
			s.Docs[params.TextDocument.URI] = latest
			if s.Versions == nil {
				s.Versions = make(map[string]int)
			}
			s.Versions[params.TextDocument.URI] = params.TextDocument.Version
			s.invalidateCache(params.TextDocument.URI)
			s.analyzeAndPublishDiagnostics(params.TextDocument.URI, latest)
		}

	case "textDocument/didSave":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Text *string `json:"text,omitempty"`
		}
		if json.Unmarshal(msg.Params, &params) == nil && params.TextDocument.URI != "" {
			if params.Text != nil {
				s.Docs[params.TextDocument.URI] = *params.Text
			}
			s.invalidateCache(params.TextDocument.URI)
			if text, ok := s.Docs[params.TextDocument.URI]; ok {
				s.analyzeAndPublishDiagnostics(params.TextDocument.URI, text)
			}
		}

	case "textDocument/didClose":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(msg.Params, &params) == nil && params.TextDocument.URI != "" {
			delete(s.Docs, params.TextDocument.URI)
			delete(s.Versions, params.TextDocument.URI)
			s.invalidateCache(params.TextDocument.URI)
			s.sendNotification("textDocument/publishDiagnostics", map[string]any{
				"uri":         params.TextDocument.URI,
				"diagnostics": make([]lspDiagnostic, 0),
			})
		}

	case "textDocument/hover":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Position lspPosition `json:"position"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			hoverMD := s.computeHover(params.TextDocument.URI, params.Position)
			if hoverMD == "" {
				s.sendResponse(msg.ID, nil)
			} else {
				s.sendResponse(msg.ID, map[string]any{
					"contents": map[string]any{
						"kind":  "markdown",
						"value": hoverMD,
					},
				})
			}
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/hover")
		}

	case "textDocument/definition":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Position lspPosition `json:"position"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			loc := s.computeDefinition(params.TextDocument.URI, params.Position)
			if loc == nil {
				s.sendResponse(msg.ID, nil)
			} else {
				s.sendResponse(msg.ID, loc)
			}
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/definition")
		}

	case "textDocument/documentSymbol":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			syms := s.computeDocumentSymbols(params.TextDocument.URI)
			s.sendResponse(msg.ID, syms)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/documentSymbol")
		}

	case "textDocument/completion":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Position lspPosition `json:"position"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			items := s.computeCompletion(params.TextDocument.URI, params.Position)
			s.sendResponse(msg.ID, items)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/completion")
		}

	case "textDocument/references":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Position lspPosition `json:"position"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			locs := s.computeReferences(params.TextDocument.URI, params.Position)
			s.sendResponse(msg.ID, locs)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/references")
		}

	case "textDocument/rename":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Position lspPosition `json:"position"`
			NewName  string      `json:"newName"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			if !isValidFMLIdentifier(params.NewName) {
				if hasRequestID(msg.ID) {
					s.sendError(msg.ID, -32602, fmt.Sprintf("invalid rename identifier: %q", params.NewName))
				}
				break
			}
			edit := s.computeRename(params.TextDocument.URI, params.Position, params.NewName)
			if edit == nil {
				s.sendResponse(msg.ID, nil)
			} else {
				s.sendResponse(msg.ID, edit)
			}
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/rename")
		}

	case "textDocument/formatting":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			edits := s.computeFormatting(params.TextDocument.URI)
			s.sendResponse(msg.ID, edits)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/formatting")
		}

	case "textDocument/signatureHelp":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Position lspPosition `json:"position"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			sigHelp := s.computeSignatureHelp(params.TextDocument.URI, params.Position)
			if sigHelp == nil {
				s.sendResponse(msg.ID, nil)
			} else {
				s.sendResponse(msg.ID, sigHelp)
			}
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/signatureHelp")
		}

	case "textDocument/codeAction":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Range lspRange `json:"range"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			actions := s.computeCodeActions(params.TextDocument.URI, params.Range)
			s.sendResponse(msg.ID, actions)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/codeAction")
		}

	case "textDocument/inlayHint":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Range lspRange `json:"range"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			hints := s.computeInlayHints(params.TextDocument.URI, params.Range)
			s.sendResponse(msg.ID, hints)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/inlayHint")
		}

	case "workspace/symbol":
		var params struct {
			Query string `json:"query"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			syms := s.computeWorkspaceSymbols(params.Query)
			s.sendResponse(msg.ID, syms)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for workspace/symbol")
		}

	case "textDocument/semanticTokens/full":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			toks := s.computeSemanticTokens(params.TextDocument.URI)
			s.sendResponse(msg.ID, toks)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/semanticTokens/full")
		}

	case "textDocument/semanticTokens/range":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Range lspRange `json:"range"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			toks := s.computeSemanticTokensRange(params.TextDocument.URI, params.Range)
			s.sendResponse(msg.ID, toks)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/semanticTokens/range")
		}

	case "textDocument/codeLens":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			lenses := s.computeCodeLenses(params.TextDocument.URI)
			s.sendResponse(msg.ID, lenses)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/codeLens")
		}

	case "textDocument/foldingRange":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			ranges := s.computeFoldingRanges(params.TextDocument.URI)
			s.sendResponse(msg.ID, ranges)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/foldingRange")
		}

	case "textDocument/prepareCallHierarchy":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Position lspPosition `json:"position"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			items := s.computePrepareCallHierarchy(params.TextDocument.URI, params.Position)
			s.sendResponse(msg.ID, items)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/prepareCallHierarchy")
		}

	case "callHierarchy/incomingCalls":
		var params struct {
			Item lspCallHierarchyItem `json:"item"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			calls := s.computeIncomingCalls(params.Item)
			s.sendResponse(msg.ID, calls)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for callHierarchy/incomingCalls")
		}

	case "callHierarchy/outgoingCalls":
		var params struct {
			Item lspCallHierarchyItem `json:"item"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			calls := s.computeOutgoingCalls(params.Item)
			s.sendResponse(msg.ID, calls)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for callHierarchy/outgoingCalls")
		}

	case "textDocument/documentHighlight":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Position lspPosition `json:"position"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			highlights := s.computeDocumentHighlights(params.TextDocument.URI, params.Position)
			s.sendResponse(msg.ID, highlights)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/documentHighlight")
		}

	case "textDocument/selectionRange":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Positions []lspPosition `json:"positions"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			selRanges := s.computeSelectionRanges(params.TextDocument.URI, params.Positions)
			s.sendResponse(msg.ID, selRanges)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/selectionRange")
		}

	case "textDocument/documentLink":
		var params struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(msg.Params, &params) == nil {
			links := s.computeDocumentLinks(params.TextDocument.URI)
			s.sendResponse(msg.ID, links)
		} else if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32602, "invalid params for textDocument/documentLink")
		}

	case "shutdown":
		s.shuttingDown = true
		if hasRequestID(msg.ID) {
			s.sendResponse(msg.ID, nil)
		}

	default:
		if hasRequestID(msg.ID) {
			s.sendError(msg.ID, -32601, fmt.Sprintf("method not found: %s", msg.Method))
		}
	}
	return false
}

func (s *LSPServer) sendResponse(id json.RawMessage, result any) {
	if !hasRequestID(id) {
		return
	}
	resp := rpcResponse{
		JSONRPC: "2.0",
		ID:      id,
		Result:  result,
	}
	s.writeFrame(resp)
}

func (s *LSPServer) sendError(id json.RawMessage, code int, message string) {
	if len(bytes.TrimSpace(id)) == 0 {
		id = json.RawMessage("null")
	}
	resp := rpcErrorResponse{
		JSONRPC: "2.0",
		ID:      id,
		Error: &rpcError{
			Code:    code,
			Message: message,
		},
	}
	s.writeFrame(resp)
}

func (s *LSPServer) sendNotification(method string, params any) {
	rawParams, _ := json.Marshal(params)
	notif := rpcMessage{
		JSONRPC: "2.0",
		Method:  method,
		Params:  rawParams,
	}
	s.writeFrame(notif)
}

func (s *LSPServer) writeFrame(msg any) {
	if s.Out == nil {
		return
	}
	var bodyBuf bytes.Buffer
	enc := json.NewEncoder(&bodyBuf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(msg); err != nil {
		return
	}
	body := bytes.TrimRight(bodyBuf.Bytes(), "\n")
	var frame bytes.Buffer
	fmt.Fprintf(&frame, "Content-Length: %d\r\n\r\n", len(body))
	frame.Write(body)
	_, _ = s.Out.Write(frame.Bytes())
}
