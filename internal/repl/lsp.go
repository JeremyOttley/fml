package repl

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"unicode/utf8"

	"fml/internal/ast"
	"fml/internal/lexer"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

// LSPServer implements a zero-dependency Language Server Protocol (JSON-RPC 2.0)
// endpoint for FML. It provides diagnostics (`textDocument/publishDiagnostics`)
// and type hover (`textDocument/hover`).
// The server reads Content-Length frames, parses the buffer into a flat Arena,
// checks types, and maps cursor positions to the 16-byte Token slice.
type LSPServer struct {
	mu                 sync.Mutex
	Docs               map[string]string
	Versions           map[string]int
	WorkspaceRoots     []string
	cache              map[string]*lspDocAnalysis
	diskCache          map[string]*diskSymbolCacheEntry
	diskDocCache       map[string]*diskDocCacheEntry
	projectPathsCache  map[string]*projectPathsCacheEntry
	projectCacheGen    uint64
	modResolveCache    map[modResolveKey]*modResolveCacheEntry
	dirFMLCache        map[string]*dirFMLCacheEntry
	workspaceWalkCache *workspaceWalkCacheEntry
	shuttingDown       bool
	ExitCode           int
	CacheHits          int
	CacheMisses        int
	Out                io.Writer
}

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

type lspPosition struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

type lspRange struct {
	Start lspPosition `json:"start"`
	End   lspPosition `json:"end"`
}

type lspDiagnostic struct {
	Range    lspRange `json:"range"`
	Severity int      `json:"severity"`
	Source   string   `json:"source"`
	Message  string   `json:"message"`
}

type lspLocation struct {
	URI   string   `json:"uri"`
	Range lspRange `json:"range"`
}

type lspDocumentSymbol struct {
	Name           string   `json:"name"`
	Detail         string   `json:"detail,omitempty"`
	Kind           int      `json:"kind"`
	Range          lspRange `json:"range"`
	SelectionRange lspRange `json:"selectionRange"`
}

type lspCompletionItem struct {
	Label         string `json:"label"`
	Kind          int    `json:"kind"`
	Detail        string `json:"detail,omitempty"`
	Documentation string `json:"documentation,omitempty"`
	SortText      string `json:"sortText,omitempty"`
}

type lspTextEdit struct {
	Range   lspRange `json:"range"`
	NewText string   `json:"newText"`
}

type lspWorkspaceEdit struct {
	Changes map[string][]lspTextEdit `json:"changes"`
}

type lspParameterInformation struct {
	Label string `json:"label"`
}

type lspSignatureInformation struct {
	Label           string                    `json:"label"`
	Parameters      []lspParameterInformation `json:"parameters,omitempty"`
	ActiveParameter int                       `json:"activeParameter"`
}

type lspSignatureHelp struct {
	Signatures      []lspSignatureInformation `json:"signatures"`
	ActiveSignature int                       `json:"activeSignature"`
	ActiveParameter int                       `json:"activeParameter"`
}

type lspCodeAction struct {
	Title string            `json:"title"`
	Kind  string            `json:"kind"`
	Edit  *lspWorkspaceEdit `json:"edit,omitempty"`
}

type lspInlayHint struct {
	Position    lspPosition `json:"position"`
	Label       string      `json:"label"`
	Kind        int         `json:"kind,omitempty"`
	PaddingLeft bool        `json:"paddingLeft,omitempty"`
}

type lspWorkspaceSymbol struct {
	Name          string      `json:"name"`
	Kind          int         `json:"kind"`
	ContainerName string      `json:"containerName,omitempty"`
	Location      lspLocation `json:"location"`
}

type lspSemanticTokens struct {
	Data []int `json:"data"`
}

type lspCommand struct {
	Title     string `json:"title"`
	Command   string `json:"command"`
	Arguments []any  `json:"arguments,omitempty"`
}

type lspCodeLens struct {
	Range   lspRange    `json:"range"`
	Command *lspCommand `json:"command,omitempty"`
}

type lspFoldingRange struct {
	StartLine int    `json:"startLine"`
	EndLine   int    `json:"endLine"`
	Kind      string `json:"kind,omitempty"`
}

type lspCallHierarchyItem struct {
	Name           string   `json:"name"`
	Kind           int      `json:"kind"`
	Detail         string   `json:"detail,omitempty"`
	URI            string   `json:"uri"`
	Range          lspRange `json:"range"`
	SelectionRange lspRange `json:"selectionRange"`
}

type lspCallHierarchyIncomingCall struct {
	From       lspCallHierarchyItem `json:"from"`
	FromRanges []lspRange           `json:"fromRanges"`
}

type lspCallHierarchyOutgoingCall struct {
	To         lspCallHierarchyItem `json:"to"`
	FromRanges []lspRange           `json:"fromRanges"`
}

type lspDocumentHighlight struct {
	Range lspRange `json:"range"`
	Kind  int      `json:"kind,omitempty"`
}

type lspSelectionRange struct {
	Range  lspRange           `json:"range"`
	Parent *lspSelectionRange `json:"parent,omitempty"`
}

type lspDocumentLink struct {
	Range   lspRange `json:"range"`
	Target  string   `json:"target,omitempty"`
	Tooltip string   `json:"tooltip,omitempty"`
}

// NewLSPServer initializes an in-memory LSP server writing responses to out.
func NewLSPServer(out io.Writer) *LSPServer {
	return &LSPServer{
		Docs: make(map[string]string),
		Out:  out,
	}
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

var diagLineColRe = regexp.MustCompile(`line (\d+)(?:, col |:)(\d+)`)

func utf16RuneLen(r rune) int {
	if r >= 0x10000 {
		return 2
	}
	return 1
}

func utf16Len(s string) int {
	n := 0
	for _, r := range s {
		n += utf16RuneLen(r)
	}
	return n
}

func utf16LenBytes(b []byte) int {
	n := 0
	for len(b) > 0 {
		if b[0] < utf8.RuneSelf {
			n++
			b = b[1:]
			continue
		}
		r, size := utf8.DecodeRune(b)
		n += utf16RuneLen(r)
		b = b[size:]
	}
	return n
}

func utf8ByteOffsetToUTF16(line string, byteOff int) int {
	if byteOff <= 0 {
		return 0
	}
	if byteOff > len(line) {
		byteOff = len(line)
	}
	return utf16Len(line[:byteOff])
}

func utf16ColToUTF8ByteOffset(line string, utf16Col int) int {
	if utf16Col <= 0 {
		return 0
	}
	u16 := 0
	for i, r := range line {
		rLen := utf16RuneLen(r)
		if u16+rLen > utf16Col {
			return i
		}
		u16 += rLen
	}
	return len(line)
}

func utf16ColToUTF8ByteOffsetBytes(line []byte, utf16Col int) int {
	if utf16Col <= 0 {
		return 0
	}
	u16 := 0
	for i := 0; i < len(line); {
		if line[i] < utf8.RuneSelf {
			if u16+1 > utf16Col {
				return i
			}
			u16++
			i++
			continue
		}
		r, sz := utf8.DecodeRune(line[i:])
		rLen := utf16RuneLen(r)
		if u16+rLen > utf16Col {
			return i
		}
		u16 += rLen
		i += sz
	}
	return len(line)
}

// lexerColToUTF16 converts a 1-based lexer column (UTF-8 bytes, with tab advancing by 4)
// on line into a 0-based UTF-16 code unit offset.
func lexerColToUTF16(line string, lexCol int) int {
	if lexCol <= 1 {
		return 0
	}
	curLex := 1
	u16 := 0
	for _, r := range line {
		if curLex >= lexCol {
			return u16
		}
		if r == '\t' {
			curLex += 4
			u16++
		} else {
			curLex += utf8.RuneLen(r)
			u16 += utf16RuneLen(r)
		}
	}
	return u16
}

// posToByteOffset converts a 0-based LSP UTF-16 position to a byte offset in src.
func posToByteOffset(src []byte, pos lspPosition) (int, bool) {
	if pos.Line < 0 || pos.Character < 0 {
		return 0, false
	}
	lineStart := 0
	curLine := 0
	for curLine < pos.Line {
		nl := bytes.IndexByte(src[lineStart:], '\n')
		if nl < 0 {
			return 0, false
		}
		lineStart += nl + 1
		curLine++
	}
	lineEnd := len(src)
	if nl := bytes.IndexByte(src[lineStart:], '\n'); nl >= 0 {
		lineEnd = lineStart + nl
	}
	return lineStart + utf16ColToUTF8ByteOffsetBytes(src[lineStart:lineEnd], pos.Character), true
}

func tokenSpanUTF16(src []byte, tk token.Token, fallbackText string) lspRange {
	line := max(0, int(tk.Line)-1)
	if len(src) > 0 && int(tk.Start) <= len(src) && int(tk.End) <= len(src) && tk.Start <= tk.End {
		startOff := int(tk.Start)
		endOff := int(tk.End)
		lineStart := bytes.LastIndexByte(src[:startOff], '\n') + 1
		startChar := utf16LenBytes(src[lineStart:startOff])
		tokBytes := src[startOff:endOff]
		if bytes.IndexByte(tokBytes, '\n') < 0 {
			spanU16 := utf16LenBytes(tokBytes)
			if spanU16 == 0 && fallbackText != "" {
				spanU16 = utf16Len(fallbackText)
			}
			return lspRange{
				Start: lspPosition{Line: line, Character: startChar},
				End:   lspPosition{Line: line, Character: startChar + spanU16},
			}
		}
		newlines := bytes.Count(tokBytes, []byte{'\n'})
		lastNL := bytes.LastIndexByte(tokBytes, '\n')
		endChar := utf16LenBytes(tokBytes[lastNL+1:])
		return lspRange{
			Start: lspPosition{Line: line, Character: startChar},
			End:   lspPosition{Line: line + newlines, Character: endChar},
		}
	}
	col := max(0, int(tk.Col)-1)
	spanU16 := utf16Len(fallbackText)
	return lspRange{
		Start: lspPosition{Line: line, Character: col},
		End:   lspPosition{Line: line, Character: col + spanU16},
	}
}

func isValidFMLIdentifier(name string) bool {
	if name == "" || name == "_" || strings.TrimSpace(name) != name {
		return false
	}
	src := []byte(name)
	l := lexer.New(src, nil)
	toks := l.ScanRaw()
	var realToks []token.Token
	for _, tk := range toks {
		if tk.Kind == token.TokenEOF || tk.Kind == token.TokenIndent || tk.Kind == token.TokenDedent || tk.Kind == token.TokenSemi {
			continue
		}
		realToks = append(realToks, tk)
	}
	if len(realToks) != 1 || realToks[0].Kind != token.TokenIdent {
		return false
	}
	return int(realToks[0].Start) == 0 && int(realToks[0].End) == len(src)
}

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

func (e *lspDocAnalysis) getLineStarts() []int {
	if e == nil || e.parser == nil {
		return nil
	}
	if e.lineStarts != nil {
		return e.lineStarts
	}
	src := e.parser.Source()
	starts := make([]int, 1, 16)
	starts[0] = 0
	for off := 0; off < len(src); {
		nl := bytes.IndexByte(src[off:], '\n')
		if nl < 0 {
			break
		}
		off += nl + 1
		starts = append(starts, off)
	}
	e.lineStarts = starts
	return starts
}

func (e *lspDocAnalysis) posToByteOffset(pos lspPosition) (int, bool) {
	if e == nil || e.parser == nil || pos.Line < 0 || pos.Character < 0 {
		return 0, false
	}
	starts := e.getLineStarts()
	if pos.Line >= len(starts) {
		return 0, false
	}
	src := e.parser.Source()
	lineStart := starts[pos.Line]
	lineEnd := len(src)
	if pos.Line+1 < len(starts) {
		lineEnd = starts[pos.Line+1] - 1
	}
	return lineStart + utf16ColToUTF8ByteOffsetBytes(src[lineStart:lineEnd], pos.Character), true
}

func tokenAtByteOffset(p *parser.Parser, targetLine uint16, targetByte int) (int, string) {
	toks := p.Tokens()
	src := p.Source()
	if len(toks) == 0 {
		return -1, ""
	}
	// Tokens are monotonically ordered by Start byte offset; binary search for the first token with Start > targetByte.
	upper := sort.Search(len(toks), func(i int) bool {
		return int(toks[i].Start) > targetByte
	})
	// Walk backward across tokens on targetLine whose End (or Start+1) can reach targetByte.
	startIdx := upper
	for startIdx > 0 {
		tk := toks[startIdx-1]
		if tk.Line < targetLine {
			break
		}
		if tk.Kind > token.TokenSemi {
			end := int(tk.End)
			if end <= int(tk.Start) {
				end = int(tk.Start) + 1
			}
			if end < targetByte {
				break
			}
		}
		startIdx--
	}

	tokIdx := -1
	var symName string
	fallbackIdent := false
	for i := startIdx; i < upper; i++ {
		tk := toks[i]
		if tk.Kind <= token.TokenSemi || tk.Line != targetLine {
			continue
		}
		start := int(tk.Start)
		end := int(tk.End)
		if end <= start {
			end = start + 1
		}
		if targetByte >= start && targetByte < end {
			return i, string(tk.Slice(src))
		}
		if targetByte == end {
			if tokIdx == -1 || (!fallbackIdent && tk.Kind == token.TokenIdent) {
				tokIdx = i
				symName = string(tk.Slice(src))
				fallbackIdent = tk.Kind == token.TokenIdent
			}
		}
	}
	return tokIdx, symName
}

// tokenAtPosition resolves the token index and lexeme at pos (UTF-16 coordinates),
// preferring strict interior hits over end-of-token boundaries so punctuation like '('
// does not shadow an immediately following identifier.
func tokenAtPosition(p *parser.Parser, pos lspPosition) (int, string) {
	src := p.Source()
	targetByte, ok := posToByteOffset(src, pos)
	if !ok {
		return -1, ""
	}
	return tokenAtByteOffset(p, uint16(pos.Line+1), targetByte)
}

func (e *lspDocAnalysis) tokenAtPosition(pos lspPosition) (int, string) {
	targetByte, ok := e.posToByteOffset(pos)
	if !ok {
		return -1, ""
	}
	return tokenAtByteOffset(e.parser, uint16(pos.Line+1), targetByte)
}

func (e *lspDocAnalysis) ensureHoverIndex() {
	if e == nil || e.hoverReady || e.parser == nil || e.checker == nil {
		return
	}
	p := e.parser
	chk := e.checker
	tokCount := len(p.Tokens())
	byTok := make([]ast.NodeID, tokCount)
	bySym := make(map[token.StringID]ast.NodeID)
	nodeTypesLen := len(chk.NodeTypes)

	for id := 1; id < len(p.Arena.Nodes) && id < nodeTypesLen; id++ {
		if chk.NodeTypes[id] == types.NoType {
			continue
		}
		n := p.Arena.Nodes[id]
		if int(n.TokenIdx) < tokCount && byTok[n.TokenIdx] == ast.NoNode {
			byTok[n.TokenIdx] = ast.NodeID(id)
		}
		if n.Data != 0 && (n.Kind == ast.KindLet || n.Kind == ast.KindLetRec || n.Kind == ast.KindLetMutable) {
			sid := token.StringID(n.Data)
			if _, exists := bySym[sid]; !exists {
				bySym[sid] = ast.NodeID(id)
			}
		}
	}
	e.hoverByTok = byTok
	e.hoverBySym = bySym
	e.hoverReady = true
}

func (s *LSPServer) computeHover(uri string, pos lspPosition) string {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil || entry.checker == nil {
		return ""
	}
	p := entry.parser
	chk := entry.checker

	tokIdx, symName := entry.tokenAtPosition(pos)
	entry.ensureHoverIndex()

	// 1. Check if an AST node directly references tokIdx and has an inferred type (O(1))
	if tokIdx >= 0 && tokIdx < len(entry.hoverByTok) {
		if id := entry.hoverByTok[tokIdx]; id != ast.NoNode {
			n := p.Arena.Nodes[id]
			tyStr := chk.Types.Format(chk.NodeTypes[id])
			if n.Data != 0 && (n.Kind == ast.KindLet || n.Kind == ast.KindLetRec || n.Kind == ast.KindLetMutable || n.Kind == ast.KindIdent) {
				name := p.Arena.Strings.String(token.StringID(n.Data))
				return fmt.Sprintf("```fml\nval %s : %s\n```", name, tyStr)
			}
			return fmt.Sprintf("```fml\n%s\n```", tyStr)
		}
	}

	// 2. Fallback: find symbol by name in top-level declarations or global scope (O(1)).
	if symName != "" {
		if symID, ok := p.Arena.Strings.LookupString(symName); ok {
			if id, found := entry.hoverBySym[symID]; found {
				return fmt.Sprintf("```fml\nval %s : %s\n```", symName, chk.Types.Format(chk.NodeTypes[id]))
			}
			if len(chk.Scopes) > 0 {
				if b, found := chk.Scopes[0][symID]; found {
					return fmt.Sprintf("```fml\nval %s : %s\n```", symName, chk.Types.Format(b.Scheme.Body))
				}
			}
		}
	}
	return ""
}

func tokenRangeForDecl(p *parser.Parser, startTokIdx int, symName string) lspRange {
	toks := p.Tokens()
	if startTokIdx < 0 || startTokIdx >= len(toks) {
		return lspRange{}
	}
	chosen := toks[startTokIdx]
	for i := startTokIdx; i < len(toks) && i <= startTokIdx+5; i++ {
		if string(toks[i].Slice(p.Source())) == symName {
			chosen = toks[i]
			break
		}
	}
	return tokenSpanUTF16(p.Source(), chosen, symName)
}

func isDeclarationNode(k ast.NodeKind) bool {
	switch k {
	case ast.KindLet, ast.KindLetRec, ast.KindLetMutable,
		ast.KindRecordType, ast.KindDUType, ast.KindDUCase,
		ast.KindTypeAlias, ast.KindExceptionDecl, ast.KindValDecl,
		ast.KindActivePattern, ast.KindLambda, ast.KindModule, ast.KindSig,
		ast.KindFunctor, ast.KindClass, ast.KindInterface, ast.KindMember,
		ast.KindTypeExt, ast.KindNamespace:
		return true
	default:
		return false
	}
}

func (s *LSPServer) computeDefinition(uri string, pos lspPosition) *lspLocation {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return nil
	}
	p := entry.parser

	tokIdx, symName := tokenAtPosition(p, pos)
	if symName == "" {
		return nil
	}

	// 1. Lexical scope index resolution (handles shadowing and exact binding sites)
	if entry.scopes != nil && tokIdx >= 0 {
		// Clicking on `open ModName` navigates to the opened file
		if modName, ok := entry.scopes.openTokToMod[tokIdx]; ok {
			if tURI, _ := s.findModuleDocAnalysis(uri, modName); tURI != "" {
				return &lspLocation{URI: tURI}
			}
		}
		if d, ok := entry.scopes.declByTok[tokIdx]; ok {
			return &lspLocation{URI: uri, Range: d.rng}
		}
		if d, ok := entry.scopes.refToDecl[tokIdx]; ok {
			return &lspLocation{URI: uri, Range: d.rng}
		}
		// Cross-file `open` or qualified `Mod.member` resolution
		if tURI, tDecl, _ := s.resolveCrossFileDecl(uri, entry, tokIdx, symName); tDecl != nil {
			return &lspLocation{URI: tURI, Range: tDecl.rng}
		}
	}

	// 2. Fallback AST declaration search for non-lexical constructs
	symID := p.Arena.Strings.InternString(symName)
	bestNodeIdx := -1
	bestTokIdx := -1
	fallbackNodeIdx := -1
	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		if !isDeclarationNode(n.Kind) || token.StringID(n.Data) != symID {
			continue
		}
		if fallbackNodeIdx == -1 {
			fallbackNodeIdx = id
		}
		if int(n.TokenIdx) <= tokIdx && int(n.TokenIdx) >= bestTokIdx {
			bestTokIdx = int(n.TokenIdx)
			bestNodeIdx = id
		}
	}
	if bestNodeIdx == -1 {
		bestNodeIdx = fallbackNodeIdx
	}
	if bestNodeIdx == -1 {
		return nil
	}
	declNode := p.Arena.Nodes[bestNodeIdx]
	return &lspLocation{
		URI:   uri,
		Range: tokenRangeForDecl(p, int(declNode.TokenIdx), symName),
	}
}

func (s *LSPServer) computeDocumentSymbols(uri string) []lspDocumentSymbol {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return nil
	}
	p, root, chk := entry.parser, entry.root, entry.checker

	var stmts []uint32
	rootNode := p.Arena.Get(root)
	if rootNode.Kind == ast.KindProgram || rootNode.Kind == ast.KindBlock {
		stmts = p.Arena.ExtraSlice(rootNode.Left, rootNode.Right)
	} else {
		stmts = []uint32{uint32(root)}
	}

	out := make([]lspDocumentSymbol, 0, len(stmts))
	for _, rawID := range stmts {
		id := ast.NodeID(rawID)
		n := p.Arena.Get(id)
		if n.Data == 0 {
			continue
		}
		var symKind int
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable:
			symKind = 13 // Variable
			if n.Op == 0 && ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
				symKind = 12 // Function
			}
		case ast.KindRecordType, ast.KindTypeAlias:
			symKind = 23 // Struct
		case ast.KindDUType:
			symKind = 10 // Enum
		case ast.KindExceptionDecl:
			symKind = 22 // EnumMember
		case ast.KindModule, ast.KindFunctor:
			symKind = 2 // Module
		case ast.KindNamespace:
			symKind = 3 // Namespace
		case ast.KindClass, ast.KindTypeExt:
			symKind = 5 // Class
		case ast.KindSig, ast.KindInterface:
			symKind = 11 // Interface
		case ast.KindValDecl:
			symKind = 13 // Variable
			if ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindTypeArrow {
				symKind = 12 // Function
			}
		case ast.KindActivePattern:
			symKind = 12 // Function
		default:
			continue
		}

		name := p.Arena.Strings.String(token.StringID(n.Data))
		var detail string
		if chk != nil && int(id) < len(chk.NodeTypes) && chk.NodeTypes[id] != types.NoType {
			detail = chk.Types.Format(chk.NodeTypes[id])
		}
		rng := tokenRangeForDecl(p, int(n.TokenIdx), name)
		out = append(out, lspDocumentSymbol{
			Name:           name,
			Detail:         detail,
			Kind:           symKind,
			Range:          rng,
			SelectionRange: rng,
		})
	}
	return out
}

var (
	dotCompletionRe   = regexp.MustCompile(`([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z0-9_]*)$`)
	identCompletionRe = regexp.MustCompile(`([A-Za-z_][A-Za-z0-9_]*)$`)
)

// computeCompletion is implemented in lsp_ide.go.

func (s *LSPServer) computeReferences(uri string, pos lspPosition) []lspLocation {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return nil
	}
	p := entry.parser

	tokIdx, symName := tokenAtPosition(p, pos)
	if symName == "" {
		return nil
	}

	// 1. Lexically-scoped references (plus cross-file references for exported symbols)
	if entry.scopes != nil && tokIdx >= 0 {
		var ownerURI string
		var ownerDecl *lexicalDecl
		var ownerEntry *lspDocAnalysis

		if d, ok := entry.scopes.declByTok[tokIdx]; ok {
			ownerURI, ownerDecl, ownerEntry = uri, d, entry
		} else if d, ok := entry.scopes.refToDecl[tokIdx]; ok {
			ownerURI, ownerDecl, ownerEntry = uri, d, entry
		} else if tURI, tDecl, tEntry := s.resolveCrossFileDecl(uri, entry, tokIdx, symName); tDecl != nil {
			ownerURI, ownerDecl, ownerEntry = tURI, tDecl, tEntry
		}

		if ownerDecl != nil && ownerEntry != nil && ownerEntry.scopes != nil {
			var locs []lspLocation
			ownerToks := ownerEntry.parser.Tokens()
			ownerSrc := ownerEntry.parser.Source()
			for _, ti := range ownerEntry.scopes.refsByDecl[ownerDecl.id] {
				locs = append(locs, lspLocation{
					URI:   ownerURI,
					Range: tokenIdxRange(ownerSrc, ownerToks, ti, ownerDecl.name),
				})
			}
			// If symbol is top-level or inside a module, also gather cross-file references
			// from other open workspace documents that `open` or qualify this module.
			if ownerDecl.isTopLevel || ownerDecl.moduleName != "" {
				ownerStem := strings.ToLower(docURIModuleStem(ownerURI))
				var otherURIs []string
				for u := range s.Docs {
					if u != ownerURI {
						otherURIs = append(otherURIs, u)
					}
				}
				sort.Strings(otherURIs)
				for _, otherURI := range otherURIs {
					other := s.getDocAnalysis(otherURI)
					if other == nil || other.parseErr != nil || other.scopes == nil {
						continue
					}
					otherToks := other.parser.Tokens()
					otherSrc := other.parser.Source()
					opened := false
					for _, mod := range other.scopes.opens {
						if strings.ToLower(mod) == ownerStem || (ownerDecl.moduleName != "" && mod == ownerDecl.moduleName) {
							opened = true
							break
						}
					}
					if opened {
						for _, ti := range other.scopes.unresolvedRefs[ownerDecl.name] {
							locs = append(locs, lspLocation{
								URI:   otherURI,
								Range: tokenIdxRange(otherSrc, otherToks, ti, ownerDecl.name),
							})
						}
					}
					for qual, tokIdxs := range other.scopes.qualRefs {
						parts := strings.SplitN(qual, ".", 2)
						if len(parts) == 2 && parts[1] == ownerDecl.name &&
							(strings.ToLower(parts[0]) == ownerStem || (ownerDecl.moduleName != "" && parts[0] == ownerDecl.moduleName)) {
							for _, ti := range tokIdxs {
								locs = append(locs, lspLocation{
									URI:   otherURI,
									Range: tokenIdxRange(otherSrc, otherToks, ti, ownerDecl.name),
								})
							}
						}
					}
				}
			}
			return locs
		}
	}

	// 2. Fallback token scan for builtins or non-lexical tokens
	var locs []lspLocation
	src := p.Source()
	for _, tk := range p.Tokens() {
		if tk.Kind != token.TokenIdent {
			continue
		}
		if string(tk.Slice(src)) != symName {
			continue
		}
		locs = append(locs, lspLocation{
			URI:   uri,
			Range: tokenSpanUTF16(src, tk, symName),
		})
	}
	return locs
}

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

// computeSignatureHelp is implemented in lsp_ide.go.

func splitCallTokens(s string) []string {
	var out []string
	var cur strings.Builder
	depth := 0
	inStr := false
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if ch == '"' && (i == 0 || s[i-1] != '\\') {
			inStr = !inStr
			cur.WriteByte(ch)
			continue
		}
		if inStr {
			cur.WriteByte(ch)
			continue
		}
		if ch == '(' || ch == '[' || ch == '{' {
			depth++
			cur.WriteByte(ch)
			continue
		}
		if ch == ')' || ch == ']' || ch == '}' {
			if depth > 0 {
				depth--
			}
			cur.WriteByte(ch)
			continue
		}
		if (ch == ' ' || ch == '\t') && depth == 0 {
			if cur.Len() > 0 {
				out = append(out, cur.String())
				cur.Reset()
			}
			continue
		}
		cur.WriteByte(ch)
	}
	if cur.Len() > 0 {
		out = append(out, cur.String())
	}
	return out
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

func (s *LSPServer) computeFoldingRanges(uri string) []lspFoldingRange {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil || entry.root == ast.NoNode {
		return []lspFoldingRange{}
	}
	p := entry.parser
	bounds := entry.getLineBounds()

	type linePair struct {
		start int
		end   int
	}
	seen := make(map[linePair]bool)
	var out []lspFoldingRange

	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindMatch,
			ast.KindTryWith, ast.KindTryFinally, ast.KindCompExpr, ast.KindSeq,
			ast.KindModule, ast.KindFunctor, ast.KindSig, ast.KindRecordType,
			ast.KindDUType, ast.KindClass, ast.KindInterface, ast.KindObjExpr,
			ast.KindTypeExt, ast.KindWhile, ast.KindForIn, ast.KindForTo:
			minLine, maxLine := int(bounds[id].min), int(bounds[id].max)
			if maxLine > minLine && minLine >= 0 {
				pair := linePair{start: minLine, end: maxLine}
				if !seen[pair] {
					seen[pair] = true
					out = append(out, lspFoldingRange{
						StartLine: minLine,
						EndLine:   maxLine,
						Kind:      "region",
					})
				}
			}
		}
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].StartLine != out[j].StartLine {
			return out[i].StartLine < out[j].StartLine
		}
		return out[i].EndLine < out[j].EndLine
	})
	if out == nil {
		return []lspFoldingRange{}
	}
	return out
}

func mergeIntBounds(minV, maxV, cMin, cMax int32) (int32, int32) {
	if cMin >= 0 {
		if minV < 0 || cMin < minV {
			minV = cMin
		}
		if cMax > maxV {
			maxV = cMax
		}
	}
	return minV, maxV
}

type lineBoundsComputer struct {
	arena  *ast.Arena
	toks   []token.Token
	bounds []nodeIntBounds
	state  []uint8 // 0=unvisited, 1=visiting, 2=done
}

func (c *lineBoundsComputer) visit(id ast.NodeID) (int32, int32) {
	if id == ast.NoNode || int(id) >= len(c.arena.Nodes) {
		return -1, -1
	}
	switch c.state[id] {
	case 2:
		b := c.bounds[id]
		return b.min, b.max
	case 1:
		return -1, -1
	}
	c.state[id] = 1
	n := c.arena.Nodes[id]
	minL, maxL := int32(-1), int32(-1)
	if n.Kind != ast.KindProgram && n.Kind != ast.KindBlock &&
		(n.TokenIdx > 0 || id == 1) && int(n.TokenIdx) < len(c.toks) && c.toks[n.TokenIdx].Line > 0 {
		l := int32(c.toks[n.TokenIdx].Line) - 1
		minL, maxL = l, l
	}

	switch n.Kind {
	case ast.KindIdent, ast.KindOpen:
		// Leaf node (Ident Left/Right may carry non-NodeID payloads on functor params;
		// Open Left points to an imported external module).
	case ast.KindProgram, ast.KindBlock, ast.KindTuple, ast.KindList, ast.KindArray,
		ast.KindRecordLit, ast.KindRecordType, ast.KindDUType, ast.KindPatTuple,
		ast.KindPatList, ast.KindPatRecord, ast.KindTypeTuple,
		ast.KindSig, ast.KindInterpolatedString, ast.KindActivePattern:
		for _, ch := range c.arena.ExtraSlice(n.Left, n.Right) {
			cMin, cMax := c.visit(ast.NodeID(ch))
			minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		}
	case ast.KindMember:
		// Right stores selfID (token.StringID), not a child NodeID.
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	case ast.KindFunctor:
		// Left is paramNode (KindIdent) whose Left is sigID (StringID) and Right is optional outSigNode.
		if ast.NodeID(n.Left) != ast.NoNode {
			cMin, cMax := c.visit(ast.NodeID(c.arena.Get(ast.NodeID(n.Left)).Right))
			minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		}
		cMin, cMax := c.visit(ast.NodeID(n.Right))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			for _, ch := range c.arena.ExtraSlice(n.Left, 3) {
				cMin, cMax := c.visit(ast.NodeID(ch))
				minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
			}
		} else {
			cMin, cMax := c.visit(ast.NodeID(n.Left))
			minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
			cMin, cMax = c.visit(ast.NodeID(n.Right))
			minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		}
	case ast.KindIf:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Data))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	case ast.KindMatchArm:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Data))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	default:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minL, maxL = mergeIntBounds(minL, maxL, cMin, cMax)
	}

	c.bounds[id] = nodeIntBounds{min: minL, max: maxL}
	c.state[id] = 2
	return minL, maxL
}

func computeAllNodeLineBounds(arena *ast.Arena, toks []token.Token) []nodeIntBounds {
	n := len(arena.Nodes)
	comp := lineBoundsComputer{
		arena:  arena,
		toks:   toks,
		bounds: make([]nodeIntBounds, n),
		state:  make([]uint8, n),
	}
	for id := 1; id < n; id++ {
		if comp.state[id] == 0 {
			comp.visit(ast.NodeID(id))
		}
	}
	return comp.bounds
}

func (e *lspDocAnalysis) getLineBounds() []nodeIntBounds {
	if e == nil || e.parser == nil {
		return nil
	}
	if e.lineBounds == nil {
		e.lineBounds = computeAllNodeLineBounds(e.parser.Arena, e.parser.Tokens())
	}
	return e.lineBounds
}

type callHierarchyDecl struct {
	item      lspCallHierarchyItem
	calls     map[string][]lspRange
	callOrder []string
}

func (e *lspDocAnalysis) getCallHierarchyDecls(uri string) []callHierarchyDecl {
	if e == nil || e.parseErr != nil || e.parser == nil || e.root == ast.NoNode {
		return nil
	}
	if !e.callHierarchyReady {
		e.callHierarchyDecls = buildCallHierarchyDecls(uri, e)
		e.callHierarchyReady = true
	}
	return e.callHierarchyDecls
}

func (s *LSPServer) getCallHierarchyDecls(uri string) []callHierarchyDecl {
	entry := s.getDocAnalysis(uri)
	if entry == nil {
		return nil
	}
	return entry.getCallHierarchyDecls(uri)
}

func (s *LSPServer) computePrepareCallHierarchy(uri string, pos lspPosition) []lspCallHierarchyItem {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return []lspCallHierarchyItem{}
	}

	_, symName := tokenAtPosition(entry.parser, pos)
	if symName == "" {
		return []lspCallHierarchyItem{}
	}

	for _, decl := range entry.getCallHierarchyDecls(uri) {
		if decl.item.Name == symName {
			return []lspCallHierarchyItem{decl.item}
		}
	}

	docURIs := make([]string, 0, len(s.Docs))
	for docURI := range s.Docs {
		if docURI != uri {
			docURIs = append(docURIs, docURI)
		}
	}
	sort.Strings(docURIs)
	for _, docURI := range docURIs {
		for _, decl := range s.getCallHierarchyDecls(docURI) {
			if decl.item.Name == symName {
				return []lspCallHierarchyItem{decl.item}
			}
		}
	}
	return []lspCallHierarchyItem{}
}

func (s *LSPServer) computeIncomingCalls(target lspCallHierarchyItem) []lspCallHierarchyIncomingCall {
	if target.Name == "" {
		return []lspCallHierarchyIncomingCall{}
	}
	docURIs := make([]string, 0, len(s.Docs))
	for docURI := range s.Docs {
		docURIs = append(docURIs, docURI)
	}
	sort.Strings(docURIs)

	var out []lspCallHierarchyIncomingCall
	for _, docURI := range docURIs {
		for _, decl := range s.getCallHierarchyDecls(docURI) {
			if ranges := decl.calls[target.Name]; len(ranges) > 0 {
				out = append(out, lspCallHierarchyIncomingCall{
					From:       decl.item,
					FromRanges: ranges,
				})
			}
		}
	}
	if out == nil {
		return []lspCallHierarchyIncomingCall{}
	}
	return out
}

func (s *LSPServer) computeOutgoingCalls(source lspCallHierarchyItem) []lspCallHierarchyOutgoingCall {
	if source.Name == "" {
		return []lspCallHierarchyOutgoingCall{}
	}
	docURIs := make([]string, 0, len(s.Docs))
	for docURI := range s.Docs {
		docURIs = append(docURIs, docURI)
	}
	sort.Strings(docURIs)

	declByName := make(map[string]lspCallHierarchyItem)
	var sourceDecl *callHierarchyDecl
	for _, docURI := range docURIs {
		decls := s.getCallHierarchyDecls(docURI)
		for i := range decls {
			d := decls[i]
			if _, exists := declByName[d.item.Name]; !exists || docURI == source.URI {
				declByName[d.item.Name] = d.item
			}
			if d.item.Name == source.Name && (sourceDecl == nil || docURI == source.URI) {
				copied := d
				sourceDecl = &copied
			}
		}
	}
	if sourceDecl == nil {
		return []lspCallHierarchyOutgoingCall{}
	}

	var out []lspCallHierarchyOutgoingCall
	for _, calleeName := range sourceDecl.callOrder {
		if targetItem, ok := declByName[calleeName]; ok {
			out = append(out, lspCallHierarchyOutgoingCall{
				To:         targetItem,
				FromRanges: sourceDecl.calls[calleeName],
			})
		}
	}
	if out == nil {
		return []lspCallHierarchyOutgoingCall{}
	}
	return out
}

func buildCallHierarchyDecls(uri string, entry *lspDocAnalysis) []callHierarchyDecl {
	if entry == nil || entry.parseErr != nil || entry.parser == nil || entry.root == ast.NoNode {
		return nil
	}
	p := entry.parser
	chk := entry.checker
	toks := p.Tokens()
	bounds := entry.getLineBounds()
	lines := strings.Split(entry.text, "\n")
	visited := make([]uint32, len(p.Arena.Nodes))
	var visitGen uint32
	var out []callHierarchyDecl

	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			if n.Op == 1 || n.Data == 0 {
				continue
			}
			if int(n.TokenIdx) >= len(toks) {
				continue
			}
			name := p.Arena.Strings.String(token.StringID(n.Data))
			if name == "" {
				continue
			}
			selRng := tokenRangeForDecl(p, int(n.TokenIdx), name)
			fullRng := selRng
			minL, maxL := int(bounds[id].min), int(bounds[id].max)
			if minL >= 0 && maxL >= minL && maxL < len(lines) {
				fullRng = lspRange{
					Start: lspPosition{Line: minL, Character: selRng.Start.Character},
					End:   lspPosition{Line: maxL, Character: utf16Len(lines[maxL])},
				}
			}
			symKind := 13 // Variable
			if ast.NodeID(n.Left) != ast.NoNode && p.Arena.Get(ast.NodeID(n.Left)).Kind == ast.KindLambda {
				symKind = 12 // Function
			}
			var detail string
			if chk != nil && id < len(chk.NodeTypes) && chk.NodeTypes[id] != types.NoType {
				detail = chk.Types.Format(chk.NodeTypes[id])
			}
			decl := callHierarchyDecl{
				item: lspCallHierarchyItem{
					Name:           name,
					Kind:           symKind,
					Detail:         detail,
					URI:            uri,
					Range:          fullRng,
					SelectionRange: selRng,
				},
				calls: make(map[string][]lspRange),
			}
			visitGen++
			collectSubtreeIdentCalls(p, ast.NodeID(n.Left), visited, visitGen, &decl)
			out = append(out, decl)
		}
	}
	return out
}

func collectSubtreeIdentCalls(p *parser.Parser, id ast.NodeID, visited []uint32, gen uint32, decl *callHierarchyDecl) {
	if id == ast.NoNode || int(id) >= len(p.Arena.Nodes) || visited[id] == gen {
		return
	}
	visited[id] = gen
	n := p.Arena.Nodes[id]

	switch n.Kind {
	case ast.KindOpen:
		// Do not descend into imported external module nodes.
	case ast.KindIdent:
		if n.Data != 0 && int(n.TokenIdx) < len(p.Tokens()) {
			callee := p.Arena.Strings.String(token.StringID(n.Data))
			if callee != "" {
				rng := tokenRangeForDecl(p, int(n.TokenIdx), callee)
				if _, seen := decl.calls[callee]; !seen {
					decl.callOrder = append(decl.callOrder, callee)
				}
				decl.calls[callee] = append(decl.calls[callee], rng)
			}
		}
	case ast.KindProgram, ast.KindBlock, ast.KindTuple, ast.KindList, ast.KindArray,
		ast.KindRecordLit, ast.KindRecordType, ast.KindDUType, ast.KindPatTuple,
		ast.KindPatList, ast.KindPatRecord, ast.KindTypeTuple,
		ast.KindSig, ast.KindInterpolatedString, ast.KindActivePattern:
		for _, ch := range p.Arena.ExtraSlice(n.Left, n.Right) {
			collectSubtreeIdentCalls(p, ast.NodeID(ch), visited, gen, decl)
		}
	case ast.KindMember:
		collectSubtreeIdentCalls(p, ast.NodeID(n.Left), visited, gen, decl)
	case ast.KindFunctor:
		if ast.NodeID(n.Left) != ast.NoNode {
			collectSubtreeIdentCalls(p, ast.NodeID(p.Arena.Get(ast.NodeID(n.Left)).Right), visited, gen, decl)
		}
		collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			for _, ch := range p.Arena.ExtraSlice(n.Left, 3) {
				collectSubtreeIdentCalls(p, ast.NodeID(ch), visited, gen, decl)
			}
		} else {
			// Skip n.Left of nested let bindings (collected under their own declaration),
			// and continue walking n.Right (`in` body).
			collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
		}
	case ast.KindIf:
		collectSubtreeIdentCalls(p, ast.NodeID(n.Left), visited, gen, decl)
		collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
		collectSubtreeIdentCalls(p, ast.NodeID(n.Data), visited, gen, decl)
	case ast.KindMatchArm:
		collectSubtreeIdentCalls(p, ast.NodeID(n.Data), visited, gen, decl)
		collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
	default:
		collectSubtreeIdentCalls(p, ast.NodeID(n.Left), visited, gen, decl)
		collectSubtreeIdentCalls(p, ast.NodeID(n.Right), visited, gen, decl)
	}
}

func tokenIdxRange(src []byte, toks []token.Token, idx int, fallbackText string) lspRange {
	if idx < 0 || idx >= len(toks) {
		return lspRange{}
	}
	return tokenSpanUTF16(src, toks[idx], fallbackText)
}

func (s *LSPServer) computeDocumentHighlights(uri string, pos lspPosition) []lspDocumentHighlight {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return []lspDocumentHighlight{}
	}
	p := entry.parser

	toks := p.Tokens()
	src := p.Source()
	tokIdx, symName := tokenAtPosition(p, pos)
	if tokIdx < 0 || tokIdx >= len(toks) || toks[tokIdx].Kind != token.TokenIdent || symName == "" {
		return []lspDocumentHighlight{}
	}

	writeTokIdxs := make(map[int]bool)
	if symID, ok := p.Arena.Strings.LookupString(symName); ok {
		for id := 1; id < len(p.Arena.Nodes); id++ {
			n := p.Arena.Nodes[id]
			switch n.Kind {
			case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
				if token.StringID(n.Data) == symID {
					startIdx := int(n.TokenIdx)
					for i := startIdx; i < len(toks) && i <= startIdx+5; i++ {
						if toks[i].Kind == token.TokenIdent && string(toks[i].Slice(src)) == symName {
							writeTokIdxs[i] = true
							break
						}
					}
				}
			case ast.KindLambda:
				if ast.NodeID(n.Left) != ast.NoNode {
					pn := p.Arena.Get(ast.NodeID(n.Left))
					if pn.Kind == ast.KindIdent && token.StringID(pn.Data) == symID {
						writeTokIdxs[int(pn.TokenIdx)] = true
					}
				}
			case ast.KindMutate:
				if ast.NodeID(n.Left) != ast.NoNode {
					ln := p.Arena.Get(ast.NodeID(n.Left))
					if ln.Kind == ast.KindIdent && token.StringID(ln.Data) == symID {
						writeTokIdxs[int(ln.TokenIdx)] = true
					}
				}
			}
		}
	}

	var highlights []lspDocumentHighlight
	for i, tk := range toks {
		if tk.Kind != token.TokenIdent || string(tk.Slice(src)) != symName {
			continue
		}
		isWrite := writeTokIdxs[i]
		if !isWrite {
			for j := i - 1; j >= 0; j-- {
				if toks[j].Kind <= token.TokenSemi {
					continue
				}
				switch toks[j].Kind {
				case token.TokenLet, token.TokenMutable, token.TokenRec, token.TokenUse, token.TokenFn, token.TokenFor:
					isWrite = true
				}
				break
			}
		}
		if !isWrite {
			for j := i + 1; j < len(toks); j++ {
				if toks[j].Kind <= token.TokenSemi {
					continue
				}
				if toks[j].Kind == token.TokenMutate {
					isWrite = true
				}
				break
			}
		}
		kind := 2 // Read
		if isWrite {
			kind = 3 // Write
		}
		highlights = append(highlights, lspDocumentHighlight{
			Range: tokenIdxRange(src, toks, i, symName),
			Kind:  kind,
		})
	}
	if highlights == nil {
		return []lspDocumentHighlight{}
	}
	return highlights
}

type tokenSpanComputer struct {
	arena *ast.Arena
	toks  []token.Token
	spans []nodeIntBounds
	state []uint8 // 0=unvisited, 1=visiting, 2=done
}

func (c *tokenSpanComputer) visit(id ast.NodeID) (int32, int32) {
	if id == ast.NoNode || int(id) >= len(c.arena.Nodes) {
		return -1, -1
	}
	switch c.state[id] {
	case 2:
		b := c.spans[id]
		return b.min, b.max
	case 1:
		return -1, -1
	}
	c.state[id] = 1
	n := c.arena.Nodes[id]
	minT, maxT := int32(-1), int32(-1)
	if n.Kind != ast.KindProgram && n.Kind != ast.KindBlock &&
		(n.TokenIdx > 0 || id == 1) && int(n.TokenIdx) < len(c.toks) && c.toks[n.TokenIdx].Line > 0 {
		idx := int32(n.TokenIdx)
		minT, maxT = idx, idx
		if n.Kind == ast.KindLet || n.Kind == ast.KindLetRec || n.Kind == ast.KindLetMutable || n.Kind == ast.KindUse {
			for j := idx - 1; j >= 0 && j >= idx-3; j-- {
				if c.toks[j].Line == c.toks[idx].Line && (c.toks[j].Kind == token.TokenLet || c.toks[j].Kind == token.TokenUse) {
					minT = j
					break
				}
			}
		}
	}

	switch n.Kind {
	case ast.KindIdent, ast.KindOpen:
		// Leaf node (Ident Left/Right may carry non-NodeID payloads on functor params;
		// Open Left points to an imported external module).
	case ast.KindProgram, ast.KindBlock, ast.KindTuple, ast.KindList, ast.KindArray,
		ast.KindRecordLit, ast.KindRecordType, ast.KindDUType, ast.KindPatTuple,
		ast.KindPatList, ast.KindPatRecord, ast.KindTypeTuple,
		ast.KindSig, ast.KindInterpolatedString, ast.KindActivePattern:
		for _, ch := range c.arena.ExtraSlice(n.Left, n.Right) {
			cMin, cMax := c.visit(ast.NodeID(ch))
			minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		}
	case ast.KindMember:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	case ast.KindFunctor:
		if ast.NodeID(n.Left) != ast.NoNode {
			cMin, cMax := c.visit(ast.NodeID(c.arena.Get(ast.NodeID(n.Left)).Right))
			minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		}
		cMin, cMax := c.visit(ast.NodeID(n.Right))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			for _, ch := range c.arena.ExtraSlice(n.Left, 3) {
				cMin, cMax := c.visit(ast.NodeID(ch))
				minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
			}
		} else {
			cMin, cMax := c.visit(ast.NodeID(n.Left))
			minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
			cMin, cMax = c.visit(ast.NodeID(n.Right))
			minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		}
	case ast.KindIf:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Data))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	case ast.KindMatchArm:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Data))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	default:
		cMin, cMax := c.visit(ast.NodeID(n.Left))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
		cMin, cMax = c.visit(ast.NodeID(n.Right))
		minT, maxT = mergeIntBounds(minT, maxT, cMin, cMax)
	}

	c.spans[id] = nodeIntBounds{min: minT, max: maxT}
	c.state[id] = 2
	return minT, maxT
}

func computeAllNodeTokenSpans(arena *ast.Arena, toks []token.Token) []nodeIntBounds {
	n := len(arena.Nodes)
	comp := tokenSpanComputer{
		arena: arena,
		toks:  toks,
		spans: make([]nodeIntBounds, n),
		state: make([]uint8, n),
	}
	for id := 1; id < n; id++ {
		if comp.state[id] == 0 {
			comp.visit(ast.NodeID(id))
		}
	}
	return comp.spans
}

func (e *lspDocAnalysis) getTokenSpans() []nodeIntBounds {
	if e == nil || e.parser == nil {
		return nil
	}
	if e.tokenSpans == nil {
		e.tokenSpans = computeAllNodeTokenSpans(e.parser.Arena, e.parser.Tokens())
	}
	return e.tokenSpans
}

func (e *lspDocAnalysis) getSelectionNodeRanges() []lspRange {
	if e == nil || e.parseErr != nil || e.parser == nil {
		return nil
	}
	if e.selectionReady {
		return e.selectionRanges
	}
	p := e.parser
	toks := p.Tokens()
	src := p.Source()
	spans := e.getTokenSpans()

	nodeRanges := make([]lspRange, 0, len(p.Arena.Nodes))
	seen := make(map[lspRange]struct{}, len(p.Arena.Nodes))
	for id := 1; id < len(p.Arena.Nodes); id++ {
		n := p.Arena.Nodes[id]
		if n.Kind == ast.KindProgram || n.Kind == ast.KindBlock {
			continue
		}
		b := spans[id]
		if b.min >= 0 && b.max >= b.min {
			startRng := tokenIdxRange(src, toks, int(b.min), " ")
			endRng := tokenIdxRange(src, toks, int(b.max), " ")
			r := lspRange{Start: startRng.Start, End: endRng.End}
			if _, dup := seen[r]; !dup {
				seen[r] = struct{}{}
				nodeRanges = append(nodeRanges, r)
			}
		}
	}
	e.selectionRanges = nodeRanges
	e.selectionReady = true
	return e.selectionRanges
}

func rangeContainsPos(r lspRange, pos lspPosition) bool {
	if pos.Line < r.Start.Line || pos.Line > r.End.Line {
		return false
	}
	if pos.Line == r.Start.Line && pos.Character < r.Start.Character {
		return false
	}
	if pos.Line == r.End.Line && pos.Character > r.End.Character {
		return false
	}
	return true
}

func rangeSpanLess(a, b lspRange) bool {
	aLines := a.End.Line - a.Start.Line
	bLines := b.End.Line - b.Start.Line
	if aLines != bLines {
		return aLines < bLines
	}
	aChars := a.End.Character - a.Start.Character
	bChars := b.End.Character - b.Start.Character
	if aChars != bChars {
		return aChars < bChars
	}
	if a.Start.Line != b.Start.Line {
		return a.Start.Line > b.Start.Line
	}
	return a.Start.Character > b.Start.Character
}

func (s *LSPServer) computeSelectionRanges(uri string, positions []lspPosition) []lspSelectionRange {
	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return []lspSelectionRange{}
	}
	p := entry.parser
	toks := p.Tokens()
	src := p.Source()
	text := entry.text
	lastNL := strings.LastIndexByte(text, '\n')
	lastLineIdx := strings.Count(text, "\n")
	lastLine := text
	if lastNL >= 0 {
		lastLine = text[lastNL+1:]
	}
	docRange := lspRange{
		Start: lspPosition{Line: 0, Character: 0},
		End:   lspPosition{Line: lastLineIdx, Character: utf16Len(lastLine)},
	}

	nodeRanges := entry.getSelectionNodeRanges()

	out := make([]lspSelectionRange, 0, len(positions))
	for _, pos := range positions {
		var cands []lspRange
		if tokIdx, _ := tokenAtPosition(p, pos); tokIdx >= 0 {
			cands = append(cands, tokenIdxRange(src, toks, tokIdx, " "))
		}
		for _, nr := range nodeRanges {
			if rangeContainsPos(nr, pos) {
				cands = append(cands, nr)
			}
		}
		cands = append(cands, docRange)

		sort.Slice(cands, func(i, j int) bool {
			return rangeSpanLess(cands[i], cands[j])
		})

		var unique []lspRange
		for _, r := range cands {
			if len(unique) == 0 || unique[len(unique)-1] != r {
				unique = append(unique, r)
			}
		}

		var head *lspSelectionRange
		for i := len(unique) - 1; i >= 0; i-- {
			head = &lspSelectionRange{
				Range:  unique[i],
				Parent: head,
			}
		}
		if head != nil {
			out = append(out, *head)
		} else {
			out = append(out, lspSelectionRange{Range: docRange})
		}
	}
	return out
}

func (s *LSPServer) computeDocumentLinks(uri string) []lspDocumentLink {
	text, ok := s.Docs[uri]
	if !ok {
		return nil
	}
	dirPrefix := "file:///"
	if slashIdx := strings.LastIndex(uri, "/"); slashIdx >= 0 {
		dirPrefix = uri[:slashIdx+1]
	}

	var links []lspDocumentLink
	lines := strings.Split(text, "\n")
	for lineIdx, line := range lines {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "open ") {
			modName := strings.TrimSpace(trimmed[len("open "):])
			if modName != "" && !strings.ContainsAny(modName, " \t") {
				col := strings.Index(line, modName)
				if col >= 0 {
					target := dirPrefix + strings.ToLower(modName) + ".fml"
					for docURI := range s.Docs {
						if strings.HasSuffix(docURI, "/"+modName+".fml") ||
							strings.HasSuffix(docURI, "/"+strings.ToLower(modName)+".fml") {
							target = docURI
							break
						}
					}
					startU16 := utf8ByteOffsetToUTF16(line, col)
					links = append(links, lspDocumentLink{
						Range: lspRange{
							Start: lspPosition{Line: lineIdx, Character: startU16},
							End:   lspPosition{Line: lineIdx, Character: startU16 + utf16Len(modName)},
						},
						Target:  target,
						Tooltip: "Open module " + modName,
					})
				}
			}
		}
	}

	entry := s.getDocAnalysis(uri)
	if entry == nil || entry.parseErr != nil || entry.parser == nil {
		return links
	}
	p := entry.parser
	toks := p.Tokens()
	src := p.Source()
	for i, tk := range toks {
		if tk.Kind != token.TokenString {
			continue
		}
		raw := string(tk.Slice(src))
		val := strings.Trim(raw, "\"")
		if strings.HasSuffix(val, ".fml") {
			target := val
			if !strings.HasPrefix(target, "file://") {
				target = dirPrefix + strings.TrimPrefix(target, "./")
			}
			links = append(links, lspDocumentLink{
				Range:   tokenIdxRange(src, toks, i, raw),
				Target:  target,
				Tooltip: "Open " + val,
			})
		} else if strings.HasPrefix(val, "http://") || strings.HasPrefix(val, "https://") {
			links = append(links, lspDocumentLink{
				Range:   tokenIdxRange(src, toks, i, raw),
				Target:  val,
				Tooltip: "Open URL " + val,
			})
		}
	}
	return links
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
