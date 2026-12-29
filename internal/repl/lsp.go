package repl

import (
	"bytes"
	"fml/internal/ast"
	"fml/internal/lexer"
	"fml/internal/parser"
	"fml/internal/token"
	"io"
	"regexp"
	"sort"
	"strings"
	"sync"
	"unicode/utf8"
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

var (
	dotCompletionRe   = regexp.MustCompile(`([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z0-9_]*)$`)
	identCompletionRe = regexp.MustCompile(`([A-Za-z_][A-Za-z0-9_]*)$`)
)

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
