// Package repl implements the interactive Read-Eval-Print Loop (`fml repl`) and
// static type inspector (`fml check`) for FML.
// Users can inspect inferred types, units of measure, AST quotations, and
// lowered 10-opcode IR interactively.
package repl

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"fml/internal/ast"
	"fml/internal/codegen"
	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/stdlib"
	"fml/internal/token"
	"fml/internal/types"
)

// CheckFile parses and type-checks path without executing it, returning a
// formatted summary of all top-level inferred types and bindings.
func CheckFile(path string) (string, error) {
	p, root, err := parser.ParseFile(path, nil)
	if err != nil {
		return "", err
	}
	chk := types.NewChecker(p.Arena, nil)
	chk.BaseDir = filepath.Dir(path)
	chk.AttachSource(p.Source(), p.Tokens())
	rootTy, err := chk.Infer(root)
	if err != nil {
		return "", err
	}

	var buf bytes.Buffer
	progNode := p.Arena.Get(root)
	children := p.Arena.ExtraSlice(progNode.Left, progNode.Right)
	for _, chID := range children {
		n := p.Arena.Get(ast.NodeID(chID))
		switch n.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable, ast.KindUse:
			name := token.StringID(n.Data)
			if name != token.NoString {
				ty := chk.NodeTypes[chID]
				fmt.Fprintf(&buf, "val %s : %s\n", p.Arena.Strings.String(name), chk.Types.Format(ty))
			}
		case ast.KindSig:
			sigName := token.StringID(n.Data)
			fmt.Fprintf(&buf, "module type %s\n", p.Arena.Strings.String(sigName))
		case ast.KindModule:
			modName := token.StringID(n.Data)
			fmt.Fprintf(&buf, "module %s\n", p.Arena.Strings.String(modName))
		}
	}
	fmt.Fprintf(&buf, "result : %s\n", chk.Types.Format(rootTy))
	for _, w := range chk.Warnings {
		fmt.Fprintf(&buf, "%s\n", w)
	}
	return buf.String(), nil
}

// Session maintains persistent declaration history and live VM state for an
// interactive REPL session so prior bindings and side effects are not re-run.
type Session struct {
	History          []string
	Stdout           io.Writer
	LastWarnings     []string
	strings          *token.StringTable
	prog             *ir.Program
	vm               *runtime.VM
	historyStmtCount int
	historyEntries   int
}

// NewSession creates a new interactive REPL Session.
func NewSession(stdout io.Writer) *Session {
	return &Session{
		Stdout: stdout,
	}
}

func (s *Session) ensureVM() {
	if s.strings == nil || len(s.History) != s.historyEntries {
		s.strings = token.NewStringTable(4096, 512)
		s.prog = ir.NewProgram(256, s.strings)
		s.vm = runtime.NewVM(s.prog)
		if s.Stdout != nil {
			s.vm.Stdout = s.Stdout
		}
		stdlib.RegisterAll(s.vm)
		s.historyStmtCount = 0
		s.historyEntries = 0
	}
	if s.Stdout != nil {
		s.vm.Stdout = s.Stdout
	}
}

// EvalLine evaluates a single or multiline REPL input or meta-command (`:type`, `:ir`, `:quote`, `:help`).
func (s *Session) EvalLine(line string) (string, error) {
	trimmed := strings.TrimSpace(line)
	if strings.HasSuffix(trimmed, ";;") {
		trimmed = strings.TrimSpace(strings.TrimSuffix(trimmed, ";;"))
	}
	if trimmed == "" {
		return "", nil
	}

	switch {
	case trimmed == ":help" || trimmed == ":h":
		return "Commands:\n  :type <expr>   Inspect inferred Hindley-Milner type (with Units of Measure)\n  :ir <expr>     Disassemble lowered 10-opcode Lambda IR\n  :quote <expr>  Reify and format first-class AST quotation <@ expr @>\n  :fmt <expr>    Pretty-print FML source via Wadler layout engine\n  :bench <expr>  Micro-benchmark expression (ns/op, steps/op, allocs/op)\n  :quit          Exit the REPL", nil

	case strings.HasPrefix(trimmed, ":bench "):
		expr := strings.TrimSpace(strings.TrimPrefix(trimmed, ":bench "))
		return s.benchExpr(expr)

	case strings.HasPrefix(trimmed, ":fmt "):
		expr := strings.TrimSpace(strings.TrimPrefix(trimmed, ":fmt "))
		return FormatSource([]byte(expr), 80)

	case strings.HasPrefix(trimmed, ":type ") || strings.HasPrefix(trimmed, ":t "):
		expr := strings.TrimSpace(strings.TrimPrefix(strings.TrimPrefix(trimmed, ":type"), ":t"))
		return s.inspectType(expr)

	case strings.HasPrefix(trimmed, ":ir "):
		expr := strings.TrimSpace(strings.TrimPrefix(trimmed, ":ir "))
		return s.inspectIR(expr)

	case strings.HasPrefix(trimmed, ":quote "):
		expr := strings.TrimSpace(strings.TrimPrefix(trimmed, ":quote "))
		return s.EvalLine("<@ " + expr + " @>")
	}

	s.ensureVM()
	fullSrc := s.buildSource(trimmed)
	arena := ast.NewArena(256, 256, s.strings)
	p, root, err := parser.ParseSource([]byte(fullSrc), arena)
	if err != nil {
		return "", err
	}
	chk := types.NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	ty, err := chk.Infer(root)
	if err != nil {
		return "", err
	}
	historyLines := 0
	for _, h := range s.History {
		historyLines += strings.Count(h, "\n") + 1
	}
	s.LastWarnings = nil
	for _, w := range chk.Warnings {
		if historyLines > 0 {
			if m := diagLineColRe.FindStringSubmatch(w); len(m) == 3 {
				if lineNum, convErr := strconv.Atoi(m[1]); convErr == nil && lineNum <= historyLines {
					continue
				}
			}
		}
		s.LastWarnings = append(s.LastWarnings, w)
		if s.Stdout != nil {
			fmt.Fprintln(s.Stdout, w)
		}
	}
	// Format inferred type before Lower erases units of measure!
	tyStr := chk.Types.Format(ty)

	deltaProg := ir.LowerFrom(p.Arena, chk.Types, root, "", s.historyStmtCount)
	deltaRoot := ir.AppendProgram(s.prog, deltaProg)
	s.prog.Root = deltaRoot
	s.vm.Prog = s.prog
	s.vm.RefreshProgram()
	val, err := s.vm.Run()
	if err != nil {
		return "", err
	}

	bindingName := "it"
	progNode := p.Arena.Get(root)
	children := p.Arena.ExtraSlice(progNode.Left, progNode.Right)
	if len(children) > 0 {
		lastNode := p.Arena.Get(ast.NodeID(children[len(children)-1]))
		if lastNode.Kind == ast.KindLet || lastNode.Kind == ast.KindLetRec || lastNode.Kind == ast.KindLetMutable {
			if lastNode.Data != 0 {
				bindingName = p.Arena.Strings.String(token.StringID(lastNode.Data))
			}
		}
	}

	if isPersistentDecl(trimmed) {
		s.History = append(s.History, trimmed)
		s.historyStmtCount = len(children)
		s.historyEntries = len(s.History)
	}

	valStr := "()"
	if val != nil {
		valStr = val.String()
	}
	return fmt.Sprintf("val %s : %s = %s", bindingName, tyStr, valStr), nil
}

func (s *Session) inspectType(expr string) (string, error) {
	fullSrc := s.buildSource(expr)
	p, root, err := parser.ParseSource([]byte(fullSrc), nil)
	if err != nil {
		return "", err
	}
	chk := types.NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	ty, err := chk.Infer(root)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%s : %s", expr, chk.Types.Format(ty)), nil
}

func (s *Session) inspectIR(expr string) (string, error) {
	fullSrc := s.buildSource(expr)
	p, root, err := parser.ParseSource([]byte(fullSrc), nil)
	if err != nil {
		return "", err
	}
	chk := types.NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	if _, err := chk.Infer(root); err != nil {
		return "", err
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	return strings.TrimRight(codegen.Disassemble(prog), "\n"), nil
}

func calibrateAndRunBench(vm *runtime.VM, runOnce func() error) (iters int, nsPerOp int64, stepsPerOp int64, allocsPerOp int64, err error) {
	iters = 1
	for iters < 2048 {
		vm.Steps = 0
		vm.Allocs = 0
		start := time.Now()
		for i := 0; i < iters; i++ {
			if err := runOnce(); err != nil {
				return 0, 0, 0, 0, err
			}
		}
		elapsed := time.Since(start)
		if elapsed >= 2*time.Millisecond || iters >= 2048 {
			nsPerOp = elapsed.Nanoseconds() / int64(iters)
			stepsPerOp = vm.Steps / int64(iters)
			allocsPerOp = vm.Allocs / int64(iters)
			return iters, nsPerOp, stepsPerOp, allocsPerOp, nil
		}
		iters *= 2
	}
	vm.Steps = 0
	vm.Allocs = 0
	start := time.Now()
	for i := 0; i < iters; i++ {
		if err := runOnce(); err != nil {
			return 0, 0, 0, 0, err
		}
	}
	elapsed := time.Since(start)
	nsPerOp = elapsed.Nanoseconds() / int64(iters)
	stepsPerOp = vm.Steps / int64(iters)
	allocsPerOp = vm.Allocs / int64(iters)
	return iters, nsPerOp, stepsPerOp, allocsPerOp, nil
}

func (s *Session) benchExpr(expr string) (string, error) {
	fullSrc := s.buildSource("let __bench_target () = (" + expr + ")")
	p, root, err := parser.ParseSource([]byte(fullSrc), nil)
	if err != nil {
		return "", err
	}
	chk := types.NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	if _, err := chk.Infer(root); err != nil {
		return "", err
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	ir.Optimize(prog)
	vm := runtime.NewVM(prog)
	vm.Stdout = io.Discard
	stdlib.RegisterAll(vm)
	if _, err := vm.Run(); err != nil {
		return "", err
	}
	targetSym := prog.Strings.InternString("__bench_target")
	fnVal, ok := vm.Globals[targetSym]
	if !ok {
		return "", fmt.Errorf("failed to bind benchmark target")
	}
	iters, nsPerOp, stepsPerOp, allocsPerOp, err := calibrateAndRunBench(vm, func() error {
		_, callErr := vm.Apply(fnVal, runtime.Unit)
		return callErr
	})
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("bench %s : %d iterations, %d ns/op, %d steps/op, %d allocs/op",
		expr, iters, nsPerOp, stepsPerOp, allocsPerOp), nil
}

// BenchFile discovers and executes all top-level `let bench_*` bindings in path,
// writing formatted micro-benchmark results (iterations, ns/op, steps/op, allocs/op) to out.
func BenchFile(path string, out io.Writer) (int, error) {
	p, root, err := parser.ParseFile(path, nil)
	if err != nil {
		return 0, err
	}
	var benchNames []string
	progNode := p.Arena.Get(root)
	for _, chID := range p.Arena.ExtraSlice(progNode.Left, progNode.Right) {
		n := p.Arena.Get(ast.NodeID(chID))
		if n.Kind == ast.KindLet || n.Kind == ast.KindLetRec {
			name := p.Arena.Strings.String(token.StringID(n.Data))
			if strings.HasPrefix(name, "bench_") {
				benchNames = append(benchNames, name)
			}
		}
	}
	if len(benchNames) == 0 {
		return 0, nil
	}

	prog, err := codegen.CompileFile(path)
	if err != nil {
		return 0, err
	}
	vm := runtime.NewVM(prog)
	vm.Stdout = io.Discard
	stdlib.RegisterAll(vm)
	if _, err := vm.Run(); err != nil {
		return 0, err
	}

	ran := 0
	for _, bName := range benchNames {
		sym := prog.Strings.InternString(bName)
		val, ok := vm.Globals[sym]
		if !ok {
			continue
		}
		val = runtime.Deref(val)
		var runOnce func() error
		switch val.(type) {
		case *runtime.ClosureVal, *runtime.BuiltinVal:
			runOnce = func() error {
				_, callErr := vm.Apply(val, runtime.Unit)
				return callErr
			}
		default:
			runOnce = func() error {
				_, runErr := vm.Run()
				return runErr
			}
		}
		iters, nsPerOp, stepsPerOp, allocsPerOp, err := calibrateAndRunBench(vm, runOnce)
		if err != nil {
			return ran, fmt.Errorf("%s::%s: %w", path, bName, err)
		}
		fmt.Fprintf(out, "BENCH\t%s::%s\t%d\t%d ns/op\t%d steps/op\t%d allocs/op\n",
			path, bName, iters, nsPerOp, stepsPerOp, allocsPerOp)
		ran++
	}
	return ran, nil
}

func (s *Session) buildSource(current string) string {
	if len(s.History) == 0 {
		return current + "\n"
	}
	return strings.Join(s.History, "\n") + "\n" + current + "\n"
}

func isPersistentDecl(line string) bool {
	for _, prefix := range []string{"let ", "type ", "module ", "open ", "exception ", "[<"} {
		if strings.HasPrefix(line, prefix) {
			return true
		}
	}
	return false
}

func isIncompleteREPLInput(buf string) bool {
	trimmed := strings.TrimSpace(buf)
	if trimmed == "" || strings.HasPrefix(trimmed, ":") {
		return false
	}
	if strings.HasSuffix(trimmed, ";;") {
		return false
	}
	// Track delimiter balance outside string literals and comments.
	parens, brackets, braces := 0, 0, 0
	inStr := false
	blockComment := 0
	for i := 0; i < len(buf); i++ {
		c := buf[i]
		if blockComment > 0 {
			if c == '(' && i+1 < len(buf) && buf[i+1] == '*' {
				blockComment++
				i++
			} else if c == '*' && i+1 < len(buf) && buf[i+1] == ')' {
				blockComment--
				i++
			}
			continue
		}
		if inStr {
			if c == '\\' && i+1 < len(buf) {
				i++
				continue
			}
			if c == '"' {
				inStr = false
			}
			continue
		}
		if c == '/' && i+1 < len(buf) && buf[i+1] == '/' {
			for i < len(buf) && buf[i] != '\n' {
				i++
			}
			continue
		}
		if c == '(' && i+1 < len(buf) && buf[i+1] == '*' {
			blockComment++
			i++
			continue
		}
		switch c {
		case '"':
			inStr = true
		case '(':
			parens++
		case ')':
			parens--
		case '[':
			brackets++
		case ']':
			brackets--
		case '{':
			braces++
		case '}':
			braces--
		}
	}
	if inStr || blockComment > 0 || parens > 0 || brackets > 0 || braces > 0 {
		// If parsing fails BEFORE EOF (a hard syntax error like `let = (`), do not
		// hold the buffer open for multiline continuation; report the error immediately.
		if _, _, err := parser.ParseSource([]byte(buf), nil); err != nil {
			msg := err.Error()
			if !strings.Contains(msg, "EOF") && !strings.Contains(msg, "unterminated") {
				return false
			}
		}
		return true
	}
	// Check if last non-empty line ends with a continuation token/keyword.
	lines := strings.Split(buf, "\n")
	lastLine := ""
	for i := len(lines) - 1; i >= 0; i-- {
		t := strings.TrimSpace(lines[i])
		if t != "" {
			lastLine = t
			break
		}
	}
	if idx := strings.Index(lastLine, "//"); idx >= 0 {
		lastLine = strings.TrimSpace(lastLine[:idx])
	}
	for _, suf := range []string{"=", "->", "|>", "<|", ">>", "<<", "&&", "||", "::", "+", "-", "*", "/", "^", "|", "\\"} {
		if strings.HasSuffix(lastLine, suf) {
			return true
		}
	}
	fields := strings.Fields(lastLine)
	if len(fields) > 0 {
		switch fields[len(fields)-1] {
		case "then", "else", "with", "do", "in", "try", "finally", "of":
			return true
		}
	}
	return false
}

// RunInteractive runs a stateful, multiline interactive REPL loop over in and out.
func RunInteractive(in io.Reader, out io.Writer) error {
	sess := NewSession(out)
	scanner := bufio.NewScanner(in)
	fmt.Fprintln(out, "FML Interactive REPL (type :help for commands, :quit to exit)")
	var pending []string
	flushPending := func() {
		if len(pending) == 0 {
			return
		}
		src := strings.Join(pending, "\n")
		pending = pending[:0]
		res, err := sess.EvalLine(src)
		if err != nil {
			fmt.Fprintf(out, "error: %v\n", err)
			return
		}
		if res != "" {
			fmt.Fprintln(out, res)
		}
	}

	for {
		if len(pending) == 0 {
			fmt.Fprint(out, "fml> ")
		} else {
			fmt.Fprint(out, "   | ")
		}
		if !scanner.Scan() {
			flushPending()
			fmt.Fprintln(out)
			return scanner.Err()
		}
		rawLine := scanner.Text()
		trimmed := strings.TrimSpace(rawLine)
		if len(pending) == 0 {
			if trimmed == ":quit" || trimmed == ":q" || trimmed == "exit" {
				return nil
			}
			if trimmed == "" {
				continue
			}
			if isIncompleteREPLInput(rawLine) {
				pending = append(pending, rawLine)
				continue
			}
			res, err := sess.EvalLine(rawLine)
			if err != nil {
				fmt.Fprintf(out, "error: %v\n", err)
				continue
			}
			if res != "" {
				fmt.Fprintln(out, res)
			}
			continue
		}

		// Accumulating a multiline block:
		// An empty line or a line ending with `;;` submits the accumulated block.
		if trimmed == "" {
			flushPending()
			continue
		}
		pending = append(pending, rawLine)
		if strings.HasSuffix(trimmed, ";;") {
			flushPending()
		}
	}
}

// FormatFile parses an FML source file and formats it using Wadler's Pretty layout engine.
func FormatFile(path string, maxWidth int) (string, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	return FormatSource(b, maxWidth)
}

type sourceComment struct {
	offset     int
	end        int
	line       int
	endLine    int
	text       string
	isTrailing bool
}

// extractComments scans FML source bytes and returns all `//` line comments and
// nested `(* ... *)` block comments with their byte offsets and line positions.
func extractComments(src []byte) []sourceComment {
	var out []sourceComment
	n := len(src)
	line := 1
	codeOnLine := false

	for i := 0; i < n; {
		b := src[i]
		if b == '\n' {
			line++
			codeOnLine = false
			i++
			continue
		}
		if b == ' ' || b == '\t' || b == '\r' {
			i++
			continue
		}
		// Skip triple-quoted raw strings ("""..."""), verbatim strings (@"..."),
		// normal/interpolated strings, and char literals so `//` or `(*` inside them are ignored.
		if b == '"' && i+2 < n && src[i+1] == '"' && src[i+2] == '"' {
			codeOnLine = true
			i += 3
			for i < n {
				if src[i] == '\n' {
					line++
					i++
					continue
				}
				if src[i] == '"' && i+2 < n && src[i+1] == '"' && src[i+2] == '"' {
					i += 3
					break
				}
				i++
			}
			continue
		}
		if b == '@' && i+1 < n && src[i+1] == '"' {
			codeOnLine = true
			i += 2
			for i < n {
				if src[i] == '\n' {
					line++
					i++
					continue
				}
				if src[i] == '"' {
					if i+1 < n && src[i+1] == '"' {
						i += 2
						continue
					}
					i++
					break
				}
				i++
			}
			continue
		}
		if b == '"' || (b == '$' && i+1 < n && src[i+1] == '"') {
			codeOnLine = true
			if b == '$' {
				i += 2
			} else {
				i++
			}
			for i < n {
				c := src[i]
				if c == '\\' && i+1 < n {
					if src[i+1] == '\n' {
						line++
					}
					i += 2
					continue
				}
				if c == '\n' {
					line++
				}
				if c == '"' {
					i++
					break
				}
				i++
			}
			continue
		}
		// Line comment: // ...
		if b == '/' && i+1 < n && src[i+1] == '/' {
			start := i
			startLine := line
			i += 2
			for i < n && src[i] != '\n' {
				i++
			}
			end := i
			txt := strings.TrimRight(string(src[start:end]), "\r")
			out = append(out, sourceComment{
				offset:     start,
				end:        end,
				line:       startLine,
				endLine:    startLine,
				text:       txt,
				isTrailing: codeOnLine,
			})
			continue
		}
		// Nested block comment: (* ... *)
		if b == '(' && i+1 < n && src[i+1] == '*' {
			start := i
			startLine := line
			depth := 1
			i += 2
			for i < n && depth > 0 {
				if src[i] == '\n' {
					line++
					i++
					continue
				}
				if src[i] == '(' && i+1 < n && src[i+1] == '*' {
					depth++
					i += 2
					continue
				}
				if src[i] == '*' && i+1 < n && src[i+1] == ')' {
					depth--
					i += 2
					continue
				}
				i++
			}
			txt := string(src[start:i])
			if depth > 0 {
				txt = strings.TrimRight(txt, "\r\n")
			}
			out = append(out, sourceComment{
				offset:     start,
				end:        i,
				line:       startLine,
				endLine:    line,
				text:       txt,
				isTrailing: codeOnLine,
			})
			continue
		}
		codeOnLine = true
		i++
	}
	return out
}

type commentFormatter struct {
	arena    *ast.Arena
	tokens   []token.Token
	comments []sourceComment
	next     int
}

func (cf *commentFormatter) nodeStartToken(id ast.NodeID, allowZero bool) (token.Token, bool) {
	if id == ast.NoNode || int(id) >= len(cf.arena.Nodes) {
		return token.Token{}, false
	}
	n := cf.arena.Get(id)
	if n.Kind == ast.KindMatchArm {
		if tk, ok := cf.nodeStartToken(ast.NodeID(n.Left), false); ok {
			// Walk back to the preceding `|` token on the same line if present.
			for idx := int(cf.arena.Get(ast.NodeID(n.Left)).TokenIdx) - 1; idx >= 0; idx-- {
				if cf.tokens[idx].Line != tk.Line {
					break
				}
				if cf.tokens[idx].Kind == token.TokenPipe {
					return cf.tokens[idx], true
				}
			}
			return tk, true
		}
	}
	if int(n.TokenIdx) < len(cf.tokens) && (n.TokenIdx > 0 || allowZero) {
		return cf.tokens[n.TokenIdx], true
	}
	switch n.Kind {
	case ast.KindProgram, ast.KindBlock, ast.KindTuple, ast.KindList, ast.KindArray,
		ast.KindRecordLit, ast.KindPatTuple, ast.KindPatList, ast.KindPatRecord, ast.KindSig:
		if ch := cf.arena.ExtraSlice(n.Left, n.Right); len(ch) > 0 {
			return cf.nodeStartToken(ast.NodeID(ch[0]), allowZero)
		}
	default:
		if n.Left != 0 {
			if tk, ok := cf.nodeStartToken(ast.NodeID(n.Left), allowZero); ok {
				return tk, true
			}
		}
		if n.Right != 0 {
			if tk, ok := cf.nodeStartToken(ast.NodeID(n.Right), allowZero); ok {
				return tk, true
			}
		}
	}
	if allowZero && len(cf.tokens) > 0 {
		return cf.tokens[0], true
	}
	return token.Token{}, false
}

func (cf *commentFormatter) takeLeadingDocs(beforeOffset int) []*stdlib.Doc {
	var docs []*stdlib.Doc
	for cf.next < len(cf.comments) && cf.comments[cf.next].offset < beforeOffset {
		c := cf.comments[cf.next]
		cf.next++
		docs = append(docs, dText(c.text), dHardLine())
	}
	return docs
}

func (cf *commentFormatter) takeTrailingDoc(line int, nextOffset int) *stdlib.Doc {
	if cf.next < len(cf.comments) {
		c := cf.comments[cf.next]
		if c.isTrailing && c.line == line && (nextOffset < 0 || c.offset < nextOffset) {
			cf.next++
			return dSeq(dText(" "), dText(c.text))
		}
	}
	return nil
}

func (cf *commentFormatter) formatStmtList(children []uint32, allowZeroFirst bool) *stdlib.Doc {
	var parts []*stdlib.Doc
	for i, chID := range children {
		id := ast.NodeID(chID)
		tk, hasTok := cf.nodeStartToken(id, allowZeroFirst && i == 0)
		nextOff := -1
		if i+1 < len(children) {
			if ntk, ok := cf.nodeStartToken(ast.NodeID(children[i+1]), false); ok {
				nextOff = int(ntk.Start)
			}
		}
		if i > 0 {
			parts = append(parts, dHardLine())
		}
		if hasTok {
			parts = append(parts, cf.takeLeadingDocs(int(tk.Start))...)
		}
		stmtDoc := cf.formatDoc(id, allowZeroFirst && i == 0)
		parts = append(parts, stmtDoc)
		if hasTok && !isMultilineNode(cf.arena, id) {
			if trail := cf.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
				parts = append(parts, trail)
			}
		}
	}
	return dSeq(parts...)
}

func (cf *commentFormatter) formatDoc(id ast.NodeID, allowZero bool) *stdlib.Doc {
	if id == ast.NoNode {
		return dText("()")
	}
	n := *cf.arena.Get(id)
	s := cf.arena.Strings
	switch n.Kind {
	case ast.KindProgram, ast.KindBlock:
		return cf.formatStmtList(cf.arena.ExtraSlice(n.Left, n.Right), allowZero)

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		kw := "let "
		if n.Kind == ast.KindLetMutable {
			kw = "let mutable "
		} else if n.Kind == ast.KindLetRec {
			kw = "let rec "
		} else if n.Kind == ast.KindUse || n.Flags&ast.FlagUse != 0 {
			kw = "let use "
		}
		if n.Op == 1 {
			extra := cf.arena.ExtraSlice(n.Left, 3)
			patID := ast.NodeID(extra[0])
			patNode := cf.arena.Get(patID)
			patDoc := astToDoc(cf.arena, patID)
			switch patNode.Kind {
			case ast.KindPatConst, ast.KindPatTypeTest, ast.KindPatCons, ast.KindPatAs, ast.KindPatAnd:
				patDoc = dSeq(dText("("), patDoc, dText(")"))
			}
			rhsID := ast.NodeID(extra[1])
			inBodyID := ast.NodeID(extra[2])
			rhsDoc := cf.formatDoc(rhsID, false)
			letDoc := dSeq(dText(kw), patDoc, dText(" ="), dNest(4, dSeq(dLine(), rhsDoc)))
			if !isMultilineNode(cf.arena, rhsID) {
				letDoc = dGroup(letDoc)
			}
			if inBodyID != ast.NoNode {
				inDoc := cf.formatDoc(inBodyID, false)
				return dGroup(dSeq(letDoc, dText(" in"), dLine(), inDoc))
			}
			return letDoc
		}
		name := s.String(token.StringID(n.Data))
		var params []string
		rhsID := ast.NodeID(n.Left)
		for rhsID != ast.NoNode {
			rn := *cf.arena.Get(rhsID)
			if rn.Kind == ast.KindLambda {
				pStr, nextRHS := formatLambdaParam(cf.arena, rn)
				params = append(params, pStr)
				rhsID = nextRHS
			} else {
				break
			}
		}
		header := kw + name
		if len(params) > 0 {
			header += " " + strings.Join(params, " ")
		}
		header += " ="
		rhsDoc := cf.formatDoc(rhsID, false)
		letDoc := dSeq(dText(header), dNest(4, dSeq(dLine(), rhsDoc)))
		if !isMultilineNode(cf.arena, rhsID) {
			letDoc = dGroup(letDoc)
		}
		if n.Right != 0 {
			inNode := cf.arena.Get(ast.NodeID(n.Right))
			inDoc := cf.formatDoc(ast.NodeID(n.Right), false)
			if n.Kind == ast.KindLetRec && inNode.Kind == ast.KindLetRec {
				andStr := stdlib.Pretty(80, inDoc)
				andStr = strings.TrimPrefix(andStr, "let rec ")
				return dSeq(letDoc, dHardLine(), dText("and "+andStr))
			}
			return dGroup(dSeq(letDoc, dText(" in"), dLine(), inDoc))
		}
		return letDoc

	case ast.KindModule:
		name := s.String(token.StringID(n.Data))
		if n.Left == 0 {
			if n.Right != 0 {
				return dSeq(dText("module "+name+" : "), astToDoc(cf.arena, ast.NodeID(n.Right)))
			}
			return dText("module " + name)
		}
		bodyID := ast.NodeID(n.Left)
		bodyNode := *cf.arena.Get(bodyID)
		if bodyNode.Kind == ast.KindIdent {
			if n.Right != 0 {
				sigDoc := astToDoc(cf.arena, ast.NodeID(n.Right))
				return dSeq(dText("module "+name+" : "), sigDoc, dText(" = "), astToDoc(cf.arena, bodyID))
			}
			return dSeq(dText("module "+name+" = "), astToDoc(cf.arena, bodyID))
		}
		if bodyNode.Kind == ast.KindApply &&
			cf.arena.Get(ast.NodeID(bodyNode.Left)).Kind == ast.KindIdent &&
			cf.arena.Get(ast.NodeID(bodyNode.Right)).Kind == ast.KindIdent {
			appDoc := dSeq(astToDoc(cf.arena, ast.NodeID(bodyNode.Left)), dText("("), astToDoc(cf.arena, ast.NodeID(bodyNode.Right)), dText(")"))
			if n.Right != 0 {
				return dSeq(dText("module "+name+" : "), astToDoc(cf.arena, ast.NodeID(n.Right)), dText(" = "), appDoc)
			}
			return dSeq(dText("module "+name+" = "), appDoc)
		}
		if bodyNode.Kind == ast.KindBlock && bodyNode.Right == 0 {
			if n.Right != 0 {
				sigDoc := astToDoc(cf.arena, ast.NodeID(n.Right))
				return dSeq(dText("module "+name+" : "), sigDoc, dText(" = struct end"))
			}
			return dText("module " + name + " = struct end")
		}
		bodyDoc := cf.formatDoc(bodyID, false)
		if n.Right != 0 {
			sigDoc := astToDoc(cf.arena, ast.NodeID(n.Right))
			return dSeq(dText("module "+name+" : "), sigDoc, dText(" ="), dNest(4, dSeq(dHardLine(), bodyDoc)))
		}
		return dSeq(dText("module "+name+" ="), dNest(4, dSeq(dHardLine(), bodyDoc)))

	case ast.KindMatch:
		scrutDoc := astToDoc(cf.arena, ast.NodeID(n.Left))
		armsBlock := cf.arena.Get(ast.NodeID(n.Right))
		arms := cf.arena.ExtraSlice(armsBlock.Left, armsBlock.Right)
		var armDocs []*stdlib.Doc
		for i, armID := range arms {
			aid := ast.NodeID(armID)
			tk, hasTok := cf.nodeStartToken(aid, false)
			nextOff := -1
			if i+1 < len(arms) {
				if ntk, ok := cf.nodeStartToken(ast.NodeID(arms[i+1]), false); ok {
					nextOff = int(ntk.Start)
				}
			}
			armDocs = append(armDocs, dHardLine())
			if hasTok {
				armDocs = append(armDocs, cf.takeLeadingDocs(int(tk.Start))...)
			}
			armDoc := cf.formatDoc(aid, false)
			armDocs = append(armDocs, armDoc)
			if hasTok && !isMultilineNode(cf.arena, ast.NodeID(cf.arena.Get(aid).Right)) {
				if trail := cf.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
					armDocs = append(armDocs, trail)
				}
			}
		}
		return dSeq(append([]*stdlib.Doc{dText("match "), scrutDoc, dText(" with")}, armDocs...)...)

	case ast.KindMatchArm:
		patDoc := astToDoc(cf.arena, ast.NodeID(n.Left))
		var guardDoc *stdlib.Doc
		if n.Data != 0 {
			gn := cf.arena.Get(ast.NodeID(n.Data))
			guardDoc = dSeq(dText(" when "), astToDoc(cf.arena, ast.NodeID(gn.Left)))
		}
		bodyID := ast.NodeID(n.Right)
		bodyDoc := cf.formatDoc(bodyID, false)
		armDoc := dSeq(dText("| "), patDoc, guardDoc, dText(" ->"), dNest(4, dSeq(dLine(), bodyDoc)))
		if !isMultilineNode(cf.arena, bodyID) {
			return dGroup(armDoc)
		}
		return armDoc

	case ast.KindTryWith:
		bodyDoc := cf.formatDoc(ast.NodeID(n.Left), false)
		armsBlock := cf.arena.Get(ast.NodeID(n.Right))
		arms := cf.arena.ExtraSlice(armsBlock.Left, armsBlock.Right)
		var armDocs []*stdlib.Doc
		for _, armID := range arms {
			aid := ast.NodeID(armID)
			armDocs = append(armDocs, dHardLine())
			if tk, ok := cf.nodeStartToken(aid, false); ok {
				armDocs = append(armDocs, cf.takeLeadingDocs(int(tk.Start))...)
			}
			armDocs = append(armDocs, cf.formatDoc(aid, false))
		}
		return dSeq(append([]*stdlib.Doc{
			dText("try"),
			dNest(4, dSeq(dHardLine(), bodyDoc)),
			dHardLine(), dText("with"),
		}, armDocs...)...)

	case ast.KindCompExpr, ast.KindSeq:
		bName := s.String(token.StringID(n.Data))
		bodyDoc := cf.formatDoc(ast.NodeID(n.Left), false)
		return dSeq(dText(bName+" {"), dNest(4, dSeq(dHardLine(), bodyDoc)), dHardLine(), dText("}"))

	case ast.KindAttr:
		attrDoc := dText("[<" + s.String(token.StringID(n.Data)) + ">]")
		if n.Left != 0 {
			return dSeq(attrDoc, dHardLine(), cf.formatDoc(ast.NodeID(n.Left), false))
		}
		return attrDoc

	default:
		return astToDoc(cf.arena, id)
	}
}

// FormatSource parses src into an ast.Arena and pretty-prints it within maxWidth columns
// using the Wadler algebraic document layout engine (stdlib.Doc / stdlib.Pretty),
// preserving `//` and `(* ... *)` comments.
func FormatSource(src []byte, maxWidth int) (string, error) {
	if maxWidth <= 0 {
		maxWidth = 80
	}
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		return "", err
	}
	prog := p.Arena.Get(root)
	children := p.Arena.ExtraSlice(prog.Left, prog.Right)
	comments := extractComments(src)
	if len(comments) == 0 {
		var lines []string
		for _, chID := range children {
			doc := astToDoc(p.Arena, ast.NodeID(chID))
			lines = append(lines, stdlib.Pretty(maxWidth, doc))
		}
		return strings.Join(lines, "\n") + "\n", nil
	}

	cf := &commentFormatter{
		arena:    p.Arena,
		tokens:   p.Tokens(),
		comments: comments,
	}
	var lines []string
	for i, chID := range children {
		id := ast.NodeID(chID)
		tk, hasTok := cf.nodeStartToken(id, i == 0)
		nextOff := -1
		if i+1 < len(children) {
			if ntk, ok := cf.nodeStartToken(ast.NodeID(children[i+1]), false); ok {
				nextOff = int(ntk.Start)
			}
		}
		if hasTok {
			for cf.next < len(cf.comments) && cf.comments[cf.next].offset < int(tk.Start) {
				lines = append(lines, cf.comments[cf.next].text)
				cf.next++
			}
		}
		doc := cf.formatDoc(id, i == 0)
		rendered := stdlib.Pretty(maxWidth, doc)
		if hasTok && !strings.Contains(rendered, "\n") {
			if cf.next < len(cf.comments) {
				c := cf.comments[cf.next]
				if c.isTrailing && c.line == int(tk.Line) && (nextOff < 0 || c.offset < nextOff) {
					rendered += " " + c.text
					cf.next++
				}
			}
		}
		lines = append(lines, rendered)
	}
	for cf.next < len(cf.comments) {
		lines = append(lines, cf.comments[cf.next].text)
		cf.next++
	}
	return strings.Join(lines, "\n") + "\n", nil
}

func dText(s string) *stdlib.Doc {
	return &stdlib.Doc{Kind: stdlib.DocText, Text: s}
}

func dLine() *stdlib.Doc {
	return &stdlib.Doc{Kind: stdlib.DocLine}
}

func dHardLine() *stdlib.Doc {
	return &stdlib.Doc{Kind: stdlib.DocHardLine}
}

func dCat(a, b *stdlib.Doc) *stdlib.Doc {
	return &stdlib.Doc{Kind: stdlib.DocCat, Left: a, Right: b}
}

func dSeq(docs ...*stdlib.Doc) *stdlib.Doc {
	var res *stdlib.Doc
	for _, d := range docs {
		if d == nil {
			continue
		}
		if res == nil {
			res = d
		} else {
			res = dCat(res, d)
		}
	}
	if res == nil {
		return &stdlib.Doc{Kind: stdlib.DocNil}
	}
	return res
}

func dGroup(d *stdlib.Doc) *stdlib.Doc {
	return &stdlib.Doc{Kind: stdlib.DocGroup, Left: d}
}

func dNest(indent int, d *stdlib.Doc) *stdlib.Doc {
	return &stdlib.Doc{Kind: stdlib.DocNest, Indent: indent, Left: d}
}

func isMultilineNode(arena *ast.Arena, id ast.NodeID) bool {
	if id == ast.NoNode {
		return false
	}
	switch arena.Get(id).Kind {
	case ast.KindBlock, ast.KindMatch, ast.KindTryWith, ast.KindTryFinally,
		ast.KindCompExpr, ast.KindSeq, ast.KindWhile, ast.KindForIn, ast.KindForTo,
		ast.KindModule, ast.KindFunctor, ast.KindSig,
		ast.KindClass, ast.KindInterface, ast.KindTypeExt, ast.KindAttr:
		return true
	default:
		return false
	}
}

func fieldRecvNeedsParens(arena *ast.Arena, recvID ast.NodeID) bool {
	if recvID == ast.NoNode {
		return false
	}
	switch arena.Get(recvID).Kind {
	case ast.KindInt, ast.KindFloat, ast.KindApply, ast.KindInfix, ast.KindPrefix,
		ast.KindLambda, ast.KindIf, ast.KindMatch, ast.KindLet, ast.KindLetMutable,
		ast.KindLetRec, ast.KindPipeRight, ast.KindPipeLeft, ast.KindCompose:
		return true
	default:
		return false
	}
}

func needsApplyArgParens(arena *ast.Arena, argNode *ast.Node) bool {
	switch argNode.Kind {
	case ast.KindApply, ast.KindInfix, ast.KindPrefix, ast.KindLambda,
		ast.KindPipeRight, ast.KindPipeLeft, ast.KindCompose, ast.KindRange,
		ast.KindMutate, ast.KindIf, ast.KindMatch, ast.KindTryWith, ast.KindTryFinally,
		ast.KindRaise, ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse,
		ast.KindCompExpr, ast.KindSeq, ast.KindWhile, ast.KindForIn, ast.KindForTo,
		ast.KindResult:
		return true
	case ast.KindFieldAccess:
		return fieldRecvNeedsParens(arena, ast.NodeID(argNode.Left))
	case ast.KindOption:
		return argNode.Left != 0
	default:
		return false
	}
}

func needsApplyFnParens(fnNode *ast.Node) bool {
	switch fnNode.Kind {
	case ast.KindLambda, ast.KindInfix, ast.KindPrefix, ast.KindPipeRight, ast.KindPipeLeft,
		ast.KindCompose, ast.KindIf, ast.KindMatch, ast.KindTryWith, ast.KindTryFinally,
		ast.KindRaise, ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse, ast.KindMutate:
		return true
	default:
		return false
	}
}

func escapeFMLString(str string) string {
	var b strings.Builder
	b.Grow(len(str) + 2)
	b.WriteByte('"')
	for i := 0; i < len(str); i++ {
		switch str[i] {
		case '\\':
			b.WriteString(`\\`)
		case '"':
			b.WriteString(`\"`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		default:
			b.WriteByte(str[i])
		}
	}
	b.WriteByte('"')
	return b.String()
}

func escapeInterpLiteral(str string) string {
	var b strings.Builder
	for i := 0; i < len(str); i++ {
		switch str[i] {
		case '\\':
			b.WriteString(`\\`)
		case '"':
			b.WriteString(`\"`)
		case '\n':
			b.WriteString(`\n`)
		case '\t':
			b.WriteString(`\t`)
		case '\r':
			b.WriteString(`\r`)
		case '{':
			b.WriteString("{{")
		case '}':
			b.WriteString("}}")
		default:
			b.WriteByte(str[i])
		}
	}
	return b.String()
}

func formatLambdaParam(arena *ast.Arena, rn ast.Node) (string, ast.NodeID) {
	s := arena.Strings
	paramName := s.String(token.StringID(rn.Data))
	nextRHS := ast.NodeID(rn.Right)
	if rn.Left != 0 {
		pn := arena.Get(ast.NodeID(rn.Left))
		switch pn.Kind {
		case ast.KindUnit:
			return "()", nextRHS
		case ast.KindTypeAnnot:
			pName := s.String(token.StringID(pn.Data))
			if pn.Op == uint16(token.TokenQMark) {
				pName = "?" + pName
			}
			tyStr := stdlib.Pretty(80, astToDoc(arena, ast.NodeID(pn.Right)))
			return "(" + pName + ": " + tyStr + ")", nextRHS
		case ast.KindIdent:
			if pn.Op == uint16(token.TokenQMark) {
				return "?" + paramName, nextRHS
			}
		}
	}
	if strings.HasPrefix(paramName, "__tup_arg_") && nextRHS != ast.NoNode {
		bn := arena.Get(nextRHS)
		if bn.Kind == ast.KindLet && bn.Op == 1 {
			extra := arena.ExtraSlice(bn.Left, 3)
			patStr := stdlib.Pretty(80, astToDoc(arena, ast.NodeID(extra[0])))
			return patStr, ast.NodeID(extra[2])
		}
	}
	return paramName, nextRHS
}

func astToDoc(arena *ast.Arena, id ast.NodeID) *stdlib.Doc {
	if id == ast.NoNode {
		return dText("()")
	}
	n := *arena.Get(id)
	s := arena.Strings

	switch n.Kind {
	case ast.KindUnit:
		return dText("()")
	case ast.KindBool:
		if n.Data != 0 {
			return dText("true")
		}
		return dText("false")
	case ast.KindInt:
		return dText(fmt.Sprintf("%d", int64(n.Data)))
	case ast.KindFloat:
		str := fmt.Sprintf("%g", math.Float64frombits(n.Data))
		if !strings.ContainsAny(str, ".eE") {
			str += ".0"
		}
		return dText(str)
	case ast.KindString:
		return dText(escapeFMLString(s.String(token.StringID(n.Data))))
	case ast.KindIdent, ast.KindTypeIdent:
		return dText(s.String(token.StringID(n.Data)))

	case ast.KindProgram, ast.KindBlock:
		ch := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dHardLine())
			}
			d := astToDoc(arena, ast.NodeID(c))
			if n.Kind == ast.KindBlock && n.Flags&ast.FlagRec != 0 && i > 0 {
				rendered := stdlib.Pretty(1000, d)
				if strings.HasPrefix(rendered, "type ") {
					d = dText("and " + strings.TrimPrefix(rendered, "type "))
				}
			}
			parts = append(parts, d)
		}
		return dSeq(parts...)

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		kw := "let "
		if n.Kind == ast.KindLetMutable {
			kw = "let mutable "
		} else if n.Kind == ast.KindLetRec {
			kw = "let rec "
		} else if n.Kind == ast.KindUse || n.Flags&ast.FlagUse != 0 {
			kw = "let use "
		}
		if n.Op == 1 {
			extra := arena.ExtraSlice(n.Left, 3)
			patID := ast.NodeID(extra[0])
			patNode := arena.Get(patID)
			patDoc := astToDoc(arena, patID)
			switch patNode.Kind {
			case ast.KindPatConst, ast.KindPatTypeTest, ast.KindPatCons, ast.KindPatAs, ast.KindPatAnd:
				patDoc = dSeq(dText("("), patDoc, dText(")"))
			}
			rhsID := ast.NodeID(extra[1])
			inBodyID := ast.NodeID(extra[2])
			rhsDoc := astToDoc(arena, rhsID)
			letDoc := dSeq(dText(kw), patDoc, dText(" ="), dNest(4, dSeq(dLine(), rhsDoc)))
			if !isMultilineNode(arena, rhsID) {
				letDoc = dGroup(letDoc)
			}
			if inBodyID != ast.NoNode {
				inDoc := astToDoc(arena, inBodyID)
				return dGroup(dSeq(letDoc, dText(" in"), dLine(), inDoc))
			}
			return letDoc
		}
		name := s.String(token.StringID(n.Data))
		var params []string
		rhsID := ast.NodeID(n.Left)
		for rhsID != ast.NoNode {
			rn := *arena.Get(rhsID)
			if rn.Kind == ast.KindLambda {
				pStr, nextRHS := formatLambdaParam(arena, rn)
				params = append(params, pStr)
				rhsID = nextRHS
			} else {
				break
			}
		}
		header := kw + name
		if len(params) > 0 {
			header += " " + strings.Join(params, " ")
		}
		header += " ="
		rhsDoc := astToDoc(arena, rhsID)
		letDoc := dSeq(dText(header), dNest(4, dSeq(dLine(), rhsDoc)))
		if !isMultilineNode(arena, rhsID) {
			letDoc = dGroup(letDoc)
		}
		if n.Right != 0 {
			inNode := arena.Get(ast.NodeID(n.Right))
			inDoc := astToDoc(arena, ast.NodeID(n.Right))
			if n.Kind == ast.KindLetRec && inNode.Kind == ast.KindLetRec {
				andStr := stdlib.Pretty(80, inDoc)
				andStr = strings.TrimPrefix(andStr, "let rec ")
				return dSeq(letDoc, dLine(), dText("and "+andStr))
			}
			return dGroup(dSeq(letDoc, dText(" in"), dLine(), inDoc))
		}
		return letDoc

	case ast.KindLambda:
		pStr, nextRHS := formatLambdaParam(arena, n)
		body := astToDoc(arena, nextRHS)
		lamDoc := dSeq(dText("fn "+pStr+" ->"), dNest(4, dSeq(dLine(), body)))
		if !isMultilineNode(arena, nextRHS) {
			return dGroup(lamDoc)
		}
		return lamDoc

	case ast.KindTypeAnnot:
		return dSeq(dText("("), astToDoc(arena, ast.NodeID(n.Left)), dText(": "), astToDoc(arena, ast.NodeID(n.Right)), dText(")"))

	case ast.KindInfix:
		lDoc := astToDoc(arena, ast.NodeID(n.Left))
		rDoc := astToDoc(arena, ast.NodeID(n.Right))
		opKind := token.TokenKind(n.Op)
		opStr := opKind.String()
		if opKind == token.TokenAssign {
			return dGroup(dSeq(lDoc, dText(" "+opStr+" "), rDoc))
		}
		return dGroup(dSeq(lDoc, dText(" "+opStr), dNest(4, dSeq(dLine(), rDoc))))

	case ast.KindPrefix:
		inner := astToDoc(arena, ast.NodeID(n.Left))
		if token.TokenKind(n.Op) == token.TokenNot {
			return dSeq(dText("not "), inner)
		}
		return dSeq(dText("-"), inner)

	case ast.KindPipeRight:
		lDoc := astToDoc(arena, ast.NodeID(n.Left))
		rDoc := astToDoc(arena, ast.NodeID(n.Right))
		return dGroup(dSeq(lDoc, dNest(4, dSeq(dLine(), dText("|> "), rDoc))))

	case ast.KindPipeLeft:
		lDoc := astToDoc(arena, ast.NodeID(n.Left))
		rDoc := astToDoc(arena, ast.NodeID(n.Right))
		return dGroup(dSeq(lDoc, dText(" <| "), rDoc))

	case ast.KindCompose:
		lDoc := astToDoc(arena, ast.NodeID(n.Left))
		rDoc := astToDoc(arena, ast.NodeID(n.Right))
		op := " >> "
		if n.Flags&ast.FlagBackward != 0 {
			op = " << "
		}
		return dGroup(dSeq(lDoc, dText(op), rDoc))

	case ast.KindRange:
		return dSeq(astToDoc(arena, ast.NodeID(n.Left)), dText(" .. "), astToDoc(arena, ast.NodeID(n.Right)))

	case ast.KindMutate:
		return dGroup(dSeq(astToDoc(arena, ast.NodeID(n.Left)), dText(" <- "), astToDoc(arena, ast.NodeID(n.Right))))

	case ast.KindApply:
		fnNode := arena.Get(ast.NodeID(n.Left))
		fnDoc := astToDoc(arena, ast.NodeID(n.Left))
		if needsApplyFnParens(fnNode) {
			fnDoc = dSeq(dText("("), fnDoc, dText(")"))
		}
		argNode := arena.Get(ast.NodeID(n.Right))
		argDoc := astToDoc(arena, ast.NodeID(n.Right))
		if needsApplyArgParens(arena, argNode) {
			argDoc = dSeq(dText("("), argDoc, dText(")"))
		}
		return dGroup(dSeq(fnDoc, dText(" "), argDoc))

	case ast.KindOption:
		if n.Data == 0 {
			return dText("None")
		}
		argID := ast.NodeID(n.Left)
		argNode := arena.Get(argID)
		argDoc := astToDoc(arena, argID)
		if needsApplyArgParens(arena, argNode) {
			argDoc = dSeq(dText("("), argDoc, dText(")"))
		}
		return dSeq(dText("Some "), argDoc)

	case ast.KindResult:
		ctor := "Error "
		if n.Data != 0 {
			ctor = "Ok "
		}
		argID := ast.NodeID(n.Left)
		argNode := arena.Get(argID)
		argDoc := astToDoc(arena, argID)
		if needsApplyArgParens(arena, argNode) {
			argDoc = dSeq(dText("("), argDoc, dText(")"))
		}
		return dSeq(dText(ctor), argDoc)

	case ast.KindIf:
		cDoc := astToDoc(arena, ast.NodeID(n.Left))
		tDoc := astToDoc(arena, ast.NodeID(n.Right))
		if n.Data != 0 {
			eDoc := astToDoc(arena, ast.NodeID(n.Data))
			return dGroup(dSeq(
				dText("if "), cDoc, dText(" then"),
				dNest(4, dSeq(dLine(), tDoc)),
				dLine(), dText("else"),
				dNest(4, dSeq(dLine(), eDoc)),
			))
		}
		return dGroup(dSeq(dText("if "), cDoc, dText(" then"), dNest(4, dSeq(dLine(), tDoc))))

	case ast.KindMatch:
		scrutDoc := astToDoc(arena, ast.NodeID(n.Left))
		armsBlock := arena.Get(ast.NodeID(n.Right))
		arms := arena.ExtraSlice(armsBlock.Left, armsBlock.Right)
		var armDocs []*stdlib.Doc
		for _, armID := range arms {
			armDocs = append(armDocs, dLine(), astToDoc(arena, ast.NodeID(armID)))
		}
		return dSeq(append([]*stdlib.Doc{dText("match "), scrutDoc, dText(" with")}, armDocs...)...)

	case ast.KindMatchArm:
		patDoc := astToDoc(arena, ast.NodeID(n.Left))
		var guardDoc *stdlib.Doc
		if n.Data != 0 {
			gn := arena.Get(ast.NodeID(n.Data))
			guardDoc = dSeq(dText(" when "), astToDoc(arena, ast.NodeID(gn.Left)))
		}
		bodyID := ast.NodeID(n.Right)
		bodyDoc := astToDoc(arena, bodyID)
		armDoc := dSeq(dText("| "), patDoc, guardDoc, dText(" ->"), dNest(4, dSeq(dLine(), bodyDoc)))
		if !isMultilineNode(arena, bodyID) {
			return dGroup(armDoc)
		}
		return armDoc

	case ast.KindGuard:
		return dSeq(dText("when "), astToDoc(arena, ast.NodeID(n.Left)))

	case ast.KindPatWildcard:
		return dText("_")
	case ast.KindPatVar:
		return dText(s.String(token.StringID(n.Data)))
	case ast.KindPatConst:
		if n.Left != 0 {
			return astToDoc(arena, ast.NodeID(n.Left))
		}
		return dText("()")
	case ast.KindPatTuple:
		ch := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText(", "))
			}
			parts = append(parts, astToDoc(arena, ast.NodeID(c)))
		}
		if len(ch) == 1 {
			parts = append(parts, dText(","))
		}
		return dSeq(dText("("), dSeq(parts...), dText(")"))
	case ast.KindPatList:
		ch := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			parts = append(parts, astToDoc(arena, ast.NodeID(c)))
		}
		return dSeq(dText("["), dSeq(parts...), dText("]"))
	case ast.KindPatArray:
		ch := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			parts = append(parts, astToDoc(arena, ast.NodeID(c)))
		}
		return dSeq(dText("[| "), dSeq(parts...), dText(" |]"))
	case ast.KindPatCons:
		lID := ast.NodeID(n.Left)
		lNode := arena.Get(lID)
		lDoc := astToDoc(arena, lID)
		if lNode.Kind == ast.KindPatCons || lNode.Kind == ast.KindPatAnd || lNode.Kind == ast.KindPatAs {
			lDoc = dSeq(dText("("), lDoc, dText(")"))
		}
		rID := ast.NodeID(n.Right)
		rNode := arena.Get(rID)
		rDoc := astToDoc(arena, rID)
		if rNode.Kind == ast.KindPatAnd || rNode.Kind == ast.KindPatAs {
			rDoc = dSeq(dText("("), rDoc, dText(")"))
		}
		return dSeq(lDoc, dText(" :: "), rDoc)
	case ast.KindPatRecord:
		fields := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			fn := arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			parts = append(parts, dSeq(dText(fName+" = "), astToDoc(arena, ast.NodeID(fn.Left))))
		}
		return dSeq(dText("{ "), dSeq(parts...), dText(" }"))
	case ast.KindPatDU:
		ctor := s.String(token.StringID(n.Data))
		var parts []*stdlib.Doc
		parts = append(parts, dText(ctor))
		if n.Right != 0 {
			ab := arena.Get(ast.NodeID(n.Right))
			for _, aID := range arena.ExtraSlice(ab.Left, ab.Right) {
				parts = append(parts, dText(" "), astToDoc(arena, ast.NodeID(aID)))
			}
		}
		if n.Left != 0 {
			subID := ast.NodeID(n.Left)
			subNode := arena.Get(subID)
			subDoc := astToDoc(arena, subID)
			if (subNode.Kind == ast.KindPatDU && subNode.Left != 0) ||
				subNode.Kind == ast.KindPatCons || subNode.Kind == ast.KindPatAs || subNode.Kind == ast.KindPatAnd {
				subDoc = dSeq(dText("("), subDoc, dText(")"))
			}
			parts = append(parts, dText(" "), subDoc)
		}
		return dSeq(parts...)
	case ast.KindPatAs:
		innerID := ast.NodeID(n.Left)
		innerNode := arena.Get(innerID)
		innerDoc := astToDoc(arena, innerID)
		if innerNode.Kind == ast.KindPatCons || innerNode.Kind == ast.KindPatAnd || innerNode.Kind == ast.KindPatAs ||
			(innerNode.Kind == ast.KindPatDU && innerNode.Left != 0) {
			innerDoc = dSeq(dText("("), innerDoc, dText(")"))
		}
		return dSeq(innerDoc, dText(" as "+s.String(token.StringID(n.Data))))
	case ast.KindPatAnd:
		lID := ast.NodeID(n.Left)
		rID := ast.NodeID(n.Right)
		lDoc := astToDoc(arena, lID)
		rDoc := astToDoc(arena, rID)
		if arena.Get(lID).Kind == ast.KindPatAs {
			lDoc = dSeq(dText("("), lDoc, dText(")"))
		}
		if arena.Get(rID).Kind == ast.KindPatAs {
			rDoc = dSeq(dText("("), rDoc, dText(")"))
		}
		return dSeq(lDoc, dText(" & "), rDoc)
	case ast.KindPatTypeTest:
		return dText(":? " + s.String(token.StringID(n.Data)))

	case ast.KindTuple:
		ch := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText(", "))
			}
			parts = append(parts, astToDoc(arena, ast.NodeID(c)))
		}
		if len(ch) == 1 {
			parts = append(parts, dText(","))
		}
		return dSeq(dText("("), dSeq(parts...), dText(")"))

	case ast.KindList:
		ch := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			parts = append(parts, astToDoc(arena, ast.NodeID(c)))
		}
		return dSeq(dText("["), dSeq(parts...), dText("]"))

	case ast.KindArray:
		ch := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			parts = append(parts, astToDoc(arena, ast.NodeID(c)))
		}
		if len(parts) == 0 {
			return dText("[||]")
		}
		return dSeq(dText("[| "), dSeq(parts...), dText(" |]"))

	case ast.KindRecordLit:
		fields := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			fn := arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			parts = append(parts, dSeq(dText(fName+" = "), astToDoc(arena, ast.NodeID(fn.Left))))
		}
		if n.Data != 0 {
			return dSeq(dText("{ "), astToDoc(arena, ast.NodeID(n.Data)), dText(" with "), dSeq(parts...), dText(" }"))
		}
		return dSeq(dText("{ "), dSeq(parts...), dText(" }"))

	case ast.KindRecordField:
		fName := s.String(token.StringID(n.Data))
		return dSeq(dText(fName+" = "), astToDoc(arena, ast.NodeID(n.Left)))

	case ast.KindFieldAccess:
		recvID := ast.NodeID(n.Left)
		recvDoc := astToDoc(arena, recvID)
		if fieldRecvNeedsParens(arena, recvID) {
			recvDoc = dSeq(dText("("), recvDoc, dText(")"))
		}
		return dSeq(recvDoc, dText("."+s.String(token.StringID(n.Data))))

	case ast.KindMeasure:
		if n.Left == 0 {
			return dText("[<Measure>] type " + s.String(token.StringID(n.Data)))
		}
		return dSeq(astToDoc(arena, ast.NodeID(n.Left)), dText("<"), astToDoc(arena, ast.NodeID(n.Right)), dText(">"))

	case ast.KindMeasureUnit:
		if n.Op == 0 {
			return dText(s.String(token.StringID(n.Data)))
		}
		opStr := token.TokenKind(n.Op).String()
		return dSeq(astToDoc(arena, ast.NodeID(n.Left)), dText(opStr), astToDoc(arena, ast.NodeID(n.Right)))

	case ast.KindRecordType:
		name := s.String(token.StringID(n.Data))
		if n.Op > 0 {
			tpNodes := arena.ExtraSlice(n.Left+n.Right, uint32(n.Op))
			tpStrs := make([]string, len(tpNodes))
			for i, tpID := range tpNodes {
				tpStrs[i] = s.String(token.StringID(arena.Get(ast.NodeID(tpID)).Data))
			}
			name += "<" + strings.Join(tpStrs, ", ") + ">"
		}
		fields := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			fn := arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			if fn.Flags&ast.FlagMutable != 0 {
				fName = "mutable " + fName
			}
			parts = append(parts, dSeq(dText(fName+": "), astToDoc(arena, ast.NodeID(fn.Left))))
		}
		return dSeq(dText("type "+name+" = { "), dSeq(parts...), dText(" }"))

	case ast.KindDUCase:
		cName := s.String(token.StringID(n.Data))
		if n.Left != 0 {
			return dSeq(dText(cName+" of "), astToDoc(arena, ast.NodeID(n.Left)))
		}
		return dText(cName)

	case ast.KindDUType:
		name := s.String(token.StringID(n.Data))
		if n.Op > 0 {
			tpNodes := arena.ExtraSlice(n.Left+n.Right, uint32(n.Op))
			tpStrs := make([]string, len(tpNodes))
			for i, tpID := range tpNodes {
				tpStrs[i] = s.String(token.StringID(arena.Get(ast.NodeID(tpID)).Data))
			}
			name += "<" + strings.Join(tpStrs, ", ") + ">"
		}
		cases := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, cID := range cases {
			if i > 0 {
				parts = append(parts, dText(" | "))
			}
			cn := arena.Get(ast.NodeID(cID))
			cName := s.String(token.StringID(cn.Data))
			if cn.Left != 0 {
				parts = append(parts, dSeq(dText(cName+" of "), astToDoc(arena, ast.NodeID(cn.Left))))
			} else {
				parts = append(parts, dText(cName))
			}
		}
		return dGroup(dSeq(dText("type "+name+" = "), dSeq(parts...)))

	case ast.KindTypeTuple:
		ch := arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText(" * "))
			}
			cd := astToDoc(arena, ast.NodeID(c))
			if arena.Get(ast.NodeID(c)).Kind == ast.KindTypeArrow {
				cd = dSeq(dText("("), cd, dText(")"))
			}
			parts = append(parts, cd)
		}
		return dSeq(parts...)

	case ast.KindTypeArrow:
		lDoc := astToDoc(arena, ast.NodeID(n.Left))
		if arena.Get(ast.NodeID(n.Left)).Kind == ast.KindTypeArrow {
			lDoc = dSeq(dText("("), lDoc, dText(")"))
		}
		return dSeq(lDoc, dText(" -> "), astToDoc(arena, ast.NodeID(n.Right)))

	case ast.KindTypeApp:
		rightNode := arena.Get(ast.NodeID(n.Right))
		if rightNode.Kind == ast.KindBlock {
			args := arena.ExtraSlice(rightNode.Left, rightNode.Right)
			var parts []*stdlib.Doc
			for i, aID := range args {
				if i > 0 {
					parts = append(parts, dText(", "))
				}
				parts = append(parts, astToDoc(arena, ast.NodeID(aID)))
			}
			return dSeq(astToDoc(arena, ast.NodeID(n.Left)), dText("<"), dSeq(parts...), dText(">"))
		}
		return dSeq(astToDoc(arena, ast.NodeID(n.Left)), dText("<"), astToDoc(arena, ast.NodeID(n.Right)), dText(">"))

	case ast.KindTypeProvider:
		name := s.String(token.StringID(n.Data))
		return dSeq(dText("type "+name+" = "), astToDoc(arena, ast.NodeID(n.Left)), dText("<"), astToDoc(arena, ast.NodeID(n.Right)), dText(">"))

	case ast.KindWhile:
		condDoc := astToDoc(arena, ast.NodeID(n.Left))
		bodyDoc := astToDoc(arena, ast.NodeID(n.Right))
		return dSeq(dText("while "), condDoc, dText(" do"), dNest(4, dSeq(dLine(), bodyDoc)))

	case ast.KindForIn:
		varName := s.String(token.StringID(n.Data))
		collDoc := astToDoc(arena, ast.NodeID(n.Left))
		bodyDoc := astToDoc(arena, ast.NodeID(n.Right))
		return dSeq(dText("for "+varName+" in "), collDoc, dText(" do"), dNest(4, dSeq(dLine(), bodyDoc)))

	case ast.KindForTo:
		varName := s.String(token.StringID(n.Data))
		rn := arena.Get(ast.NodeID(n.Left))
		startDoc := astToDoc(arena, ast.NodeID(rn.Left))
		endDoc := astToDoc(arena, ast.NodeID(rn.Right))
		dir := " to "
		if n.Flags&ast.FlagBackward != 0 {
			dir = " downto "
		}
		bodyDoc := astToDoc(arena, ast.NodeID(n.Right))
		return dSeq(dText("for "+varName+" = "), startDoc, dText(dir), endDoc, dText(" do"), dNest(4, dSeq(dLine(), bodyDoc)))

	case ast.KindCompExpr, ast.KindSeq:
		bName := s.String(token.StringID(n.Data))
		bodyDoc := astToDoc(arena, ast.NodeID(n.Left))
		return dSeq(dText(bName+" {"), dNest(4, dSeq(dHardLine(), bodyDoc)), dHardLine(), dText("}"))

	case ast.KindBindBang:
		kw := "let! "
		if token.TokenKind(n.Op) == token.TokenDoBang {
			return dSeq(dText("do! "), astToDoc(arena, ast.NodeID(n.Left)))
		} else if token.TokenKind(n.Op) == token.TokenUseBang {
			kw = "use! "
		}
		name := s.String(token.StringID(n.Data))
		return dSeq(dText(kw+name+" = "), astToDoc(arena, ast.NodeID(n.Left)))

	case ast.KindReturn:
		kw := "return "
		if token.TokenKind(n.Op) == token.TokenReturnBang {
			kw = "return! "
		} else if token.TokenKind(n.Op) == token.TokenYield {
			kw = "yield "
		} else if token.TokenKind(n.Op) == token.TokenYieldBang {
			kw = "yield! "
		}
		return dSeq(dText(kw), astToDoc(arena, ast.NodeID(n.Left)))

	case ast.KindOpen:
		return dText("open " + s.String(token.StringID(n.Data)))

	case ast.KindNamespace:
		return dText("namespace " + s.String(token.StringID(n.Data)))

	case ast.KindExceptionDecl:
		name := s.String(token.StringID(n.Data))
		if n.Left != 0 {
			return dSeq(dText("exception "+name+" of "), astToDoc(arena, ast.NodeID(n.Left)))
		}
		return dText("exception " + name)

	case ast.KindTryWith:
		bodyDoc := astToDoc(arena, ast.NodeID(n.Left))
		armsBlock := arena.Get(ast.NodeID(n.Right))
		arms := arena.ExtraSlice(armsBlock.Left, armsBlock.Right)
		var armDocs []*stdlib.Doc
		for _, armID := range arms {
			armDocs = append(armDocs, dLine(), astToDoc(arena, ast.NodeID(armID)))
		}
		return dSeq(append([]*stdlib.Doc{
			dText("try"),
			dNest(4, dSeq(dLine(), bodyDoc)),
			dLine(), dText("with"),
		}, armDocs...)...)

	case ast.KindTryFinally:
		bodyDoc := astToDoc(arena, ast.NodeID(n.Left))
		cleanupDoc := astToDoc(arena, ast.NodeID(n.Right))
		return dSeq(
			dText("try"),
			dNest(4, dSeq(dLine(), bodyDoc)),
			dLine(), dText("finally"),
			dNest(4, dSeq(dLine(), cleanupDoc)),
		)

	case ast.KindRaise:
		argID := ast.NodeID(n.Left)
		argNode := arena.Get(argID)
		argDoc := astToDoc(arena, argID)
		if needsApplyArgParens(arena, argNode) {
			argDoc = dSeq(dText("("), argDoc, dText(")"))
		}
		return dSeq(dText("raise "), argDoc)

	case ast.KindInterpolatedString:
		parts := arena.ExtraSlice(n.Left, n.Right)
		docs := make([]*stdlib.Doc, 0, len(parts)+2)
		docs = append(docs, dText(`$"`))
		for _, pID := range parts {
			pn := *arena.Get(ast.NodeID(pID))
			if pn.Kind == ast.KindString {
				docs = append(docs, dText(escapeInterpLiteral(s.String(token.StringID(pn.Data)))))
			} else {
				docs = append(docs, astToDoc(arena, ast.NodeID(pID)))
			}
		}
		docs = append(docs, dText(`"`))
		return dSeq(docs...)

	case ast.KindInterpHole:
		exprStr := strings.ReplaceAll(stdlib.Pretty(1000, astToDoc(arena, ast.NodeID(n.Left))), "\n", " ")
		if n.Data != 0 {
			return dText("{" + exprStr + ":" + s.String(token.StringID(n.Data)) + "}")
		}
		return dText("{" + exprStr + "}")

	case ast.KindAttr:
		attrDoc := dText("[<" + s.String(token.StringID(n.Data)) + ">]")
		if n.Left != 0 {
			return dSeq(attrDoc, dLine(), astToDoc(arena, ast.NodeID(n.Left)))
		}
		return attrDoc

	case ast.KindFunctor:
		name := s.String(token.StringID(n.Data))
		paramNode := *arena.Get(ast.NodeID(n.Left))
		argName := s.String(token.StringID(paramNode.Data))
		paramSpec := "(" + argName + ")"
		if paramNode.Left != 0 {
			paramSpec = "(" + argName + ": " + s.String(token.StringID(paramNode.Left)) + ")"
		}
		bodyDoc := astToDoc(arena, ast.NodeID(n.Right))
		if paramNode.Right != 0 {
			outSigDoc := astToDoc(arena, ast.NodeID(paramNode.Right))
			return dSeq(dText("module "+name+" "+paramSpec+" : "), outSigDoc, dText(" ="), dNest(4, dSeq(dLine(), bodyDoc)))
		}
		return dSeq(dText("module "+name+" "+paramSpec+" ="), dNest(4, dSeq(dLine(), bodyDoc)))

	case ast.KindClass:
		name := s.String(token.StringID(n.Data))
		ctorID := ast.NodeID(n.Left)
		ctorNode := arena.Get(ctorID)
		ctorDoc := astToDoc(arena, ctorID)
		if ctorNode.Kind != ast.KindTypeAnnot && ctorNode.Kind != ast.KindUnit && ctorNode.Kind != ast.KindPatTuple {
			ctorDoc = dSeq(dText("("), ctorDoc, dText(")"))
		}
		membersDoc := astToDoc(arena, ast.NodeID(n.Right))
		return dSeq(dText("type "+name), ctorDoc, dText(" ="), dNest(4, dSeq(dLine(), membersDoc)))

	case ast.KindInterface:
		name := s.String(token.StringID(n.Data))
		membersDoc := astToDoc(arena, ast.NodeID(n.Left))
		return dSeq(dText("type "+name+" ="), dNest(4, dSeq(dLine(), membersDoc)))

	case ast.KindTypeExt:
		name := s.String(token.StringID(n.Data))
		membersDoc := astToDoc(arena, ast.NodeID(n.Left))
		return dSeq(dText("type "+name+" with"), dNest(4, dSeq(dLine(), membersDoc)))

	case ast.KindObjExpr:
		iface := s.String(token.StringID(n.Data))
		membersDoc := astToDoc(arena, ast.NodeID(n.Left))
		return dSeq(dText("{ new "+iface+" with"), dNest(4, dSeq(dLine(), membersDoc)), dLine(), dText("}"))

	case ast.KindMember:
		if token.TokenKind(n.Op) == token.TokenInherit {
			return dSeq(dText("inherit "), astToDoc(arena, ast.NodeID(n.Left)))
		}
		if token.TokenKind(n.Op) == token.TokenVal {
			kw := "val "
			if n.Flags&ast.FlagMutable != 0 {
				kw = "val mutable "
			}
			return dSeq(dText(kw+s.String(token.StringID(n.Data))+" : "), astToDoc(arena, ast.NodeID(n.Left)))
		}
		prefix := ""
		if n.Flags&ast.FlagStatic != 0 {
			prefix += "static "
		}
		if n.Flags&ast.FlagAbstract != 0 {
			return dSeq(dText(prefix+"abstract member "+s.String(token.StringID(n.Data))+" : "), astToDoc(arena, ast.NodeID(n.Left)))
		}
		name := s.String(token.StringID(n.Data))
		var params []string
		rhsID := ast.NodeID(n.Left)
		for rhsID != ast.NoNode {
			rn := *arena.Get(rhsID)
			if rn.Kind == ast.KindLambda {
				pStr, nextRHS := formatLambdaParam(arena, rn)
				params = append(params, pStr)
				rhsID = nextRHS
			} else {
				break
			}
		}
		recv := "_"
		if n.Right != 0 {
			recv = s.String(token.StringID(n.Right))
		}
		header := prefix + "member " + recv + "." + name
		if len(params) > 0 {
			header += " " + strings.Join(params, " ")
		}
		header += " ="
		rhsDoc := astToDoc(arena, rhsID)
		memDoc := dSeq(dText(header), dNest(4, dSeq(dLine(), rhsDoc)))
		if !isMultilineNode(arena, rhsID) {
			return dGroup(memDoc)
		}
		return memDoc

	case ast.KindTypeAlias:
		name := s.String(token.StringID(n.Data))
		header := "type " + name
		if n.Right != 0 {
			pBlock := arena.Get(ast.NodeID(n.Right))
			params := arena.ExtraSlice(pBlock.Left, pBlock.Right)
			if len(params) > 0 {
				var pNames []string
				for _, pID := range params {
					pNames = append(pNames, s.String(token.StringID(arena.Get(ast.NodeID(pID)).Data)))
				}
				header += "<" + strings.Join(pNames, ", ") + ">"
			}
		}
		if n.Flags&ast.FlagAbstract != 0 || n.Left == 0 {
			return dText(header)
		}
		return dSeq(dText(header+" = "), astToDoc(arena, ast.NodeID(n.Left)))

	case ast.KindValDecl:
		name := s.String(token.StringID(n.Data))
		kw := "val "
		if n.Flags&ast.FlagMutable != 0 {
			kw = "val mutable "
		}
		return dSeq(dText(kw+name+" : "), astToDoc(arena, ast.NodeID(n.Left)))

	case ast.KindSig:
		specs := arena.ExtraSlice(n.Left, n.Right)
		var specDocs []*stdlib.Doc
		for i, spID := range specs {
			if i > 0 {
				specDocs = append(specDocs, dLine())
			}
			specDocs = append(specDocs, astToDoc(arena, ast.NodeID(spID)))
		}
		prefix := "sig"
		if n.Data != 0 {
			prefix = "module type " + s.String(token.StringID(n.Data)) + " = sig"
		}
		if len(specDocs) == 0 {
			return dText(prefix + " end")
		}
		return dSeq(dText(prefix), dNest(4, dSeq(dLine(), dSeq(specDocs...))), dLine(), dText("end"))

	case ast.KindModule:
		name := s.String(token.StringID(n.Data))
		if n.Left == 0 {
			if n.Right != 0 {
				return dSeq(dText("module "+name+" : "), astToDoc(arena, ast.NodeID(n.Right)))
			}
			return dText("module " + name)
		}
		bodyID := ast.NodeID(n.Left)
		bodyNode := *arena.Get(bodyID)
		if bodyNode.Kind == ast.KindApply &&
			arena.Get(ast.NodeID(bodyNode.Left)).Kind == ast.KindIdent &&
			arena.Get(ast.NodeID(bodyNode.Right)).Kind == ast.KindIdent {
			appDoc := dSeq(astToDoc(arena, ast.NodeID(bodyNode.Left)), dText("("), astToDoc(arena, ast.NodeID(bodyNode.Right)), dText(")"))
			if n.Right != 0 {
				return dSeq(dText("module "+name+" : "), astToDoc(arena, ast.NodeID(n.Right)), dText(" = "), appDoc)
			}
			return dSeq(dText("module "+name+" = "), appDoc)
		}
		if bodyNode.Kind == ast.KindBlock && bodyNode.Right == 0 {
			if n.Right != 0 {
				sigDoc := astToDoc(arena, ast.NodeID(n.Right))
				return dSeq(dText("module "+name+" : "), sigDoc, dText(" = struct end"))
			}
			return dText("module " + name + " = struct end")
		}
		bodyDoc := astToDoc(arena, bodyID)
		if n.Right != 0 {
			sigDoc := astToDoc(arena, ast.NodeID(n.Right))
			return dSeq(dText("module "+name+" : "), sigDoc, dText(" ="), dNest(4, dSeq(dLine(), bodyDoc)))
		}
		return dSeq(dText("module "+name+" ="), dNest(4, dSeq(dLine(), bodyDoc)))

	case ast.KindQuote:
		return dSeq(dText("<@ "), astToDoc(arena, ast.NodeID(n.Left)), dText(" @>"))

	case ast.KindActivePattern:
		items := arena.ExtraSlice(n.Left, n.Right)
		if len(items) == 0 {
			return dText("let (||) = ()")
		}
		var tagNames []string
		for i := 0; i < len(items)-1; i++ {
			tagNames = append(tagNames, s.String(token.StringID(arena.Get(ast.NodeID(items[i])).Data)))
		}
		if n.Flags&ast.FlagPartialPat != 0 {
			tagNames = append(tagNames, "_")
		}
		tagHeader := "(|" + strings.Join(tagNames, "|") + "|)"
		var params []string
		rhsID := ast.NodeID(items[len(items)-1])
		for rhsID != ast.NoNode {
			rn := *arena.Get(rhsID)
			if rn.Kind == ast.KindLambda {
				pStr, nextRHS := formatLambdaParam(arena, rn)
				params = append(params, pStr)
				rhsID = nextRHS
			} else {
				break
			}
		}
		header := "let " + tagHeader
		if len(params) > 0 {
			header += " " + strings.Join(params, " ")
		}
		header += " ="
		bodyDoc := astToDoc(arena, rhsID)
		apDoc := dSeq(dText(header), dNest(4, dSeq(dLine(), bodyDoc)))
		if !isMultilineNode(arena, rhsID) {
			return dGroup(apDoc)
		}
		return apDoc

	default:
		return dText(s.String(token.StringID(n.Data)))
	}
}
