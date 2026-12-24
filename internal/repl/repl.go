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
	"unicode/utf8"

	"fml/internal/ast"
	"fml/internal/codegen"
	"fml/internal/ir"
	"fml/internal/lexer"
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
	trimmed := stripTrailingDoubleSemi(strings.TrimSpace(line))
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
	val, err := s.vm.RunTreeWalk()
	if err != nil {
		return "", err
	}

	bindingName := "it"
	progNode := p.Arena.Get(root)
	children := p.Arena.ExtraSlice(progNode.Left, progNode.Right)
	var newChildren []uint32
	if s.historyStmtCount <= len(children) {
		newChildren = children[s.historyStmtCount:]
	}
	if len(newChildren) > 0 {
		lastID := ast.NodeID(newChildren[len(newChildren)-1])
		lastNode := p.Arena.Get(lastID)
		if (lastNode.Kind == ast.KindLet || lastNode.Kind == ast.KindLetRec || lastNode.Kind == ast.KindLetMutable || lastNode.Kind == ast.KindUse) &&
			isPersistentASTNode(p.Arena, lastID) && lastNode.Data != 0 {
			bindingName = p.Arena.Strings.String(token.StringID(lastNode.Data))
		}
	}

	if isPersistentREPLInput(p.Arena, newChildren) {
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

// isPersistentASTNode reports whether a top-level AST statement introduces a
// binding or declaration that should persist across REPL turns (as opposed to
// an expression such as `let x = 1 in x + 2`).
func isPersistentASTNode(arena *ast.Arena, id ast.NodeID) bool {
	if id == ast.NoNode || int(id) >= len(arena.Nodes) {
		return false
	}
	n := arena.Get(id)
	switch n.Kind {
	case ast.KindAttr:
		return isPersistentASTNode(arena, ast.NodeID(n.Left))
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		isRec := n.Kind == ast.KindLetRec || (n.Flags&ast.FlagRec != 0)
		if isRec && n.Right != 0 && arena.Get(ast.NodeID(n.Right)).Kind == ast.KindLetRec {
			curr := id
			for curr != ast.NoNode {
				cn := arena.Get(curr)
				if cn.Kind != ast.KindLetRec {
					return false // `let rec ... and ... in body` is an expression
				}
				curr = ast.NodeID(cn.Right)
			}
			return true
		}
		if n.Op == 1 {
			extra := arena.ExtraSlice(n.Left, 3)
			return ast.NodeID(extra[2]) == ast.NoNode
		}
		return ast.NodeID(n.Right) == ast.NoNode
	case ast.KindRecordType, ast.KindDUType, ast.KindTypeAlias, ast.KindMeasure,
		ast.KindExceptionDecl, ast.KindActivePattern, ast.KindModule, ast.KindOpen,
		ast.KindNamespace, ast.KindFunctor, ast.KindSig, ast.KindClass,
		ast.KindInterface, ast.KindTypeExt, ast.KindValDecl:
		return true
	default:
		return false
	}
}

func isPersistentREPLInput(arena *ast.Arena, newChildren []uint32) bool {
	if len(newChildren) == 0 {
		return false
	}
	for _, rawID := range newChildren {
		if !isPersistentASTNode(arena, ast.NodeID(rawID)) {
			return false
		}
	}
	return true
}

func lexREPLTokens(buf string) ([]byte, []token.Token) {
	src := []byte(buf)
	l := lexer.New(src, nil)
	raw := l.ScanRaw()
	toks := make([]token.Token, 0, len(raw))
	for _, tk := range raw {
		if tk.Kind == token.TokenEOF || tk.Kind == token.TokenIndent || tk.Kind == token.TokenDedent || tk.Kind == token.TokenSemi {
			continue
		}
		toks = append(toks, tk)
	}
	return src, toks
}

func endsWithDoubleSemi(buf string) bool {
	_, toks := lexREPLTokens(buf)
	n := len(toks)
	return n >= 2 && toks[n-1].Kind == token.TokenSemicolon && toks[n-2].Kind == token.TokenSemicolon
}

func stripTrailingDoubleSemi(buf string) string {
	_, toks := lexREPLTokens(buf)
	n := len(toks)
	if n >= 2 && toks[n-1].Kind == token.TokenSemicolon && toks[n-2].Kind == token.TokenSemicolon {
		return strings.TrimSpace(buf[:toks[n-2].Start])
	}
	return buf
}

func isUnterminatedIllegalToken(src []byte, tk token.Token) bool {
	if tk.Kind != token.TokenIllegal || int(tk.End) != len(src) {
		return false
	}
	lit := string(tk.Slice(src))
	return strings.HasPrefix(lit, "\"") ||
		strings.HasPrefix(lit, "@\"") ||
		strings.HasPrefix(lit, "$\"") ||
		strings.HasPrefix(lit, "(*")
}

func isIncompleteREPLInput(buf string) bool {
	trimmed := strings.TrimSpace(buf)
	if trimmed == "" || strings.HasPrefix(trimmed, ":") {
		return false
	}
	src, toks := lexREPLTokens(buf)
	if len(toks) == 0 {
		return false
	}
	if len(toks) >= 2 && toks[len(toks)-1].Kind == token.TokenSemicolon && toks[len(toks)-2].Kind == token.TokenSemicolon {
		return false
	}

	// Track delimiter balance and unterminated literals/comments using the real lexer.
	parens, brackets, braces, quotes, interp := 0, 0, 0, 0, 0
	for _, tk := range toks {
		if isUnterminatedIllegalToken(src, tk) {
			return true
		}
		switch tk.Kind {
		case token.TokenLParen, token.TokenLActive:
			parens++
		case token.TokenRParen, token.TokenRActive:
			parens--
		case token.TokenLBrack, token.TokenLArray, token.TokenLAttr:
			brackets++
		case token.TokenRBrack, token.TokenRArray, token.TokenRAttr:
			brackets--
		case token.TokenLBrace:
			braces++
		case token.TokenRBrace:
			braces--
		case token.TokenLQuote:
			quotes++
		case token.TokenRQuote:
			quotes--
		case token.TokenInterpStart:
			interp++
		case token.TokenInterpEnd:
			interp--
		}
	}
	if parens > 0 || brackets > 0 || braces > 0 || quotes > 0 || interp > 0 {
		// If parsing fails BEFORE EOF (a hard syntax error like `let = (`), do not
		// hold the buffer open for multiline continuation; report the error immediately.
		if _, _, err := parser.ParseSource(src, nil); err != nil {
			msg := err.Error()
			if !strings.Contains(msg, "EOF") && !strings.Contains(msg, "unterminated") {
				return false
			}
		}
		return true
	}

	// Check if the last real token is a continuation operator or keyword.
	last := toks[len(toks)-1]
	switch last.Kind {
	case token.TokenAssign, token.TokenMutate, token.TokenArrow,
		token.TokenPipeRight, token.TokenPipeLeft,
		token.TokenComposeRight, token.TokenComposeLeft,
		token.TokenAndAnd, token.TokenOrOr,
		token.TokenCons, token.TokenAppend,
		token.TokenPlus, token.TokenMinus, token.TokenStar, token.TokenSlash,
		token.TokenPercent, token.TokenCaret, token.TokenPipe,
		token.TokenEq, token.TokenNeq, token.TokenLt, token.TokenLe, token.TokenGt, token.TokenGe,
		token.TokenThen, token.TokenElse, token.TokenWith, token.TokenDo,
		token.TokenIn, token.TokenTry, token.TokenFinally, token.TokenOf,
		token.TokenIf, token.TokenElif, token.TokenMatch, token.TokenWhen,
		token.TokenWhile, token.TokenFor, token.TokenTo, token.TokenDownto,
		token.TokenLet, token.TokenRec, token.TokenMutable, token.TokenUse,
		token.TokenAnd, token.TokenFn, token.TokenFunction, token.TokenStruct, token.TokenSig:
		return true
	case token.TokenIllegal:
		if string(last.Slice(src)) == "\\" {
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
		if endsWithDoubleSemi(strings.Join(pending, "\n")) {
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

func looksLikeCharLiteral(src []byte, startPos int) bool {
	n := len(src)
	if startPos+2 >= n {
		return false
	}
	if src[startPos+1] == '\\' {
		return startPos+3 < n && src[startPos+3] == '\''
	}
	if src[startPos+1] == '\'' || src[startPos+1] == '\n' || src[startPos+1] == '\r' {
		return false
	}
	_, size := utf8.DecodeRune(src[startPos+1:])
	return size > 0 && startPos+1+size < n && src[startPos+1+size] == '\''
}

// extractComments scans FML source bytes and returns all `//` line comments and
// nested `(* ... *)` block comments with their byte offsets and line positions.
func extractComments(src []byte) []sourceComment {
	var out []sourceComment
	n := len(src)
	line := 1
	codeOnLine := false
	interpStack := make([]int, 0, 8)
	i := 0

	scanInterpChunk := func() {
		for i < n {
			c := src[i]
			if c == '\\' && i+1 < n {
				if src[i+1] == '\n' {
					line++
				}
				i += 2
				continue
			}
			if c == '{' {
				if i+1 < n && src[i+1] == '{' {
					i += 2
					continue
				}
				interpStack = append(interpStack, 0)
				i++
				return
			}
			if c == '}' {
				if i+1 < n && src[i+1] == '}' {
					i += 2
					continue
				}
				i++
				continue
			}
			if c == '"' {
				i++
				return
			}
			if c == '\n' {
				line++
			}
			i++
		}
	}

	for i < n {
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
		// Track brace depth and format specifiers inside $"..." interpolation holes.
		if len(interpStack) > 0 {
			top := len(interpStack) - 1
			if b == '{' {
				interpStack[top]++
				codeOnLine = true
				i++
				continue
			}
			if b == '}' {
				codeOnLine = true
				if interpStack[top] > 0 {
					interpStack[top]--
					i++
					continue
				}
				interpStack = interpStack[:top]
				i++
				scanInterpChunk()
				continue
			}
			if b == ':' && interpStack[top] == 0 && (i+1 >= n || (src[i+1] != ':' && src[i+1] != '?')) {
				codeOnLine = true
				i++
				for i < n && src[i] != '}' && src[i] != '\n' {
					i++
				}
				if i < n && src[i] == '}' {
					interpStack = interpStack[:top]
					i++
					scanInterpChunk()
				}
				continue
			}
		}
		// Skip triple-quoted raw strings ("""..."""), verbatim strings (@"..."),
		// interpolated strings ($"..."), normal strings, and char literals so `//` or `(*` inside them are ignored.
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
		if b == '$' && i+1 < n && src[i+1] == '"' {
			codeOnLine = true
			i += 2
			scanInterpChunk()
			continue
		}
		if b == '"' {
			codeOnLine = true
			i++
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
		if b == '\'' && looksLikeCharLiteral(src, i) {
			codeOnLine = true
			i++
			if src[i] == '\\' {
				i += 3
			} else {
				_, size := utf8.DecodeRune(src[i:])
				i += size + 1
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

// Operator precedence levels matching internal/parser/expr.go.
const (
	fmtPrecNone       = 0
	fmtPrecLow        = 5  // let, if, match, fn, try, for, while
	fmtPrecMutate     = 10 // <- (right-assoc)
	fmtPrecPipe       = 20 // |> (left-assoc), <| (right-assoc)
	fmtPrecCompose    = 25 // >>, << (left-assoc)
	fmtPrecOr         = 30 // || (left-assoc)
	fmtPrecAnd        = 35 // && (left-assoc)
	fmtPrecCompare    = 40 // =, ==, <>, !=, <, <=, >, >= (left-assoc)
	fmtPrecConsAppend = 50 // ::, @, .. (right-assoc)
	fmtPrecSum        = 60 // +, - (left-assoc)
	fmtPrecProduct    = 70 // *, /, % (left-assoc)
	fmtPrecPower      = 75 // ^ (right-assoc)
	fmtPrecPrefix     = 80 // unary -, not, raise
	fmtPrecApply      = 90 // f x, Some x, Ok x, Error x
	fmtPrecDot        = 95 // r.Field
	fmtPrecAtom       = 100
)

func exprPrec(arena *ast.Arena, id ast.NodeID) (prec int, rightAssoc bool) {
	if id == ast.NoNode {
		return fmtPrecAtom, false
	}
	n := arena.Get(id)
	switch n.Kind {
	case ast.KindMutate:
		return fmtPrecMutate, true
	case ast.KindPipeRight:
		return fmtPrecPipe, false
	case ast.KindPipeLeft:
		return fmtPrecPipe, true
	case ast.KindCompose:
		return fmtPrecCompose, false
	case ast.KindRange:
		return fmtPrecConsAppend, true
	case ast.KindInfix:
		switch token.TokenKind(n.Op) {
		case token.TokenOrOr:
			return fmtPrecOr, false
		case token.TokenAndAnd:
			return fmtPrecAnd, false
		case token.TokenAssign, token.TokenEq, token.TokenNeq,
			token.TokenLt, token.TokenLe, token.TokenGt, token.TokenGe:
			return fmtPrecCompare, false
		case token.TokenCons, token.TokenAppend:
			return fmtPrecConsAppend, true
		case token.TokenPlus, token.TokenMinus:
			return fmtPrecSum, false
		case token.TokenStar, token.TokenSlash, token.TokenPercent:
			return fmtPrecProduct, false
		case token.TokenCaret:
			return fmtPrecPower, true
		default:
			return fmtPrecLow, false
		}
	case ast.KindPrefix, ast.KindRaise:
		return fmtPrecPrefix, true
	case ast.KindApply:
		return fmtPrecApply, false
	case ast.KindOption:
		if n.Data != 0 && n.Left != 0 {
			return fmtPrecApply, false
		}
		return fmtPrecAtom, false
	case ast.KindResult:
		return fmtPrecApply, false
	case ast.KindFieldAccess:
		return fmtPrecDot, false
	case ast.KindLambda, ast.KindIf, ast.KindMatch, ast.KindTryWith, ast.KindTryFinally,
		ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse,
		ast.KindWhile, ast.KindForIn, ast.KindForTo, ast.KindBindBang, ast.KindReturn:
		return fmtPrecLow, false
	default:
		return fmtPrecAtom, false
	}
}

func childNeedsParensLeft(arena *ast.Arena, childID ast.NodeID, parentPrec int) bool {
	cPrec, cRight := exprPrec(arena, childID)
	if cPrec < parentPrec {
		return true
	}
	if cPrec == parentPrec && cRight {
		return true
	}
	return false
}

func childNeedsParensRight(arena *ast.Arena, childID ast.NodeID, parentPrec int, parentRightAssoc bool) bool {
	cPrec, _ := exprPrec(arena, childID)
	if cPrec < parentPrec {
		return true
	}
	if cPrec == parentPrec && !parentRightAssoc {
		return true
	}
	return false
}

type formatter struct {
	arena    *ast.Arena
	tokens   []token.Token
	comments []sourceComment
	next     int
	maxWidth int
}

func (f *formatter) isPlaceholderLambda(n ast.Node) bool {
	return n.Kind == ast.KindLambda &&
		int(n.TokenIdx) < len(f.tokens) &&
		f.tokens[n.TokenIdx].Kind == token.TokenUnderscore
}

func (f *formatter) isPlaceholderIdent(n ast.Node) bool {
	return n.Kind == ast.KindIdent &&
		int(n.TokenIdx) < len(f.tokens) &&
		f.tokens[n.TokenIdx].Kind == token.TokenUnderscore
}

func (f *formatter) isPlaceholderFieldChain(id ast.NodeID) bool {
	for id != ast.NoNode {
		n := f.arena.Get(id)
		if n.Kind == ast.KindFieldAccess {
			id = ast.NodeID(n.Left)
			continue
		}
		return f.isPlaceholderIdent(*n)
	}
	return false
}

func (f *formatter) nodeStartTokenIdx(id ast.NodeID, allowZero bool) (uint32, bool) {
	if id == ast.NoNode || int(id) >= len(f.arena.Nodes) || len(f.tokens) == 0 {
		return 0, false
	}
	n := f.arena.Get(id)
	switch n.Kind {
	case ast.KindMatchArm:
		if idx, ok := f.nodeStartTokenIdx(ast.NodeID(n.Left), false); ok {
			tk := f.tokens[idx]
			for i := int(idx) - 1; i >= 0; i-- {
				if f.tokens[i].Line != tk.Line {
					break
				}
				if f.tokens[i].Kind == token.TokenPipe {
					return uint32(i), true
				}
			}
			return idx, true
		}
	case ast.KindInfix, ast.KindApply, ast.KindFieldAccess,
		ast.KindPipeRight, ast.KindPipeLeft, ast.KindCompose,
		ast.KindRange, ast.KindMutate:
		if n.Left != 0 {
			if idx, ok := f.nodeStartTokenIdx(ast.NodeID(n.Left), allowZero); ok {
				return idx, true
			}
		}
	case ast.KindLambda:
		if f.isPlaceholderLambda(*n) {
			if idx, ok := f.nodeStartTokenIdx(ast.NodeID(n.Right), allowZero); ok {
				return idx, true
			}
		}
	}
	if int(n.TokenIdx) < len(f.tokens) && (n.TokenIdx > 0 || allowZero) {
		return n.TokenIdx, true
	}
	switch n.Kind {
	case ast.KindProgram, ast.KindBlock, ast.KindTuple, ast.KindList, ast.KindArray,
		ast.KindRecordLit, ast.KindPatTuple, ast.KindPatList, ast.KindPatRecord, ast.KindSig:
		if ch := f.arena.ExtraSlice(n.Left, n.Right); len(ch) > 0 {
			return f.nodeStartTokenIdx(ast.NodeID(ch[0]), allowZero)
		}
	default:
		if n.Left != 0 {
			if idx, ok := f.nodeStartTokenIdx(ast.NodeID(n.Left), allowZero); ok {
				return idx, true
			}
		}
		if n.Right != 0 {
			if idx, ok := f.nodeStartTokenIdx(ast.NodeID(n.Right), allowZero); ok {
				return idx, true
			}
		}
	}
	if allowZero && len(f.tokens) > 0 {
		return 0, true
	}
	return 0, false
}

func (f *formatter) nodeStartToken(id ast.NodeID, allowZero bool) (token.Token, bool) {
	idx, ok := f.nodeStartTokenIdx(id, allowZero)
	if !ok || int(idx) >= len(f.tokens) {
		return token.Token{}, false
	}
	return f.tokens[idx], true
}

func (f *formatter) findMatchingDelim(startTokIdx uint32, openKind, closeKind token.TokenKind) int {
	if len(f.tokens) == 0 || int(startTokIdx) >= len(f.tokens) {
		return -1
	}
	depth := 0
	for i := int(startTokIdx); i < len(f.tokens); i++ {
		k := f.tokens[i].Kind
		if k == openKind {
			depth++
		} else if k == closeKind {
			if depth > 0 {
				depth--
				if depth == 0 {
					return int(f.tokens[i].Start)
				}
			}
		}
	}
	return -1
}

func (f *formatter) findMatchingEnd(startTokIdx uint32) int {
	if len(f.tokens) == 0 || int(startTokIdx) >= len(f.tokens) {
		return -1
	}
	depth := 0
	for i := int(startTokIdx); i < len(f.tokens); i++ {
		k := f.tokens[i].Kind
		if k == token.TokenStruct || k == token.TokenSig {
			depth++
		} else if k == token.TokenEnd {
			if depth > 0 {
				depth--
				if depth == 0 {
					return int(f.tokens[i].Start)
				}
			}
		}
	}
	return -1
}

func (f *formatter) findPrevKeyword(beforeTokIdx uint32, kw token.TokenKind) (token.Token, bool) {
	if int(beforeTokIdx) >= len(f.tokens) {
		return token.Token{}, false
	}
	for i := int(beforeTokIdx) - 1; i >= 0; i-- {
		k := f.tokens[i].Kind
		if k == kw {
			return f.tokens[i], true
		}
		if k != token.TokenIndent && k != token.TokenDedent && k != token.TokenSemi && k != token.TokenSemicolon {
			break
		}
	}
	return token.Token{}, false
}

func (f *formatter) hasCommentBefore(offset int) bool {
	return offset >= 0 && f.next < len(f.comments) && f.comments[f.next].offset < offset
}

func (f *formatter) takeLeadingDocs(beforeOffset int) []*stdlib.Doc {
	if f.next >= len(f.comments) {
		return nil
	}
	var docs []*stdlib.Doc
	for f.next < len(f.comments) && f.comments[f.next].offset < beforeOffset {
		c := f.comments[f.next]
		f.next++
		docs = append(docs, dText(c.text), dHardLine())
	}
	return docs
}

func (f *formatter) takeBlockCommentsBefore(beforeOffset int) []*stdlib.Doc {
	if f.next >= len(f.comments) {
		return nil
	}
	var docs []*stdlib.Doc
	for f.next < len(f.comments) && f.comments[f.next].offset < beforeOffset {
		c := f.comments[f.next]
		f.next++
		docs = append(docs, dHardLine(), dText(c.text))
	}
	return docs
}

func (f *formatter) takeLeadingForNode(id ast.NodeID, allowZero bool) []*stdlib.Doc {
	if f.next >= len(f.comments) {
		return nil
	}
	if tk, ok := f.nodeStartToken(id, allowZero); ok {
		return f.takeLeadingDocs(int(tk.Start))
	}
	return nil
}

func (f *formatter) takeTrailingDoc(line int, nextOffset int) *stdlib.Doc {
	if f.next < len(f.comments) {
		c := f.comments[f.next]
		if c.isTrailing && c.line == line && (nextOffset < 0 || c.offset < nextOffset) {
			f.next++
			return dSeq(dText(" "), dText(c.text))
		}
	}
	return nil
}

func (f *formatter) formatStmtList(children []uint32, allowZeroFirst bool, isRecTypes bool) *stdlib.Doc {
	var parts []*stdlib.Doc
	for i, chID := range children {
		id := ast.NodeID(chID)
		tk, hasTok := f.nodeStartToken(id, allowZeroFirst && i == 0)
		nextOff := -1
		if i+1 < len(children) {
			if ntk, ok := f.nodeStartToken(ast.NodeID(children[i+1]), false); ok {
				nextOff = int(ntk.Start)
			}
		}
		if i > 0 {
			parts = append(parts, dHardLine())
		}
		if hasTok {
			parts = append(parts, f.takeLeadingDocs(int(tk.Start))...)
		}
		var stmtDoc *stdlib.Doc
		if isRecTypes && i > 0 {
			stmtDoc = f.formatTypeDeclWithKeyword(id, "and ")
		} else {
			stmtDoc = f.formatDoc(id, allowZeroFirst && i == 0)
		}
		parts = append(parts, stmtDoc)
		if hasTok && !isMultilineNode(f.arena, id) {
			if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
				parts = append(parts, trail)
			}
		}
	}
	return dSeq(parts...)
}

func (f *formatter) formatStructBlock(bodyID ast.NodeID, prefixDoc *stdlib.Doc) *stdlib.Doc {
	bodyNode := *f.arena.Get(bodyID)
	endOff := -1
	if bodyNode.Data != 0 && int(bodyNode.Data) < len(f.tokens) {
		endOff = int(f.tokens[bodyNode.Data].Start)
	} else {
		endOff = f.findMatchingEnd(bodyNode.TokenIdx)
	}
	children := f.arena.ExtraSlice(bodyNode.Left, bodyNode.Right)
	if len(children) == 0 && !f.hasCommentBefore(endOff) {
		return dSeq(prefixDoc, dText(" = struct end"))
	}
	var innerParts []*stdlib.Doc
	if len(children) > 0 {
		innerParts = append(innerParts, dHardLine(), f.formatStmtList(children, false, false))
	}
	if endOff >= 0 {
		innerParts = append(innerParts, f.takeBlockCommentsBefore(endOff)...)
	}
	return dSeq(
		prefixDoc,
		dText(" = struct"),
		dNest(4, dSeq(innerParts...)),
		dHardLine(),
		dText("end"),
	)
}

func (f *formatter) formatLet(id ast.NodeID, overrideKw string) *stdlib.Doc {
	n := *f.arena.Get(id)
	s := f.arena.Strings
	kw := overrideKw
	if kw == "" {
		kw = "let "
		if n.Kind == ast.KindLetMutable {
			kw = "let mutable "
		} else if n.Kind == ast.KindLetRec {
			kw = "let rec "
		} else if n.Kind == ast.KindUse || n.Flags&ast.FlagUse != 0 {
			kw = "let use "
		}
	}
	if n.Op == 1 {
		extra := f.arena.ExtraSlice(n.Left, 3)
		patID := ast.NodeID(extra[0])
		patNode := f.arena.Get(patID)
		patDoc := f.formatDoc(patID, false)
		switch patNode.Kind {
		case ast.KindPatConst, ast.KindPatTypeTest, ast.KindPatCons, ast.KindPatAs, ast.KindPatAnd:
			patDoc = dSeq(dText("("), patDoc, dText(")"))
		}
		rhsID := ast.NodeID(extra[1])
		inBodyID := ast.NodeID(extra[2])
		leadDocs := f.takeLeadingForNode(rhsID, false)
		rhsDoc := f.formatDoc(rhsID, false)
		letDoc := dSeq(dText(kw), patDoc, dText(" ="), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, rhsDoc)...)...)))
		if !isMultilineNode(f.arena, rhsID) && len(leadDocs) == 0 {
			letDoc = dGroup(letDoc)
		}
		if inBodyID != ast.NoNode {
			inLead := f.takeLeadingForNode(inBodyID, false)
			inDoc := f.formatDoc(inBodyID, false)
			return dGroup(dSeq(letDoc, dText(" in"), dLine(), dSeq(inLead...), inDoc))
		}
		return letDoc
	}
	name := s.String(token.StringID(n.Data))
	var params []string
	rhsID := ast.NodeID(n.Left)
	for rhsID != ast.NoNode {
		rn := *f.arena.Get(rhsID)
		if rn.Kind == ast.KindLambda && !f.isPlaceholderLambda(rn) {
			pStr, nextRHS := f.formatLambdaParam(rn)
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
	leadDocs := f.takeLeadingForNode(rhsID, false)
	rhsDoc := f.formatDoc(rhsID, false)
	letDoc := dSeq(dText(header), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, rhsDoc)...)...)))
	if !isMultilineNode(f.arena, rhsID) && len(leadDocs) == 0 {
		letDoc = dGroup(letDoc)
	}
	if n.Right != 0 {
		inID := ast.NodeID(n.Right)
		inNode := f.arena.Get(inID)
		if n.Kind == ast.KindLetRec && inNode.Kind == ast.KindLetRec {
			andLead := f.takeLeadingForNode(inID, false)
			andDoc := f.formatLet(inID, "and ")
			return dSeq(letDoc, dHardLine(), dSeq(andLead...), andDoc)
		}
		inLead := f.takeLeadingForNode(inID, false)
		inDoc := f.formatDoc(inID, false)
		return dGroup(dSeq(letDoc, dText(" in"), dLine(), dSeq(inLead...), inDoc))
	}
	return letDoc
}

func (f *formatter) formatTypeDeclWithKeyword(id ast.NodeID, kw string) *stdlib.Doc {
	n := *f.arena.Get(id)
	s := f.arena.Strings
	switch n.Kind {
	case ast.KindRecordType:
		name := s.String(token.StringID(n.Data))
		if n.Op > 0 {
			tpNodes := f.arena.ExtraSlice(n.Left+n.Right, uint32(n.Op))
			tpStrs := make([]string, len(tpNodes))
			for i, tpID := range tpNodes {
				tpStrs[i] = s.String(token.StringID(f.arena.Get(ast.NodeID(tpID)).Data))
			}
			name += "<" + strings.Join(tpStrs, ", ") + ">"
		}
		fields := f.arena.ExtraSlice(n.Left, n.Right)
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLBrace, token.TokenRBrace)
		if f.hasCommentBefore(closeOff) {
			var inner []*stdlib.Doc
			for i, fID := range fields {
				fid := ast.NodeID(fID)
				tk, hasTok := f.nodeStartToken(fid, false)
				nextOff := closeOff
				if i+1 < len(fields) {
					if ntk, ok := f.nodeStartToken(ast.NodeID(fields[i+1]), false); ok {
						nextOff = int(ntk.Start)
					}
				}
				inner = append(inner, dHardLine())
				if hasTok {
					inner = append(inner, f.takeLeadingDocs(int(tk.Start))...)
				}
				fn := f.arena.Get(fid)
				fName := s.String(token.StringID(fn.Data))
				if fn.Flags&ast.FlagMutable != 0 {
					fName = "mutable " + fName
				}
				inner = append(inner, dSeq(dText(fName+": "), f.formatDoc(ast.NodeID(fn.Left), false)))
				if hasTok {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return dSeq(dText(kw+name+" = {"), dNest(4, dSeq(inner...)), dHardLine(), dText("}"))
		}
		var parts []*stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			fn := f.arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			if fn.Flags&ast.FlagMutable != 0 {
				fName = "mutable " + fName
			}
			parts = append(parts, dSeq(dText(fName+": "), f.formatDoc(ast.NodeID(fn.Left), false)))
		}
		return dSeq(dText(kw+name+" = { "), dSeq(parts...), dText(" }"))

	case ast.KindDUType:
		name := s.String(token.StringID(n.Data))
		if n.Op > 0 {
			tpNodes := f.arena.ExtraSlice(n.Left+n.Right, uint32(n.Op))
			tpStrs := make([]string, len(tpNodes))
			for i, tpID := range tpNodes {
				tpStrs[i] = s.String(token.StringID(f.arena.Get(ast.NodeID(tpID)).Data))
			}
			name += "<" + strings.Join(tpStrs, ", ") + ">"
		}
		cases := f.arena.ExtraSlice(n.Left, n.Right)
		hasInnerComments := false
		if len(cases) > 0 && f.next < len(f.comments) {
			typeTok, hasTypeTok := f.nodeStartToken(id, false)
			lastTok, hasLastTok := f.nodeStartToken(ast.NodeID(cases[len(cases)-1]), false)
			if hasLastTok {
				if f.hasCommentBefore(int(lastTok.Start)) {
					hasInnerComments = true
				} else if hasTypeTok && lastTok.Line != typeTok.Line {
					c := f.comments[f.next]
					if c.isTrailing && c.line == int(lastTok.Line) {
						hasInnerComments = true
					}
				}
			}
		}
		if hasInnerComments {
			var caseDocs []*stdlib.Doc
			for i, cID := range cases {
				cid := ast.NodeID(cID)
				tk, hasTok := f.nodeStartToken(cid, false)
				nextOff := -1
				if i+1 < len(cases) {
					if ntk, ok := f.nodeStartToken(ast.NodeID(cases[i+1]), false); ok {
						nextOff = int(ntk.Start)
					}
				}
				caseDocs = append(caseDocs, dHardLine())
				if hasTok {
					caseDocs = append(caseDocs, f.takeLeadingDocs(int(tk.Start))...)
				}
				cn := f.arena.Get(cid)
				cName := s.String(token.StringID(cn.Data))
				if cn.Left != 0 {
					caseDocs = append(caseDocs, dSeq(dText("| "+cName+" of "), f.formatDoc(ast.NodeID(cn.Left), false)))
				} else {
					caseDocs = append(caseDocs, dText("| "+cName))
				}
				if hasTok {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						caseDocs = append(caseDocs, trail)
					}
				}
			}
			return dSeq(dText(kw+name+" ="), dNest(4, dSeq(caseDocs...)))
		}
		var parts []*stdlib.Doc
		for i, cID := range cases {
			if i > 0 {
				parts = append(parts, dText(" | "))
			}
			cn := f.arena.Get(ast.NodeID(cID))
			cName := s.String(token.StringID(cn.Data))
			if cn.Left != 0 {
				parts = append(parts, dSeq(dText(cName+" of "), f.formatDoc(ast.NodeID(cn.Left), false)))
			} else {
				parts = append(parts, dText(cName))
			}
		}
		return dGroup(dSeq(dText(kw+name+" = "), dSeq(parts...)))

	case ast.KindTypeAlias:
		name := s.String(token.StringID(n.Data))
		header := kw + name
		if n.Right != 0 {
			pBlock := f.arena.Get(ast.NodeID(n.Right))
			params := f.arena.ExtraSlice(pBlock.Left, pBlock.Right)
			if len(params) > 0 {
				var pNames []string
				for _, pID := range params {
					pNames = append(pNames, s.String(token.StringID(f.arena.Get(ast.NodeID(pID)).Data)))
				}
				header += "<" + strings.Join(pNames, ", ") + ">"
			}
		}
		if n.Flags&ast.FlagAbstract != 0 || n.Left == 0 {
			return dText(header)
		}
		return dSeq(dText(header+" = "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindTypeProvider:
		name := s.String(token.StringID(n.Data))
		return dSeq(dText(kw+name+" = "), f.formatDoc(ast.NodeID(n.Left), false), dText("<"), f.formatDoc(ast.NodeID(n.Right), false), dText(">"))

	case ast.KindClass:
		name := s.String(token.StringID(n.Data))
		ctorID := ast.NodeID(n.Left)
		ctorNode := f.arena.Get(ctorID)
		ctorDoc := f.formatDoc(ctorID, false)
		if ctorNode.Kind != ast.KindTypeAnnot && ctorNode.Kind != ast.KindUnit && ctorNode.Kind != ast.KindPatTuple {
			ctorDoc = dSeq(dText("("), ctorDoc, dText(")"))
		}
		membersDoc := f.formatDoc(ast.NodeID(n.Right), false)
		return dSeq(dText(kw+name), ctorDoc, dText(" ="), dNest(4, dSeq(dHardLine(), membersDoc)))

	case ast.KindInterface:
		name := s.String(token.StringID(n.Data))
		membersDoc := f.formatDoc(ast.NodeID(n.Left), false)
		return dSeq(dText(kw+name+" ="), dNest(4, dSeq(dHardLine(), membersDoc)))

	case ast.KindTypeExt:
		name := s.String(token.StringID(n.Data))
		membersDoc := f.formatDoc(ast.NodeID(n.Left), false)
		return dSeq(dText(kw+name+" with"), dNest(4, dSeq(dHardLine(), membersDoc)))

	default:
		return f.formatDoc(id, false)
	}
}

func (f *formatter) formatLambdaParam(rn ast.Node) (string, ast.NodeID) {
	s := f.arena.Strings
	paramName := s.String(token.StringID(rn.Data))
	nextRHS := ast.NodeID(rn.Right)
	if rn.Left != 0 {
		pn := f.arena.Get(ast.NodeID(rn.Left))
		switch pn.Kind {
		case ast.KindUnit:
			return "()", nextRHS
		case ast.KindTypeAnnot:
			pName := s.String(token.StringID(pn.Data))
			if pn.Op == uint16(token.TokenQMark) {
				pName = "?" + pName
			}
			tyStr := stdlib.Pretty(80, astToDoc(f.arena, ast.NodeID(pn.Right)))
			return "(" + pName + ": " + tyStr + ")", nextRHS
		case ast.KindIdent:
			if pn.Op == uint16(token.TokenQMark) {
				return "?" + paramName, nextRHS
			}
		}
	}
	if strings.HasPrefix(paramName, "__tup_arg_") && nextRHS != ast.NoNode {
		bn := f.arena.Get(nextRHS)
		if bn.Kind == ast.KindLet && bn.Op == 1 {
			extra := f.arena.ExtraSlice(bn.Left, 3)
			patStr := stdlib.Pretty(80, astToDoc(f.arena, ast.NodeID(extra[0])))
			return patStr, ast.NodeID(extra[2])
		}
	}
	return paramName, nextRHS
}

func (f *formatter) wrapChildLeft(childID ast.NodeID, parentPrec int) *stdlib.Doc {
	doc := f.formatDoc(childID, false)
	if childNeedsParensLeft(f.arena, childID, parentPrec) {
		return dSeq(dText("("), doc, dText(")"))
	}
	return doc
}

func (f *formatter) wrapChildRight(childID ast.NodeID, parentPrec int, parentRightAssoc bool) *stdlib.Doc {
	doc := f.formatDoc(childID, false)
	if childNeedsParensRight(f.arena, childID, parentPrec, parentRightAssoc) {
		return dSeq(dText("("), doc, dText(")"))
	}
	return doc
}

func (f *formatter) formatDoc(id ast.NodeID, allowZero bool) *stdlib.Doc {
	if id == ast.NoNode {
		return dText("()")
	}
	n := *f.arena.Get(id)
	s := f.arena.Strings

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
	case ast.KindIdent:
		if f.isPlaceholderIdent(n) {
			return dText("_")
		}
		return dText(s.String(token.StringID(n.Data)))
	case ast.KindTypeIdent:
		return dText(s.String(token.StringID(n.Data)))

	case ast.KindProgram, ast.KindBlock:
		isRecTypes := n.Kind == ast.KindBlock && n.Flags&ast.FlagRec != 0
		return f.formatStmtList(f.arena.ExtraSlice(n.Left, n.Right), allowZero, isRecTypes)

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		return f.formatLet(id, "")

	case ast.KindLambda:
		if f.isPlaceholderLambda(n) {
			return f.formatDoc(ast.NodeID(n.Right), false)
		}
		pStr, nextRHS := f.formatLambdaParam(n)
		leadDocs := f.takeLeadingForNode(nextRHS, false)
		body := f.formatDoc(nextRHS, false)
		lamDoc := dSeq(dText("fn "+pStr+" ->"), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, body)...)...)))
		if !isMultilineNode(f.arena, nextRHS) && len(leadDocs) == 0 {
			return dGroup(lamDoc)
		}
		return lamDoc

	case ast.KindTypeAnnot:
		return dSeq(dText("("), f.formatDoc(ast.NodeID(n.Left), false), dText(": "), f.formatDoc(ast.NodeID(n.Right), false), dText(")"))

	case ast.KindInfix:
		opKind := token.TokenKind(n.Op)
		opStr := opKind.String()
		pPrec, pRight := exprPrec(f.arena, id)
		lID := ast.NodeID(n.Left)
		rID := ast.NodeID(n.Right)
		lDoc := f.wrapChildLeft(lID, pPrec)
		rDoc := f.wrapChildRight(rID, pPrec, pRight)
		// Wrap right unary minus after binary minus (`1 - (-2)`) for clarity and safety.
		if opKind == token.TokenMinus && rID != ast.NoNode {
			rn := f.arena.Get(rID)
			if rn.Kind == ast.KindPrefix && token.TokenKind(rn.Op) == token.TokenMinus && !childNeedsParensRight(f.arena, rID, pPrec, pRight) {
				rDoc = dSeq(dText("("), rDoc, dText(")"))
			}
		}
		if opKind == token.TokenAssign {
			return dGroup(dSeq(lDoc, dText(" "+opStr+" "), rDoc))
		}
		return dGroup(dSeq(lDoc, dText(" "+opStr), dNest(4, dSeq(dLine(), rDoc))))

	case ast.KindPrefix:
		opKind := token.TokenKind(n.Op)
		innerID := ast.NodeID(n.Left)
		inner := f.formatDoc(innerID, false)
		cPrec, _ := exprPrec(f.arena, innerID)
		needParens := cPrec < fmtPrecPrefix
		if !needParens && opKind == token.TokenMinus && innerID != ast.NoNode {
			inNode := f.arena.Get(innerID)
			if inNode.Kind == ast.KindPrefix && token.TokenKind(inNode.Op) == token.TokenMinus {
				needParens = true
			}
		}
		if needParens {
			inner = dSeq(dText("("), inner, dText(")"))
		}
		if opKind == token.TokenNot {
			return dSeq(dText("not "), inner)
		}
		return dSeq(dText("-"), inner)

	case ast.KindPipeRight:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecPipe)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecPipe, false)
		return dGroup(dSeq(lDoc, dNest(4, dSeq(dLine(), dText("|> "), rDoc))))

	case ast.KindPipeLeft:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecPipe)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecPipe, true)
		return dGroup(dSeq(lDoc, dText(" <| "), rDoc))

	case ast.KindCompose:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecCompose)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecCompose, false)
		op := " >> "
		if n.Flags&ast.FlagBackward != 0 {
			op = " << "
		}
		return dGroup(dSeq(lDoc, dText(op), rDoc))

	case ast.KindRange:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecConsAppend)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecConsAppend, true)
		return dSeq(lDoc, dText(" .. "), rDoc)

	case ast.KindMutate:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecMutate)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecMutate, true)
		return dGroup(dSeq(lDoc, dText(" <- "), rDoc))

	case ast.KindApply:
		fnID := ast.NodeID(n.Left)
		fnNode := f.arena.Get(fnID)
		fnDoc := f.formatDoc(fnID, false)
		if needsApplyFnParens(fnNode) {
			fnDoc = dSeq(dText("("), fnDoc, dText(")"))
		}
		argID := ast.NodeID(n.Right)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		argParens := needsApplyArgParens(f.arena, argNode)
		if argParens && f.isPlaceholderLambda(*argNode) && f.isPlaceholderFieldChain(ast.NodeID(argNode.Right)) {
			argParens = false
		}
		if argParens {
			argDoc = dSeq(dText("("), argDoc, dText(")"))
		}
		return dGroup(dSeq(fnDoc, dText(" "), argDoc))

	case ast.KindOption:
		if n.Data == 0 {
			return dText("None")
		}
		argID := ast.NodeID(n.Left)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		if needsApplyArgParens(f.arena, argNode) {
			argDoc = dSeq(dText("("), argDoc, dText(")"))
		}
		return dSeq(dText("Some "), argDoc)

	case ast.KindResult:
		ctor := "Error "
		if n.Data != 0 {
			ctor = "Ok "
		}
		argID := ast.NodeID(n.Left)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		if needsApplyArgParens(f.arena, argNode) {
			argDoc = dSeq(dText("("), argDoc, dText(")"))
		}
		return dSeq(dText(ctor), argDoc)

	case ast.KindIf:
		cDoc := f.formatDoc(ast.NodeID(n.Left), false)
		thenID := ast.NodeID(n.Right)
		thenLead := f.takeLeadingForNode(thenID, false)
		tDoc := f.formatDoc(thenID, false)
		if n.Data != 0 {
			elseID := ast.NodeID(n.Data)
			var preElseDocs []*stdlib.Doc
			if f.next < len(f.comments) {
				if eIdx, ok := f.nodeStartTokenIdx(elseID, false); ok {
					if elseKw, found := f.findPrevKeyword(eIdx, token.TokenElse); found {
						preElseDocs = f.takeLeadingDocs(int(elseKw.Start))
					}
				}
			}
			elseLead := f.takeLeadingForNode(elseID, false)
			eDoc := f.formatDoc(elseID, false)
			return dGroup(dSeq(
				dText("if "), cDoc, dText(" then"),
				dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(thenLead, tDoc)...)...)),
				dLine(), dSeq(preElseDocs...), dText("else"),
				dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(elseLead, eDoc)...)...)),
			))
		}
		return dGroup(dSeq(
			dText("if "), cDoc, dText(" then"),
			dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(thenLead, tDoc)...)...)),
		))

	case ast.KindMatch:
		scrutDoc := f.formatDoc(ast.NodeID(n.Left), false)
		armsBlock := f.arena.Get(ast.NodeID(n.Right))
		arms := f.arena.ExtraSlice(armsBlock.Left, armsBlock.Right)
		var armDocs []*stdlib.Doc
		for i, armID := range arms {
			aid := ast.NodeID(armID)
			tk, hasTok := f.nodeStartToken(aid, false)
			nextOff := -1
			if i+1 < len(arms) {
				if ntk, ok := f.nodeStartToken(ast.NodeID(arms[i+1]), false); ok {
					nextOff = int(ntk.Start)
				}
			}
			armDocs = append(armDocs, dHardLine())
			if hasTok {
				armDocs = append(armDocs, f.takeLeadingDocs(int(tk.Start))...)
			}
			armDoc := f.formatDoc(aid, false)
			armDocs = append(armDocs, armDoc)
			if hasTok && !isMultilineNode(f.arena, ast.NodeID(f.arena.Get(aid).Right)) {
				if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
					armDocs = append(armDocs, trail)
				}
			}
		}
		return dSeq(append([]*stdlib.Doc{dText("match "), scrutDoc, dText(" with")}, armDocs...)...)

	case ast.KindMatchArm:
		patDoc := f.formatDoc(ast.NodeID(n.Left), false)
		var guardDoc *stdlib.Doc
		if n.Data != 0 {
			gn := f.arena.Get(ast.NodeID(n.Data))
			guardDoc = dSeq(dText(" when "), f.formatDoc(ast.NodeID(gn.Left), false))
		}
		bodyID := ast.NodeID(n.Right)
		leadDocs := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		armDoc := dSeq(dText("| "), patDoc, guardDoc, dText(" ->"), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, bodyDoc)...)...)))
		if !isMultilineNode(f.arena, bodyID) && len(leadDocs) == 0 {
			return dGroup(armDoc)
		}
		return armDoc

	case ast.KindGuard:
		return dSeq(dText("when "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindPatWildcard:
		return dText("_")
	case ast.KindPatVar:
		return dText(s.String(token.StringID(n.Data)))
	case ast.KindPatConst:
		if n.Left != 0 {
			return f.formatDoc(ast.NodeID(n.Left), false)
		}
		return dText("()")
	case ast.KindPatTuple:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText(", "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		if len(ch) == 1 {
			parts = append(parts, dText(","))
		}
		return dSeq(dText("("), dSeq(parts...), dText(")"))
	case ast.KindPatList:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		return dSeq(dText("["), dSeq(parts...), dText("]"))
	case ast.KindPatArray:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		return dSeq(dText("[| "), dSeq(parts...), dText(" |]"))
	case ast.KindPatCons:
		lID := ast.NodeID(n.Left)
		lNode := f.arena.Get(lID)
		lDoc := f.formatDoc(lID, false)
		if lNode.Kind == ast.KindPatCons || lNode.Kind == ast.KindPatAnd || lNode.Kind == ast.KindPatAs {
			lDoc = dSeq(dText("("), lDoc, dText(")"))
		}
		rID := ast.NodeID(n.Right)
		rNode := f.arena.Get(rID)
		rDoc := f.formatDoc(rID, false)
		if rNode.Kind == ast.KindPatAnd || rNode.Kind == ast.KindPatAs {
			rDoc = dSeq(dText("("), rDoc, dText(")"))
		}
		return dSeq(lDoc, dText(" :: "), rDoc)
	case ast.KindPatRecord:
		fields := f.arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			fn := f.arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			parts = append(parts, dSeq(dText(fName+" = "), f.formatDoc(ast.NodeID(fn.Left), false)))
		}
		return dSeq(dText("{ "), dSeq(parts...), dText(" }"))
	case ast.KindPatDU:
		ctor := s.String(token.StringID(n.Data))
		var parts []*stdlib.Doc
		parts = append(parts, dText(ctor))
		if n.Right != 0 {
			ab := f.arena.Get(ast.NodeID(n.Right))
			for _, aID := range f.arena.ExtraSlice(ab.Left, ab.Right) {
				parts = append(parts, dText(" "), f.formatDoc(ast.NodeID(aID), false))
			}
		}
		if n.Left != 0 {
			subID := ast.NodeID(n.Left)
			subNode := f.arena.Get(subID)
			subDoc := f.formatDoc(subID, false)
			if (subNode.Kind == ast.KindPatDU && subNode.Left != 0) ||
				subNode.Kind == ast.KindPatCons || subNode.Kind == ast.KindPatAs || subNode.Kind == ast.KindPatAnd {
				subDoc = dSeq(dText("("), subDoc, dText(")"))
			}
			parts = append(parts, dText(" "), subDoc)
		}
		return dSeq(parts...)
	case ast.KindPatAs:
		innerID := ast.NodeID(n.Left)
		innerNode := f.arena.Get(innerID)
		innerDoc := f.formatDoc(innerID, false)
		if innerNode.Kind == ast.KindPatCons || innerNode.Kind == ast.KindPatAnd || innerNode.Kind == ast.KindPatAs ||
			(innerNode.Kind == ast.KindPatDU && innerNode.Left != 0) {
			innerDoc = dSeq(dText("("), innerDoc, dText(")"))
		}
		return dSeq(innerDoc, dText(" as "+s.String(token.StringID(n.Data))))
	case ast.KindPatAnd:
		lID := ast.NodeID(n.Left)
		rID := ast.NodeID(n.Right)
		lDoc := f.formatDoc(lID, false)
		rDoc := f.formatDoc(rID, false)
		if f.arena.Get(lID).Kind == ast.KindPatAs {
			lDoc = dSeq(dText("("), lDoc, dText(")"))
		}
		if f.arena.Get(rID).Kind == ast.KindPatAs {
			rDoc = dSeq(dText("("), rDoc, dText(")"))
		}
		return dSeq(lDoc, dText(" & "), rDoc)
	case ast.KindPatTypeTest:
		return dText(":? " + s.String(token.StringID(n.Data)))

	case ast.KindTuple:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLParen, token.TokenRParen)
		if f.hasCommentBefore(closeOff) {
			var inner []*stdlib.Doc
			for i, c := range ch {
				cid := ast.NodeID(c)
				tk, hasTok := f.nodeStartToken(cid, false)
				nextOff := closeOff
				if i+1 < len(ch) {
					if ntk, ok := f.nodeStartToken(ast.NodeID(ch[i+1]), false); ok {
						nextOff = int(ntk.Start)
					}
				}
				inner = append(inner, dHardLine())
				if hasTok {
					inner = append(inner, f.takeLeadingDocs(int(tk.Start))...)
				}
				inner = append(inner, f.formatDoc(cid, false))
				if i+1 < len(ch) || len(ch) == 1 {
					inner = append(inner, dText(","))
				}
				if hasTok && !isMultilineNode(f.arena, cid) {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return dSeq(dText("("), dNest(4, dSeq(inner...)), dHardLine(), dText(")"))
		}
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText(", "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		if len(ch) == 1 {
			parts = append(parts, dText(","))
		}
		return dSeq(dText("("), dSeq(parts...), dText(")"))

	case ast.KindList:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLBrack, token.TokenRBrack)
		if f.hasCommentBefore(closeOff) {
			var inner []*stdlib.Doc
			for i, c := range ch {
				cid := ast.NodeID(c)
				tk, hasTok := f.nodeStartToken(cid, false)
				nextOff := closeOff
				if i+1 < len(ch) {
					if ntk, ok := f.nodeStartToken(ast.NodeID(ch[i+1]), false); ok {
						nextOff = int(ntk.Start)
					}
				}
				inner = append(inner, dHardLine())
				if hasTok {
					inner = append(inner, f.takeLeadingDocs(int(tk.Start))...)
				}
				inner = append(inner, f.formatDoc(cid, false))
				if i+1 < len(ch) {
					inner = append(inner, dText(";"))
				}
				if hasTok && !isMultilineNode(f.arena, cid) {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return dSeq(dText("["), dNest(4, dSeq(inner...)), dHardLine(), dText("]"))
		}
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		return dSeq(dText("["), dSeq(parts...), dText("]"))

	case ast.KindArray:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLArray, token.TokenRArray)
		if f.hasCommentBefore(closeOff) {
			var inner []*stdlib.Doc
			for i, c := range ch {
				cid := ast.NodeID(c)
				tk, hasTok := f.nodeStartToken(cid, false)
				nextOff := closeOff
				if i+1 < len(ch) {
					if ntk, ok := f.nodeStartToken(ast.NodeID(ch[i+1]), false); ok {
						nextOff = int(ntk.Start)
					}
				}
				inner = append(inner, dHardLine())
				if hasTok {
					inner = append(inner, f.takeLeadingDocs(int(tk.Start))...)
				}
				inner = append(inner, f.formatDoc(cid, false))
				if i+1 < len(ch) {
					inner = append(inner, dText(";"))
				}
				if hasTok && !isMultilineNode(f.arena, cid) {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return dSeq(dText("[|"), dNest(4, dSeq(inner...)), dHardLine(), dText("|]"))
		}
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		if len(parts) == 0 {
			return dText("[||]")
		}
		return dSeq(dText("[| "), dSeq(parts...), dText(" |]"))

	case ast.KindRecordLit:
		fields := f.arena.ExtraSlice(n.Left, n.Right)
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLBrace, token.TokenRBrace)
		if f.hasCommentBefore(closeOff) {
			header := dText("{")
			if n.Data != 0 {
				header = dSeq(dText("{ "), f.formatDoc(ast.NodeID(n.Data), false), dText(" with"))
			}
			var inner []*stdlib.Doc
			for i, fID := range fields {
				fid := ast.NodeID(fID)
				tk, hasTok := f.nodeStartToken(fid, false)
				nextOff := closeOff
				if i+1 < len(fields) {
					if ntk, ok := f.nodeStartToken(ast.NodeID(fields[i+1]), false); ok {
						nextOff = int(ntk.Start)
					}
				}
				inner = append(inner, dHardLine())
				if hasTok {
					inner = append(inner, f.takeLeadingDocs(int(tk.Start))...)
				}
				fn := f.arena.Get(fid)
				fName := s.String(token.StringID(fn.Data))
				valID := ast.NodeID(fn.Left)
				inner = append(inner, dSeq(dText(fName+" = "), f.formatDoc(valID, false)))
				if hasTok && !isMultilineNode(f.arena, valID) {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return dSeq(header, dNest(4, dSeq(inner...)), dHardLine(), dText("}"))
		}
		var parts []*stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = append(parts, dText("; "))
			}
			fn := f.arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			parts = append(parts, dSeq(dText(fName+" = "), f.formatDoc(ast.NodeID(fn.Left), false)))
		}
		if n.Data != 0 {
			return dSeq(dText("{ "), f.formatDoc(ast.NodeID(n.Data), false), dText(" with "), dSeq(parts...), dText(" }"))
		}
		return dSeq(dText("{ "), dSeq(parts...), dText(" }"))

	case ast.KindRecordField:
		fName := s.String(token.StringID(n.Data))
		return dSeq(dText(fName+" = "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindFieldAccess:
		recvID := ast.NodeID(n.Left)
		recvDoc := f.formatDoc(recvID, false)
		if fieldRecvNeedsParens(f.arena, recvID) {
			recvDoc = dSeq(dText("("), recvDoc, dText(")"))
		}
		return dSeq(recvDoc, dText("."+s.String(token.StringID(n.Data))))

	case ast.KindMeasure:
		if n.Left == 0 {
			return dText("[<Measure>] type " + s.String(token.StringID(n.Data)))
		}
		return dSeq(f.formatDoc(ast.NodeID(n.Left), false), dText("<"), f.formatDoc(ast.NodeID(n.Right), false), dText(">"))

	case ast.KindMeasureUnit:
		if n.Op == 0 {
			return dText(s.String(token.StringID(n.Data)))
		}
		opStr := token.TokenKind(n.Op).String()
		return dSeq(f.formatDoc(ast.NodeID(n.Left), false), dText(opStr), f.formatDoc(ast.NodeID(n.Right), false))

	case ast.KindRecordType, ast.KindDUType, ast.KindTypeAlias, ast.KindTypeProvider,
		ast.KindClass, ast.KindInterface, ast.KindTypeExt:
		return f.formatTypeDeclWithKeyword(id, "type ")

	case ast.KindDUCase:
		cName := s.String(token.StringID(n.Data))
		if n.Left != 0 {
			return dSeq(dText(cName+" of "), f.formatDoc(ast.NodeID(n.Left), false))
		}
		return dText(cName)

	case ast.KindTypeTuple:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, dText(" * "))
			}
			cd := f.formatDoc(ast.NodeID(c), false)
			if f.arena.Get(ast.NodeID(c)).Kind == ast.KindTypeArrow {
				cd = dSeq(dText("("), cd, dText(")"))
			}
			parts = append(parts, cd)
		}
		return dSeq(parts...)

	case ast.KindTypeArrow:
		lDoc := f.formatDoc(ast.NodeID(n.Left), false)
		if f.arena.Get(ast.NodeID(n.Left)).Kind == ast.KindTypeArrow {
			lDoc = dSeq(dText("("), lDoc, dText(")"))
		}
		return dSeq(lDoc, dText(" -> "), f.formatDoc(ast.NodeID(n.Right), false))

	case ast.KindTypeApp:
		rightNode := f.arena.Get(ast.NodeID(n.Right))
		if rightNode.Kind == ast.KindBlock {
			args := f.arena.ExtraSlice(rightNode.Left, rightNode.Right)
			var parts []*stdlib.Doc
			for i, aID := range args {
				if i > 0 {
					parts = append(parts, dText(", "))
				}
				parts = append(parts, f.formatDoc(ast.NodeID(aID), false))
			}
			return dSeq(f.formatDoc(ast.NodeID(n.Left), false), dText("<"), dSeq(parts...), dText(">"))
		}
		return dSeq(f.formatDoc(ast.NodeID(n.Left), false), dText("<"), f.formatDoc(ast.NodeID(n.Right), false), dText(">"))

	case ast.KindWhile:
		condDoc := f.formatDoc(ast.NodeID(n.Left), false)
		bodyID := ast.NodeID(n.Right)
		leadDocs := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		return dSeq(dText("while "), condDoc, dText(" do"), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, bodyDoc)...)...)))

	case ast.KindForIn:
		varName := s.String(token.StringID(n.Data))
		collDoc := f.formatDoc(ast.NodeID(n.Left), false)
		bodyID := ast.NodeID(n.Right)
		leadDocs := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		return dSeq(dText("for "+varName+" in "), collDoc, dText(" do"), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, bodyDoc)...)...)))

	case ast.KindForTo:
		varName := s.String(token.StringID(n.Data))
		rn := f.arena.Get(ast.NodeID(n.Left))
		startDoc := f.formatDoc(ast.NodeID(rn.Left), false)
		endDoc := f.formatDoc(ast.NodeID(rn.Right), false)
		dir := " to "
		if n.Flags&ast.FlagBackward != 0 {
			dir = " downto "
		}
		bodyID := ast.NodeID(n.Right)
		leadDocs := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		return dSeq(dText("for "+varName+" = "), startDoc, dText(dir), endDoc, dText(" do"), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, bodyDoc)...)...)))

	case ast.KindCompExpr, ast.KindSeq:
		bName := s.String(token.StringID(n.Data))
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLBrace, token.TokenRBrace)
		bodyDoc := f.formatDoc(ast.NodeID(n.Left), false)
		inner := []*stdlib.Doc{dHardLine(), bodyDoc}
		if closeOff >= 0 {
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
		}
		return dSeq(dText(bName+" {"), dNest(4, dSeq(inner...)), dHardLine(), dText("}"))

	case ast.KindBindBang:
		kw := "let! "
		if token.TokenKind(n.Op) == token.TokenDoBang {
			return dSeq(dText("do! "), f.formatDoc(ast.NodeID(n.Left), false))
		} else if token.TokenKind(n.Op) == token.TokenUseBang {
			kw = "use! "
		}
		name := s.String(token.StringID(n.Data))
		return dSeq(dText(kw+name+" = "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindReturn:
		kw := "return "
		if token.TokenKind(n.Op) == token.TokenReturnBang {
			kw = "return! "
		} else if token.TokenKind(n.Op) == token.TokenYield {
			kw = "yield "
		} else if token.TokenKind(n.Op) == token.TokenYieldBang {
			kw = "yield! "
		}
		return dSeq(dText(kw), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindOpen:
		return dText("open " + s.String(token.StringID(n.Data)))

	case ast.KindNamespace:
		return dText("namespace " + s.String(token.StringID(n.Data)))

	case ast.KindExceptionDecl:
		name := s.String(token.StringID(n.Data))
		if n.Left != 0 {
			return dSeq(dText("exception "+name+" of "), f.formatDoc(ast.NodeID(n.Left), false))
		}
		return dText("exception " + name)

	case ast.KindTryWith:
		bodyID := ast.NodeID(n.Left)
		bodyLead := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		armsBlock := f.arena.Get(ast.NodeID(n.Right))
		arms := f.arena.ExtraSlice(armsBlock.Left, armsBlock.Right)
		var preWithDocs []*stdlib.Doc
		if f.next < len(f.comments) && len(arms) > 0 {
			if aIdx, ok := f.nodeStartTokenIdx(ast.NodeID(arms[0]), false); ok {
				if withKw, found := f.findPrevKeyword(aIdx, token.TokenWith); found {
					preWithDocs = f.takeLeadingDocs(int(withKw.Start))
				}
			}
		}
		var armDocs []*stdlib.Doc
		for i, armID := range arms {
			aid := ast.NodeID(armID)
			tk, hasTok := f.nodeStartToken(aid, false)
			nextOff := -1
			if i+1 < len(arms) {
				if ntk, ok := f.nodeStartToken(ast.NodeID(arms[i+1]), false); ok {
					nextOff = int(ntk.Start)
				}
			}
			armDocs = append(armDocs, dHardLine())
			if hasTok {
				armDocs = append(armDocs, f.takeLeadingDocs(int(tk.Start))...)
			}
			armDocs = append(armDocs, f.formatDoc(aid, false))
			if hasTok && !isMultilineNode(f.arena, ast.NodeID(f.arena.Get(aid).Right)) {
				if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
					armDocs = append(armDocs, trail)
				}
			}
		}
		return dSeq(append([]*stdlib.Doc{
			dText("try"),
			dNest(4, dSeq(append([]*stdlib.Doc{dHardLine()}, append(bodyLead, bodyDoc)...)...)),
			dHardLine(), dSeq(preWithDocs...), dText("with"),
		}, armDocs...)...)

	case ast.KindTryFinally:
		bodyID := ast.NodeID(n.Left)
		bodyLead := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		cleanupID := ast.NodeID(n.Right)
		var preFinDocs []*stdlib.Doc
		if f.next < len(f.comments) {
			if cIdx, ok := f.nodeStartTokenIdx(cleanupID, false); ok {
				if finKw, found := f.findPrevKeyword(cIdx, token.TokenFinally); found {
					preFinDocs = f.takeLeadingDocs(int(finKw.Start))
				}
			}
		}
		cleanupLead := f.takeLeadingForNode(cleanupID, false)
		cleanupDoc := f.formatDoc(cleanupID, false)
		return dSeq(
			dText("try"),
			dNest(4, dSeq(append([]*stdlib.Doc{dHardLine()}, append(bodyLead, bodyDoc)...)...)),
			dHardLine(), dSeq(preFinDocs...), dText("finally"),
			dNest(4, dSeq(append([]*stdlib.Doc{dHardLine()}, append(cleanupLead, cleanupDoc)...)...)),
		)

	case ast.KindRaise:
		argID := ast.NodeID(n.Left)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		if needsApplyArgParens(f.arena, argNode) {
			argDoc = dSeq(dText("("), argDoc, dText(")"))
		}
		return dSeq(dText("raise "), argDoc)

	case ast.KindInterpolatedString:
		parts := f.arena.ExtraSlice(n.Left, n.Right)
		docs := make([]*stdlib.Doc, 0, len(parts)+2)
		docs = append(docs, dText(`$"`))
		for _, pID := range parts {
			pn := *f.arena.Get(ast.NodeID(pID))
			if pn.Kind == ast.KindString {
				docs = append(docs, dText(escapeInterpLiteral(s.String(token.StringID(pn.Data)))))
			} else {
				docs = append(docs, f.formatDoc(ast.NodeID(pID), false))
			}
		}
		docs = append(docs, dText(`"`))
		return dSeq(docs...)

	case ast.KindInterpHole:
		// Format hole expression without emitting inline comments inside single-line `{...}`.
		sub := &formatter{arena: f.arena, tokens: f.tokens, maxWidth: 1000}
		exprStr := strings.ReplaceAll(stdlib.Pretty(1000, sub.formatDoc(ast.NodeID(n.Left), false)), "\n", " ")
		if n.Data != 0 {
			return dText("{" + exprStr + ":" + s.String(token.StringID(n.Data)) + "}")
		}
		return dText("{" + exprStr + "}")

	case ast.KindAttr:
		attrDoc := dText("[<" + s.String(token.StringID(n.Data)) + ">]")
		if n.Left != 0 {
			targetID := ast.NodeID(n.Left)
			leadDocs := f.takeLeadingForNode(targetID, false)
			return dSeq(attrDoc, dHardLine(), dSeq(leadDocs...), f.formatDoc(targetID, false))
		}
		return attrDoc

	case ast.KindFunctor:
		name := s.String(token.StringID(n.Data))
		paramNode := *f.arena.Get(ast.NodeID(n.Left))
		argName := s.String(token.StringID(paramNode.Data))
		paramSpec := "(" + argName + ")"
		if paramNode.Left != 0 {
			paramSpec = "(" + argName + ": " + s.String(token.StringID(paramNode.Left)) + ")"
		}
		headerDoc := dText("module " + name + " " + paramSpec)
		if paramNode.Right != 0 {
			outSigDoc := f.formatDoc(ast.NodeID(paramNode.Right), false)
			headerDoc = dSeq(headerDoc, dText(" : "), outSigDoc)
		}
		bodyID := ast.NodeID(n.Right)
		bodyNode := *f.arena.Get(bodyID)
		if bodyNode.Kind == ast.KindBlock && bodyNode.Op == uint16(token.TokenStruct) {
			return f.formatStructBlock(bodyID, headerDoc)
		}
		bodyDoc := f.formatDoc(bodyID, false)
		return dSeq(headerDoc, dText(" ="), dNest(4, dSeq(dHardLine(), bodyDoc)))

	case ast.KindObjExpr:
		iface := s.String(token.StringID(n.Data))
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLBrace, token.TokenRBrace)
		hasComments := f.hasCommentBefore(closeOff)
		membersDoc := f.formatDoc(ast.NodeID(n.Left), false)
		if hasComments {
			inner := []*stdlib.Doc{dHardLine(), membersDoc}
			if closeOff >= 0 {
				inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			}
			return dSeq(dText("{ new "+iface+" with"), dNest(4, dSeq(inner...)), dHardLine(), dText("}"))
		}
		return dSeq(dText("{ new "+iface+" with"), dNest(4, dSeq(dLine(), membersDoc)), dLine(), dText("}"))

	case ast.KindMember:
		if token.TokenKind(n.Op) == token.TokenInherit {
			return dSeq(dText("inherit "), f.formatDoc(ast.NodeID(n.Left), false))
		}
		if token.TokenKind(n.Op) == token.TokenVal {
			kw := "val "
			if n.Flags&ast.FlagMutable != 0 {
				kw = "val mutable "
			}
			return dSeq(dText(kw+s.String(token.StringID(n.Data))+" : "), f.formatDoc(ast.NodeID(n.Left), false))
		}
		prefix := ""
		if n.Flags&ast.FlagStatic != 0 {
			prefix += "static "
		}
		if n.Flags&ast.FlagAbstract != 0 {
			return dSeq(dText(prefix+"abstract member "+s.String(token.StringID(n.Data))+" : "), f.formatDoc(ast.NodeID(n.Left), false))
		}
		name := s.String(token.StringID(n.Data))
		var params []string
		rhsID := ast.NodeID(n.Left)
		for rhsID != ast.NoNode {
			rn := *f.arena.Get(rhsID)
			if rn.Kind == ast.KindLambda && !f.isPlaceholderLambda(rn) {
				pStr, nextRHS := f.formatLambdaParam(rn)
				params = append(params, pStr)
				rhsID = nextRHS
			} else {
				break
			}
		}
		var header string
		if n.Flags&ast.FlagStatic != 0 && n.Right == 0 {
			header = prefix + "member " + name
		} else {
			recv := "_"
			if n.Right != 0 {
				recv = s.String(token.StringID(n.Right))
			}
			header = prefix + "member " + recv + "." + name
		}
		if len(params) > 0 {
			header += " " + strings.Join(params, " ")
		}
		header += " ="
		leadDocs := f.takeLeadingForNode(rhsID, false)
		rhsDoc := f.formatDoc(rhsID, false)
		memDoc := dSeq(dText(header), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, rhsDoc)...)...)))
		if !isMultilineNode(f.arena, rhsID) && len(leadDocs) == 0 {
			return dGroup(memDoc)
		}
		return memDoc

	case ast.KindValDecl:
		name := s.String(token.StringID(n.Data))
		kw := "val "
		if n.Flags&ast.FlagMutable != 0 {
			kw = "val mutable "
		}
		return dSeq(dText(kw+name+" : "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindSig:
		specs := f.arena.ExtraSlice(n.Left, n.Right)
		endOff := f.findMatchingEnd(n.TokenIdx)
		prefix := "sig"
		if n.Data != 0 {
			prefix = "module type " + s.String(token.StringID(n.Data)) + " = sig"
		}
		if len(specs) == 0 && !f.hasCommentBefore(endOff) {
			return dText(prefix + " end")
		}
		var inner []*stdlib.Doc
		if len(specs) > 0 {
			inner = append(inner, dHardLine(), f.formatStmtList(specs, false, false))
		}
		if endOff >= 0 {
			inner = append(inner, f.takeBlockCommentsBefore(endOff)...)
		}
		return dSeq(dText(prefix), dNest(4, dSeq(inner...)), dHardLine(), dText("end"))

	case ast.KindModule:
		name := s.String(token.StringID(n.Data))
		if n.Left == 0 {
			if n.Right != 0 {
				return dSeq(dText("module "+name+" : "), f.formatDoc(ast.NodeID(n.Right), false))
			}
			return dText("module " + name)
		}
		headerDoc := dText("module " + name)
		if n.Right != 0 {
			headerDoc = dSeq(headerDoc, dText(" : "), f.formatDoc(ast.NodeID(n.Right), false))
		}
		bodyID := ast.NodeID(n.Left)
		bodyNode := *f.arena.Get(bodyID)
		if bodyNode.Kind == ast.KindIdent {
			return dSeq(headerDoc, dText(" = "), f.formatDoc(bodyID, false))
		}
		if bodyNode.Kind == ast.KindApply &&
			f.arena.Get(ast.NodeID(bodyNode.Left)).Kind == ast.KindIdent &&
			f.arena.Get(ast.NodeID(bodyNode.Right)).Kind == ast.KindIdent {
			appDoc := dSeq(f.formatDoc(ast.NodeID(bodyNode.Left), false), dText("("), f.formatDoc(ast.NodeID(bodyNode.Right), false), dText(")"))
			return dSeq(headerDoc, dText(" = "), appDoc)
		}
		if bodyNode.Kind == ast.KindBlock && bodyNode.Op == uint16(token.TokenStruct) {
			return f.formatStructBlock(bodyID, headerDoc)
		}
		if bodyNode.Kind == ast.KindBlock && bodyNode.Right == 0 {
			return dSeq(headerDoc, dText(" = struct end"))
		}
		bodyDoc := f.formatDoc(bodyID, false)
		return dSeq(headerDoc, dText(" ="), dNest(4, dSeq(dHardLine(), bodyDoc)))

	case ast.KindQuote:
		return dSeq(dText("<@ "), f.formatDoc(ast.NodeID(n.Left), false), dText(" @>"))

	case ast.KindActivePattern:
		items := f.arena.ExtraSlice(n.Left, n.Right)
		if len(items) == 0 {
			return dText("let (||) = ()")
		}
		var tagNames []string
		for i := 0; i < len(items)-1; i++ {
			tagNames = append(tagNames, s.String(token.StringID(f.arena.Get(ast.NodeID(items[i])).Data)))
		}
		if n.Flags&ast.FlagPartialPat != 0 {
			tagNames = append(tagNames, "_")
		}
		tagHeader := "(|" + strings.Join(tagNames, "|") + "|)"
		var params []string
		rhsID := ast.NodeID(items[len(items)-1])
		for rhsID != ast.NoNode {
			rn := *f.arena.Get(rhsID)
			if rn.Kind == ast.KindLambda && !f.isPlaceholderLambda(rn) {
				pStr, nextRHS := f.formatLambdaParam(rn)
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
		leadDocs := f.takeLeadingForNode(rhsID, false)
		bodyDoc := f.formatDoc(rhsID, false)
		apDoc := dSeq(dText(header), dNest(4, dSeq(append([]*stdlib.Doc{dLine()}, append(leadDocs, bodyDoc)...)...)))
		if !isMultilineNode(f.arena, rhsID) && len(leadDocs) == 0 {
			return dGroup(apDoc)
		}
		return apDoc

	default:
		return dText(s.String(token.StringID(n.Data)))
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

	f := &formatter{
		arena:    p.Arena,
		tokens:   p.Tokens(),
		comments: comments,
		maxWidth: maxWidth,
	}
	var lines []string
	for i, chID := range children {
		id := ast.NodeID(chID)
		tk, hasTok := f.nodeStartToken(id, i == 0)
		nextOff := -1
		if i+1 < len(children) {
			if ntk, ok := f.nodeStartToken(ast.NodeID(children[i+1]), false); ok {
				nextOff = int(ntk.Start)
			}
		}
		if hasTok {
			for f.next < len(f.comments) && f.comments[f.next].offset < int(tk.Start) {
				lines = append(lines, f.comments[f.next].text)
				f.next++
			}
		}
		doc := f.formatDoc(id, i == 0)
		rendered := stdlib.Pretty(maxWidth, doc)
		if hasTok && !strings.Contains(rendered, "\n") {
			if f.next < len(f.comments) {
				c := f.comments[f.next]
				if c.isTrailing && c.line == int(tk.Line) && (nextOff < 0 || c.offset < nextOff) {
					rendered += " " + c.text
					f.next++
				}
			}
		}
		lines = append(lines, rendered)
	}
	for f.next < len(f.comments) {
		lines = append(lines, f.comments[f.next].text)
		f.next++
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
	rn := arena.Get(recvID)
	switch rn.Kind {
	case ast.KindInt, ast.KindFloat, ast.KindApply, ast.KindInfix, ast.KindPrefix,
		ast.KindLambda, ast.KindIf, ast.KindMatch, ast.KindLet, ast.KindLetMutable,
		ast.KindLetRec, ast.KindUse, ast.KindPipeRight, ast.KindPipeLeft, ast.KindCompose,
		ast.KindTryWith, ast.KindTryFinally, ast.KindRaise, ast.KindMutate, ast.KindRange,
		ast.KindResult, ast.KindWhile, ast.KindForIn, ast.KindForTo:
		return true
	case ast.KindOption:
		return rn.Data != 0 && rn.Left != 0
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
		case 0:
			b.WriteString(`\0`)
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
		case 0:
			b.WriteString(`\0`)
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

func astToDoc(arena *ast.Arena, id ast.NodeID) *stdlib.Doc {
	f := &formatter{
		arena:    arena,
		tokens:   arena.Tokens,
		maxWidth: 80,
	}
	return f.formatDoc(id, false)
}
