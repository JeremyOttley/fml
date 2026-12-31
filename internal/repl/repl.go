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
	"sync"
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
	History           []string
	Stdout            io.Writer
	LastWarnings      []string
	strings           *token.StringTable
	prog              *ir.Program
	vm                *runtime.VM
	arena             *ast.Arena
	checker           *types.Checker
	checkerValid      bool
	hasUserTypes      bool
	hasASTRefs        bool
	lowerContextStmts []ast.NodeID
	historyStmtCount  int
	historyEntries    int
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
		s.arena = nil
		s.checker = nil
		s.checkerValid = false
		s.hasUserTypes = false
		s.hasASTRefs = false
		s.lowerContextStmts = nil
		s.historyStmtCount = 0
		s.historyEntries = 0
	}
	if s.Stdout != nil {
		s.vm.Stdout = s.Stdout
	}
}

type astArenaMark struct {
	nodes   int
	extra   int
	tokens  int
	sources int
}

func markASTArena(a *ast.Arena) astArenaMark {
	return astArenaMark{
		nodes:   len(a.Nodes),
		extra:   len(a.Extra),
		tokens:  len(a.Tokens),
		sources: len(a.Sources.Files),
	}
}

func restoreASTArena(a *ast.Arena, m astArenaMark) {
	a.Nodes = a.Nodes[:m.nodes]
	a.Extra = a.Extra[:m.extra]
	a.Tokens = a.Tokens[:m.tokens]
	a.Sources.Files = a.Sources.Files[:m.sources]
}

func needsLowerContext(arena *ast.Arena, id ast.NodeID) bool {
	if id == ast.NoNode || int(id) >= len(arena.Nodes) {
		return false
	}
	n := arena.Get(id)
	switch n.Kind {
	case ast.KindAttr:
		return needsLowerContext(arena, ast.NodeID(n.Left))
	case ast.KindDUType, ast.KindExceptionDecl, ast.KindActivePattern,
		ast.KindModule, ast.KindFunctor, ast.KindSig, ast.KindClass,
		ast.KindInterface, ast.KindTypeExt, ast.KindNamespace, ast.KindOpen,
		ast.KindRecordType, ast.KindTypeAlias:
		return true
	case ast.KindBlock:
		return n.Flags&ast.FlagRec != 0
	default:
		return false
	}
}

func declaresUserType(arena *ast.Arena, id ast.NodeID) bool {
	if id == ast.NoNode || int(id) >= len(arena.Nodes) {
		return false
	}
	n := arena.Get(id)
	switch n.Kind {
	case ast.KindAttr:
		return declaresUserType(arena, ast.NodeID(n.Left))
	case ast.KindRecordType, ast.KindDUType, ast.KindTypeAlias,
		ast.KindClass, ast.KindInterface, ast.KindModule, ast.KindFunctor:
		return true
	case ast.KindBlock:
		return n.Flags&ast.FlagRec != 0
	default:
		return false
	}
}

func hasAnyPersistentStmt(arena *ast.Arena, children []uint32) bool {
	for _, rawID := range children {
		if isPersistentASTNode(arena, ast.NodeID(rawID)) {
			return true
		}
	}
	return false
}

func (s *Session) lowerTypesShim() *types.TypeArena {
	return &types.TypeArena{
		Strings:        s.strings,
		TypeTestKinds:  s.checker.Types.TypeTestKinds,
		OptionalCalls:  s.checker.Types.OptionalCalls,
		ExtMethodCalls: s.checker.Types.ExtMethodCalls,
	}
}

func progHasFn(prog *ir.Program) bool {
	if prog == nil {
		return false
	}
	for i := 1; i < len(prog.Instrs); i++ {
		if prog.Instrs[i].Kind == ir.IRFn {
			return true
		}
	}
	return false
}

func (s *Session) checkerNeedsASTArena() bool {
	if s.hasASTRefs || len(s.lowerContextStmts) > 0 {
		return true
	}
	if s.checker != nil {
		if len(s.checker.TypeAliases) > 0 || (s.checker.Functors != nil && (len(s.checker.Functors.Functors) > 0 || len(s.checker.Functors.Modules) > 0)) {
			return true
		}
	}
	return false
}

func (s *Session) cleanupTransientArena(mark astArenaMark, origTT, origOpt, origExt int) {
	oldNodes := len(s.arena.Nodes)
	restoreASTArena(s.arena, mark)
	if s.checker != nil {
		if oldNodes > mark.nodes && mark.nodes < len(s.checker.NodeTypes) {
			end := oldNodes
			if end > len(s.checker.NodeTypes) {
				end = len(s.checker.NodeTypes)
			}
			clear(s.checker.NodeTypes[mark.nodes:end])
		}
		if s.checker.Types != nil {
			if len(s.checker.Types.TypeTestKinds) > origTT {
				for id := range s.checker.Types.TypeTestKinds {
					if int(id) >= mark.nodes {
						delete(s.checker.Types.TypeTestKinds, id)
					}
				}
			}
			if len(s.checker.Types.OptionalCalls) > origOpt {
				for id := range s.checker.Types.OptionalCalls {
					if int(id) >= mark.nodes {
						delete(s.checker.Types.OptionalCalls, id)
					}
				}
			}
			if len(s.checker.Types.ExtMethodCalls) > origExt {
				for id := range s.checker.Types.ExtMethodCalls {
					if int(id) >= mark.nodes {
						delete(s.checker.Types.ExtMethodCalls, id)
					}
				}
			}
		}
	}
}

func (s *Session) lowerWithContext(arena *ast.Arena, root ast.NodeID, newChildren []uint32) *ir.Program {
	shim := s.lowerTypesShim()
	if len(s.lowerContextStmts) == 0 {
		return ir.LowerFrom(arena, shim, root, "", 0)
	}
	combined := make([]ast.NodeID, 0, len(s.lowerContextStmts)+len(newChildren))
	combined = append(combined, s.lowerContextStmts...)
	for _, ch := range newChildren {
		combined = append(combined, ast.NodeID(ch))
	}
	start, count := arena.AddExtra(combined)
	combinedRoot := arena.Add(ast.Node{
		Kind:  ast.KindProgram,
		Left:  start,
		Right: count,
	})
	return ir.LowerFrom(arena, shim, combinedRoot, "", len(s.lowerContextStmts))
}

func (s *Session) ensureFrontend() error {
	s.ensureVM()
	if s.checkerValid && s.checker != nil && s.arena != nil {
		return nil
	}
	s.arena = ast.NewArena(256, 256, s.strings)
	s.checker = types.NewChecker(s.arena, nil)
	s.lowerContextStmts = nil
	s.hasUserTypes = false
	s.hasASTRefs = false

	if len(s.History) > 0 {
		histSrc := strings.Join(s.History, "\n") + "\n"
		p, root, err := parser.ParseSource([]byte(histSrc), s.arena)
		if err != nil {
			return err
		}
		s.checker.AttachSource(p.Source(), p.Tokens())
		if _, err := s.checker.Infer(root); err != nil {
			return err
		}
		progNode := s.arena.Get(root)
		children := s.arena.ExtraSlice(progNode.Left, progNode.Right)
		for _, ch := range children {
			cid := ast.NodeID(ch)
			if needsLowerContext(s.arena, cid) {
				s.lowerContextStmts = append(s.lowerContextStmts, cid)
				s.hasASTRefs = true
			}
			if declaresUserType(s.arena, cid) {
				s.hasUserTypes = true
				s.hasASTRefs = true
			}
		}
		if s.historyEntries != len(s.History) {
			deltaProg := ir.LowerFrom(s.arena, s.lowerTypesShim(), root, "", 0)
			deltaRoot := ir.AppendProgram(s.prog, deltaProg)
			s.prog.Root = deltaRoot
			s.vm.Prog = s.prog
			s.vm.RefreshProgram()
			if _, err := s.vm.RunTreeWalk(); err != nil {
				return err
			}
			s.historyStmtCount = len(children)
			s.historyEntries = len(s.History)
		}
	}
	s.checkerValid = true
	return nil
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

	if err := s.ensureFrontend(); err != nil {
		return "", err
	}

	// Rare case: `type Alias = PriorUpperType` needs prior `type` tokens visible to
	// parser.isDeclaredOrBuiltinType so bare uppercase aliases are not misparsed as DUs.
	if s.hasUserTypes && strings.Contains(trimmed, "type ") {
		return s.evalLineFullHistory(trimmed)
	}

	useTurnArena := !s.checkerNeedsASTArena()
	var turnArena *ast.Arena
	var mark astArenaMark
	var origTTLen, origOptLen, origExtLen int
	var origAST *ast.Arena
	var origNodeTypes []types.TypeID
	var origTT map[ast.NodeID]uint8
	var origOpt map[ast.NodeID]uint8
	var origExt map[ast.NodeID]token.StringID

	if useTurnArena {
		turnArena = ast.NewArena(64, 64, s.strings)
	} else {
		turnArena = s.arena
		mark = markASTArena(s.arena)
		origTTLen = len(s.checker.Types.TypeTestKinds)
		origOptLen = len(s.checker.Types.OptionalCalls)
		origExtLen = len(s.checker.Types.ExtMethodCalls)
	}

	p, root, err := parser.ParseSource([]byte(trimmed+"\n"), turnArena)
	if err != nil {
		if !useTurnArena {
			restoreASTArena(s.arena, mark)
		}
		return "", err
	}

	if useTurnArena {
		origAST = s.checker.AST
		origNodeTypes = s.checker.NodeTypes
		origTT = s.checker.Types.TypeTestKinds
		origOpt = s.checker.Types.OptionalCalls
		origExt = s.checker.Types.ExtMethodCalls
		s.checker.AST = turnArena
		s.checker.NodeTypes = make([]types.TypeID, len(turnArena.Nodes)+8)
		s.checker.Types.TypeTestKinds = nil
		s.checker.Types.OptionalCalls = nil
		s.checker.Types.ExtMethodCalls = nil
		defer func() {
			s.checker.AST = origAST
			s.checker.NodeTypes = origNodeTypes
			s.checker.Types.TypeTestKinds = origTT
			s.checker.Types.OptionalCalls = origOpt
			s.checker.Types.ExtMethodCalls = origExt
		}()
	}

	s.checker.AttachSource(p.Source(), p.Tokens())
	s.checker.Warnings = nil
	ty, err := s.checker.Infer(root)
	if err != nil {
		s.checkerValid = false
		return "", err
	}
	s.LastWarnings = nil
	for _, w := range s.checker.Warnings {
		s.LastWarnings = append(s.LastWarnings, w)
		if s.Stdout != nil {
			fmt.Fprintln(s.Stdout, w)
		}
	}
	// Format inferred type before lowering (shim also preserves measures on s.checker.Types).
	tyStr := s.checker.Types.Format(ty)

	progNode := turnArena.Get(root)
	newChildren := turnArena.ExtraSlice(progNode.Left, progNode.Right)

	isPersistent := isPersistentREPLInput(turnArena, newChildren)
	bindingName := "it"
	if len(newChildren) > 0 {
		lastID := ast.NodeID(newChildren[len(newChildren)-1])
		lastNode := turnArena.Get(lastID)
		if (lastNode.Kind == ast.KindLet || lastNode.Kind == ast.KindLetRec || lastNode.Kind == ast.KindLetMutable || lastNode.Kind == ast.KindUse) &&
			isPersistentASTNode(turnArena, lastID) && lastNode.Data != 0 {
			bindingName = turnArena.Strings.String(token.StringID(lastNode.Data))
		}
	}

	deltaProg := s.lowerWithContext(turnArena, root, newChildren)
	origInstrsLen := len(s.prog.Instrs)
	origExtraLen := len(s.prog.Extra)
	origRoot := s.prog.Root
	deltaRoot := ir.AppendProgram(s.prog, deltaProg)
	s.prog.Root = deltaRoot
	s.vm.Prog = s.prog
	s.vm.RefreshProgram()
	val, err := s.vm.RunTreeWalk()
	if err != nil {
		s.checkerValid = false
		if !progHasFn(deltaProg) {
			s.prog.Instrs = s.prog.Instrs[:origInstrsLen]
			s.prog.Extra = s.prog.Extra[:origExtraLen]
			s.prog.Root = origRoot
		}
		return "", err
	}

	if isPersistent {
		s.History = append(s.History, trimmed)
		s.historyStmtCount += len(newChildren)
		s.historyEntries = len(s.History)
		addedASTRef := false
		for _, ch := range newChildren {
			cid := ast.NodeID(ch)
			if needsLowerContext(turnArena, cid) {
				if !useTurnArena {
					s.lowerContextStmts = append(s.lowerContextStmts, cid)
				}
				s.hasASTRefs = true
				addedASTRef = true
			}
			if declaresUserType(turnArena, cid) {
				s.hasUserTypes = true
				s.hasASTRefs = true
				addedASTRef = true
			}
		}
		if useTurnArena && (addedASTRef || s.checkerNeedsASTArena()) {
			// Turn introduced AST-referencing declarations (DU/alias/module/functor);
			// trigger one-time rebuild into persistent s.arena on next turn.
			s.checkerValid = false
		}
	} else {
		if hasAnyPersistentStmt(turnArena, newChildren) {
			// Mixed input (declaration followed by expression) is not persisted; rebuild checker next turn.
			s.checkerValid = false
		} else if !useTurnArena {
			s.cleanupTransientArena(mark, origTTLen, origOptLen, origExtLen)
		}
		if !progHasFn(deltaProg) {
			s.prog.Instrs = s.prog.Instrs[:origInstrsLen]
			s.prog.Extra = s.prog.Extra[:origExtraLen]
			s.prog.Root = origRoot
		}
	}

	valStr := "()"
	if val != nil {
		valStr = val.String()
	}
	return fmt.Sprintf("val %s : %s = %s", bindingName, tyStr, valStr), nil
}

func (s *Session) evalLineFullHistory(trimmed string) (string, error) {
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
	tyStr := chk.Types.Format(ty)

	shim := &types.TypeArena{
		Strings:        s.strings,
		TypeTestKinds:  chk.Types.TypeTestKinds,
		OptionalCalls:  chk.Types.OptionalCalls,
		ExtMethodCalls: chk.Types.ExtMethodCalls,
	}
	deltaProg := ir.LowerFrom(p.Arena, shim, root, "", s.historyStmtCount)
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
		s.arena = p.Arena
		s.checker = chk
		s.checkerValid = true
		s.lowerContextStmts = nil
		s.hasUserTypes = false
		for _, ch := range children {
			cid := ast.NodeID(ch)
			if needsLowerContext(s.arena, cid) {
				s.lowerContextStmts = append(s.lowerContextStmts, cid)
			}
			if declaresUserType(s.arena, cid) {
				s.hasUserTypes = true
			}
		}
	}

	valStr := "()"
	if val != nil {
		valStr = val.String()
	}
	return fmt.Sprintf("val %s : %s = %s", bindingName, tyStr, valStr), nil
}

func (s *Session) inspectType(expr string) (string, error) {
	if err := s.ensureFrontend(); err != nil {
		return "", err
	}
	useTurnArena := !s.checkerNeedsASTArena()
	var turnArena *ast.Arena
	var mark astArenaMark
	var origTTLen, origOptLen, origExtLen int
	if useTurnArena {
		turnArena = ast.NewArena(64, 64, s.strings)
	} else {
		turnArena = s.arena
		mark = markASTArena(s.arena)
		origTTLen = len(s.checker.Types.TypeTestKinds)
		origOptLen = len(s.checker.Types.OptionalCalls)
		origExtLen = len(s.checker.Types.ExtMethodCalls)
	}
	p, root, err := parser.ParseSource([]byte(expr+"\n"), turnArena)
	if err != nil {
		if !useTurnArena {
			restoreASTArena(s.arena, mark)
		}
		return "", err
	}
	if useTurnArena {
		origAST, origNT := s.checker.AST, s.checker.NodeTypes
		origTT, origOpt, origExt := s.checker.Types.TypeTestKinds, s.checker.Types.OptionalCalls, s.checker.Types.ExtMethodCalls
		s.checker.AST = turnArena
		s.checker.NodeTypes = make([]types.TypeID, len(turnArena.Nodes)+8)
		s.checker.Types.TypeTestKinds = nil
		s.checker.Types.OptionalCalls = nil
		s.checker.Types.ExtMethodCalls = nil
		defer func() {
			s.checker.AST = origAST
			s.checker.NodeTypes = origNT
			s.checker.Types.TypeTestKinds = origTT
			s.checker.Types.OptionalCalls = origOpt
			s.checker.Types.ExtMethodCalls = origExt
		}()
	}
	s.checker.AttachSource(p.Source(), p.Tokens())
	s.checker.Warnings = nil
	ty, err := s.checker.Infer(root)
	if err != nil {
		s.checkerValid = false
		return "", err
	}
	res := fmt.Sprintf("%s : %s", expr, s.checker.Types.Format(ty))
	progNode := turnArena.Get(root)
	if hasAnyPersistentStmt(turnArena, turnArena.ExtraSlice(progNode.Left, progNode.Right)) {
		s.checkerValid = false
	} else if !useTurnArena {
		s.cleanupTransientArena(mark, origTTLen, origOptLen, origExtLen)
	}
	return res, nil
}

func (s *Session) inspectIR(expr string) (string, error) {
	if err := s.ensureFrontend(); err != nil {
		return "", err
	}
	useTurnArena := !s.checkerNeedsASTArena()
	var turnArena *ast.Arena
	var mark astArenaMark
	var origTTLen, origOptLen, origExtLen int
	if useTurnArena {
		turnArena = ast.NewArena(64, 64, s.strings)
	} else {
		turnArena = s.arena
		mark = markASTArena(s.arena)
		origTTLen = len(s.checker.Types.TypeTestKinds)
		origOptLen = len(s.checker.Types.OptionalCalls)
		origExtLen = len(s.checker.Types.ExtMethodCalls)
	}
	p, root, err := parser.ParseSource([]byte(expr+"\n"), turnArena)
	if err != nil {
		if !useTurnArena {
			restoreASTArena(s.arena, mark)
		}
		return "", err
	}
	if useTurnArena {
		origAST, origNT := s.checker.AST, s.checker.NodeTypes
		origTT, origOpt, origExt := s.checker.Types.TypeTestKinds, s.checker.Types.OptionalCalls, s.checker.Types.ExtMethodCalls
		s.checker.AST = turnArena
		s.checker.NodeTypes = make([]types.TypeID, len(turnArena.Nodes)+8)
		s.checker.Types.TypeTestKinds = nil
		s.checker.Types.OptionalCalls = nil
		s.checker.Types.ExtMethodCalls = nil
		defer func() {
			s.checker.AST = origAST
			s.checker.NodeTypes = origNT
			s.checker.Types.TypeTestKinds = origTT
			s.checker.Types.OptionalCalls = origOpt
			s.checker.Types.ExtMethodCalls = origExt
		}()
	}
	s.checker.AttachSource(p.Source(), p.Tokens())
	s.checker.Warnings = nil
	if _, err := s.checker.Infer(root); err != nil {
		s.checkerValid = false
		return "", err
	}
	progNode := turnArena.Get(root)
	newChildren := turnArena.ExtraSlice(progNode.Left, progNode.Right)
	prog := s.lowerWithContext(turnArena, root, newChildren)
	if hasAnyPersistentStmt(turnArena, newChildren) {
		s.checkerValid = false
	} else if !useTurnArena {
		s.cleanupTransientArena(mark, origTTLen, origOptLen, origExtLen)
	}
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
	if err := s.ensureFrontend(); err != nil {
		return "", err
	}
	useTurnArena := !s.checkerNeedsASTArena()
	var turnArena *ast.Arena
	var mark astArenaMark
	var origTTLen, origOptLen, origExtLen int
	if useTurnArena {
		turnArena = ast.NewArena(64, 64, s.strings)
	} else {
		turnArena = s.arena
		mark = markASTArena(s.arena)
		origTTLen = len(s.checker.Types.TypeTestKinds)
		origOptLen = len(s.checker.Types.OptionalCalls)
		origExtLen = len(s.checker.Types.ExtMethodCalls)
	}
	p, root, err := parser.ParseSource([]byte("fn () -> ("+expr+")\n"), turnArena)
	if err != nil {
		if !useTurnArena {
			restoreASTArena(s.arena, mark)
		}
		return "", err
	}
	if useTurnArena {
		origAST, origNT := s.checker.AST, s.checker.NodeTypes
		origTT, origOpt, origExt := s.checker.Types.TypeTestKinds, s.checker.Types.OptionalCalls, s.checker.Types.ExtMethodCalls
		s.checker.AST = turnArena
		s.checker.NodeTypes = make([]types.TypeID, len(turnArena.Nodes)+8)
		s.checker.Types.TypeTestKinds = nil
		s.checker.Types.OptionalCalls = nil
		s.checker.Types.ExtMethodCalls = nil
		defer func() {
			s.checker.AST = origAST
			s.checker.NodeTypes = origNT
			s.checker.Types.TypeTestKinds = origTT
			s.checker.Types.OptionalCalls = origOpt
			s.checker.Types.ExtMethodCalls = origExt
		}()
	}
	s.checker.AttachSource(p.Source(), p.Tokens())
	s.checker.Warnings = nil
	if _, err := s.checker.Infer(root); err != nil {
		s.checkerValid = false
		return "", err
	}
	progNode := turnArena.Get(root)
	newChildren := turnArena.ExtraSlice(progNode.Left, progNode.Right)
	deltaProg := s.lowerWithContext(turnArena, root, newChildren)
	if !useTurnArena {
		s.cleanupTransientArena(mark, origTTLen, origOptLen, origExtLen)
	}
	ir.Optimize(deltaProg)

	origInstrsLen := len(s.prog.Instrs)
	origExtraLen := len(s.prog.Extra)
	origRoot := s.prog.Root
	deltaRoot := ir.AppendProgram(s.prog, deltaProg)
	s.prog.Root = deltaRoot
	defer func() {
		s.prog.Instrs = s.prog.Instrs[:origInstrsLen]
		s.prog.Extra = s.prog.Extra[:origExtraLen]
		s.prog.Root = origRoot
	}()

	vm := s.vm.CloneForWorker()
	vm.Stdout = io.Discard
	vm.Prog = s.prog
	vm.RefreshProgram()
	fnVal, err := vm.Run()
	if err != nil {
		return "", err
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

var (
	commentLinePrefix  = []byte("//")
	commentBlockPrefix = []byte("(*")
	commentSpecialByte = func() [256]bool {
		var t [256]bool
		for _, c := range []byte{'\n', ' ', '\t', '\r', '"', '@', '$', '\'', '/', '(', '{', '}', ':'} {
			t[c] = true
		}
		return t
	}()
)

// extractComments scans FML source bytes and returns all `//` line comments and
// nested `(* ... *)` block comments with their byte offsets and line positions.
func extractComments(src []byte) []sourceComment {
	if !bytes.Contains(src, commentLinePrefix) && !bytes.Contains(src, commentBlockPrefix) {
		return nil
	}
	var out []sourceComment
	n := len(src)
	line := 1
	codeOnLine := false
	var interpBuf [8]int
	interpStack := interpBuf[:0]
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
		if !commentSpecialByte[b] {
			codeOnLine = true
			i++
			for i < n && !commentSpecialByte[src[i]] {
				i++
			}
			continue
		}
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
	case ast.KindPrefix, ast.KindRaise, ast.KindLazy:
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
	case ast.KindFieldAccess, ast.KindSlice:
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

const docSlabSize = 1024

type docSlab [docSlabSize]stdlib.Doc

var docSlabPool = sync.Pool{
	New: func() any {
		return new(docSlab)
	},
}

type docArena struct {
	slabsBuf [4]*docSlab
	slabs    []*docSlab
	curSlab  *docSlab
	curIdx   int
	pooled   bool
}

func (a *docArena) growSlot() *stdlib.Doc {
	var slab *docSlab
	if a.pooled {
		slab = docSlabPool.Get().(*docSlab)
	} else {
		slab = new(docSlab)
	}
	if a.slabs == nil {
		a.slabs = a.slabsBuf[:0]
	}
	a.slabs = append(a.slabs, slab)
	a.curSlab = slab
	a.curIdx = 1
	return &slab[0]
}

func (a *docArena) nextSlot() *stdlib.Doc {
	if a.curSlab == nil || a.curIdx >= docSlabSize {
		return a.growSlot()
	}
	slot := &a.curSlab[a.curIdx]
	a.curIdx++
	return slot
}

func (a *docArena) reset() {
	if len(a.slabs) == 0 {
		return
	}
	if a.curSlab != nil && a.curIdx > 0 {
		clear(a.curSlab[:a.curIdx])
	}
	for i := 0; i < len(a.slabs)-1; i++ {
		clear(a.slabs[i][:])
		if a.pooled {
			docSlabPool.Put(a.slabs[i])
		}
		a.slabs[i] = nil
	}
	if len(a.slabs) > 1 {
		a.slabs[0] = a.curSlab
		a.slabs = a.slabs[:1]
	}
	a.curIdx = 0
}

func (a *docArena) release() {
	if len(a.slabs) == 0 {
		return
	}
	if a.curSlab != nil && a.curIdx > 0 {
		clear(a.curSlab[:a.curIdx])
	}
	for i := 0; i < len(a.slabs); i++ {
		if i < len(a.slabs)-1 {
			clear(a.slabs[i][:])
		}
		if a.pooled {
			docSlabPool.Put(a.slabs[i])
		}
		a.slabs[i] = nil
	}
	a.slabs = nil
	a.curSlab = nil
	a.curIdx = 0
}

var (
	docNilSingleton      = &stdlib.Doc{Kind: stdlib.DocNil}
	docLineSingleton     = &stdlib.Doc{Kind: stdlib.DocLine}
	docHardLineSingleton = &stdlib.Doc{Kind: stdlib.DocHardLine}

	docTxtEmpty       = &stdlib.Doc{Kind: stdlib.DocText, Text: ""}
	docTxtSpace       = &stdlib.Doc{Kind: stdlib.DocText, Text: " "}
	docTxtUnit        = &stdlib.Doc{Kind: stdlib.DocText, Text: "()"}
	docTxtLParen      = &stdlib.Doc{Kind: stdlib.DocText, Text: "("}
	docTxtRParen      = &stdlib.Doc{Kind: stdlib.DocText, Text: ")"}
	docTxtCommaSp     = &stdlib.Doc{Kind: stdlib.DocText, Text: ", "}
	docTxtSemiSp      = &stdlib.Doc{Kind: stdlib.DocText, Text: "; "}
	docTxtColonSp     = &stdlib.Doc{Kind: stdlib.DocText, Text: ": "}
	docTxtSpColonSp   = &stdlib.Doc{Kind: stdlib.DocText, Text: " : "}
	docTxtDot         = &stdlib.Doc{Kind: stdlib.DocText, Text: "."}
	docTxtUnderscore  = &stdlib.Doc{Kind: stdlib.DocText, Text: "_"}
	docTxtTrue        = &stdlib.Doc{Kind: stdlib.DocText, Text: "true"}
	docTxtFalse       = &stdlib.Doc{Kind: stdlib.DocText, Text: "false"}
	docTxtEq          = &stdlib.Doc{Kind: stdlib.DocText, Text: " ="}
	docTxtSpEqSp      = &stdlib.Doc{Kind: stdlib.DocText, Text: " = "}
	docTxtArrow       = &stdlib.Doc{Kind: stdlib.DocText, Text: " ->"}
	docTxtSpArrowSp   = &stdlib.Doc{Kind: stdlib.DocText, Text: " -> "}
	docTxtPipeSp      = &stdlib.Doc{Kind: stdlib.DocText, Text: "| "}
	docTxtSpPipeSp    = &stdlib.Doc{Kind: stdlib.DocText, Text: " | "}
	docTxtLBrack      = &stdlib.Doc{Kind: stdlib.DocText, Text: "["}
	docTxtRBrack      = &stdlib.Doc{Kind: stdlib.DocText, Text: "]"}
	docTxtArrOpen     = &stdlib.Doc{Kind: stdlib.DocText, Text: "[|"}
	docTxtArrClose    = &stdlib.Doc{Kind: stdlib.DocText, Text: "|]"}
	docTxtLBrace      = &stdlib.Doc{Kind: stdlib.DocText, Text: "{"}
	docTxtRBrace      = &stdlib.Doc{Kind: stdlib.DocText, Text: "}"}
	docTxtLBraceSp    = &stdlib.Doc{Kind: stdlib.DocText, Text: "{ "}
	docTxtSpRBrace    = &stdlib.Doc{Kind: stdlib.DocText, Text: " }"}
	docTxtSpIn        = &stdlib.Doc{Kind: stdlib.DocText, Text: " in"}
	docTxtIfSp        = &stdlib.Doc{Kind: stdlib.DocText, Text: "if "}
	docTxtThen        = &stdlib.Doc{Kind: stdlib.DocText, Text: "then"}
	docTxtSpThen      = &stdlib.Doc{Kind: stdlib.DocText, Text: " then"}
	docTxtElse        = &stdlib.Doc{Kind: stdlib.DocText, Text: "else"}
	docTxtMatchSp     = &stdlib.Doc{Kind: stdlib.DocText, Text: "match "}
	docTxtSpWith      = &stdlib.Doc{Kind: stdlib.DocText, Text: " with"}
	docTxtSpPlus      = &stdlib.Doc{Kind: stdlib.DocText, Text: " +"}
	docTxtSpMinus     = &stdlib.Doc{Kind: stdlib.DocText, Text: " -"}
	docTxtSpStar      = &stdlib.Doc{Kind: stdlib.DocText, Text: " *"}
	docTxtSpSlash     = &stdlib.Doc{Kind: stdlib.DocText, Text: " /"}
	docTxtSpStarSp    = &stdlib.Doc{Kind: stdlib.DocText, Text: " * "}
	docTxtSpPipeRight = &stdlib.Doc{Kind: stdlib.DocText, Text: " |>"}
	docTxtSpCons      = &stdlib.Doc{Kind: stdlib.DocText, Text: " ::"}
	docTxtSpAnd       = &stdlib.Doc{Kind: stdlib.DocText, Text: " &&"}
	docTxtSpOr        = &stdlib.Doc{Kind: stdlib.DocText, Text: " ||"}
	docTxtSpLt        = &stdlib.Doc{Kind: stdlib.DocText, Text: " <"}
	docTxtSpGt        = &stdlib.Doc{Kind: stdlib.DocText, Text: " >"}
	docTxtSpLe        = &stdlib.Doc{Kind: stdlib.DocText, Text: " <="}
	docTxtSpGe        = &stdlib.Doc{Kind: stdlib.DocText, Text: " >="}
	docTxtSpNe        = &stdlib.Doc{Kind: stdlib.DocText, Text: " <>"}
	docTxtSpEqEq      = &stdlib.Doc{Kind: stdlib.DocText, Text: " =="}
	docTxtSpBangEq    = &stdlib.Doc{Kind: stdlib.DocText, Text: " !="}
	docTxtSpPercent   = &stdlib.Doc{Kind: stdlib.DocText, Text: " %"}
	docTxtSpAt        = &stdlib.Doc{Kind: stdlib.DocText, Text: " @"}
	docTxtSpOfSp      = &stdlib.Doc{Kind: stdlib.DocText, Text: " of "}
	docTxtEnd         = &stdlib.Doc{Kind: stdlib.DocText, Text: "end"}
	docTxtLetSp       = &stdlib.Doc{Kind: stdlib.DocText, Text: "let "}
	docTxtLetRecSp    = &stdlib.Doc{Kind: stdlib.DocText, Text: "let rec "}
	docTxtLetMutSp    = &stdlib.Doc{Kind: stdlib.DocText, Text: "let mutable "}
	docTxtLetUseSp    = &stdlib.Doc{Kind: stdlib.DocText, Text: "let use "}
	docTxtAndSp       = &stdlib.Doc{Kind: stdlib.DocText, Text: "and "}
	docTxtTypeSp      = &stdlib.Doc{Kind: stdlib.DocText, Text: "type "}
	docTxtModuleSp    = &stdlib.Doc{Kind: stdlib.DocText, Text: "module "}
	docTxtMutSp       = &stdlib.Doc{Kind: stdlib.DocText, Text: "mutable "}
	docTxtEqLBraceSp  = &stdlib.Doc{Kind: stdlib.DocText, Text: " = { "}
	docTxtEqLBrace    = &stdlib.Doc{Kind: stdlib.DocText, Text: " = {"}
	docTxtAssignSp    = &stdlib.Doc{Kind: stdlib.DocText, Text: " <- "}
)

func singletonTextDoc(s string) *stdlib.Doc {
	switch s {
	case "":
		return docTxtEmpty
	case " ":
		return docTxtSpace
	case "()":
		return docTxtUnit
	case "(":
		return docTxtLParen
	case ")":
		return docTxtRParen
	case ", ":
		return docTxtCommaSp
	case "; ":
		return docTxtSemiSp
	case ": ":
		return docTxtColonSp
	case " : ":
		return docTxtSpColonSp
	case ".":
		return docTxtDot
	case "_":
		return docTxtUnderscore
	case "true":
		return docTxtTrue
	case "false":
		return docTxtFalse
	case " =":
		return docTxtEq
	case " = ":
		return docTxtSpEqSp
	case " ->":
		return docTxtArrow
	case " -> ":
		return docTxtSpArrowSp
	case "| ":
		return docTxtPipeSp
	case " | ":
		return docTxtSpPipeSp
	case "[":
		return docTxtLBrack
	case "]":
		return docTxtRBrack
	case "[|":
		return docTxtArrOpen
	case "|]":
		return docTxtArrClose
	case "{":
		return docTxtLBrace
	case "}":
		return docTxtRBrace
	case "{ ":
		return docTxtLBraceSp
	case " }":
		return docTxtSpRBrace
	case " in":
		return docTxtSpIn
	case "if ":
		return docTxtIfSp
	case "then":
		return docTxtThen
	case " then":
		return docTxtSpThen
	case "else":
		return docTxtElse
	case "match ":
		return docTxtMatchSp
	case " with":
		return docTxtSpWith
	case " +":
		return docTxtSpPlus
	case " -":
		return docTxtSpMinus
	case " *":
		return docTxtSpStar
	case " /":
		return docTxtSpSlash
	case " * ":
		return docTxtSpStarSp
	case " |>":
		return docTxtSpPipeRight
	case " ::":
		return docTxtSpCons
	case " &&":
		return docTxtSpAnd
	case " ||":
		return docTxtSpOr
	case " <":
		return docTxtSpLt
	case " >":
		return docTxtSpGt
	case " <=":
		return docTxtSpLe
	case " >=":
		return docTxtSpGe
	case " <>":
		return docTxtSpNe
	case " ==":
		return docTxtSpEqEq
	case " !=":
		return docTxtSpBangEq
	case " %":
		return docTxtSpPercent
	case " @":
		return docTxtSpAt
	case " of ":
		return docTxtSpOfSp
	case "end":
		return docTxtEnd
	case "let ":
		return docTxtLetSp
	case "let rec ":
		return docTxtLetRecSp
	case "let mutable ":
		return docTxtLetMutSp
	case "let use ":
		return docTxtLetUseSp
	case "and ":
		return docTxtAndSp
	case "type ":
		return docTxtTypeSp
	case "module ":
		return docTxtModuleSp
	case "mutable ":
		return docTxtMutSp
	case " = { ":
		return docTxtEqLBraceSp
	case " = {":
		return docTxtEqLBrace
	case " <- ":
		return docTxtAssignSp
	}
	return nil
}

func (f *formatter) spacedInfixOpDoc(opKind token.TokenKind) *stdlib.Doc {
	switch opKind {
	case token.TokenPlus:
		return docTxtSpPlus
	case token.TokenMinus:
		return docTxtSpMinus
	case token.TokenStar:
		return docTxtSpStar
	case token.TokenSlash:
		return docTxtSpSlash
	case token.TokenPercent:
		return docTxtSpPercent
	case token.TokenAppend:
		return docTxtSpAt
	case token.TokenEq:
		return docTxtSpEqEq
	case token.TokenNeq:
		return docTxtSpNe
	case token.TokenLt:
		return docTxtSpLt
	case token.TokenGt:
		return docTxtSpGt
	case token.TokenLe:
		return docTxtSpLe
	case token.TokenGe:
		return docTxtSpGe
	case token.TokenAndAnd:
		return docTxtSpAnd
	case token.TokenOrOr:
		return docTxtSpOr
	case token.TokenCons:
		return docTxtSpCons
	case token.TokenPipeRight:
		return docTxtSpPipeRight
	default:
		return f.text(" " + opKind.String())
	}
}

type formatter struct {
	arena    *ast.Arena
	tokens   []token.Token
	comments []sourceComment
	next     int
	maxWidth int
	docs     docArena
}

func (f *formatter) text(s string) *stdlib.Doc {
	if d := singletonTextDoc(s); d != nil {
		return d
	}
	slot := f.docs.nextSlot()
	slot.Kind = stdlib.DocText
	slot.Text = s
	return slot
}

func (f *formatter) cat(a, b *stdlib.Doc) *stdlib.Doc {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	slot := f.docs.nextSlot()
	slot.Kind = stdlib.DocCat
	slot.Left = a
	slot.Right = b
	return slot
}

func (f *formatter) seq(docs ...*stdlib.Doc) *stdlib.Doc {
	var res *stdlib.Doc
	for _, d := range docs {
		if d == nil {
			continue
		}
		if res == nil {
			res = d
		} else {
			slot := f.docs.nextSlot()
			slot.Kind = stdlib.DocCat
			slot.Left = res
			slot.Right = d
			res = slot
		}
	}
	if res == nil {
		return docNilSingleton
	}
	return res
}

func (f *formatter) leadBody(sep *stdlib.Doc, leads []*stdlib.Doc, body *stdlib.Doc) *stdlib.Doc {
	res := sep
	for _, ld := range leads {
		if ld != nil {
			res = f.cat(res, ld)
		}
	}
	return f.cat(res, body)
}

func (f *formatter) group(d *stdlib.Doc) *stdlib.Doc {
	slot := f.docs.nextSlot()
	slot.Kind = stdlib.DocGroup
	slot.Left = d
	return slot
}

func (f *formatter) nest(indent int, d *stdlib.Doc) *stdlib.Doc {
	slot := f.docs.nextSlot()
	slot.Kind = stdlib.DocNest
	slot.Indent = indent
	slot.Left = d
	return slot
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
	case ast.KindInfix, ast.KindApply, ast.KindFieldAccess, ast.KindSlice,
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
		docs = append(docs, f.text(c.text), dHardLine())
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
		docs = append(docs, dHardLine(), f.text(c.text))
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
			return f.seq(f.text(" "), f.text(c.text))
		}
	}
	return nil
}

func (f *formatter) formatStmtList(children []uint32, allowZeroFirst bool, isRecTypes bool) *stdlib.Doc {
	var res *stdlib.Doc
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
			res = f.cat(res, dHardLine())
		}
		if hasTok && f.next < len(f.comments) && f.comments[f.next].offset < int(tk.Start) {
			for _, ld := range f.takeLeadingDocs(int(tk.Start)) {
				res = f.cat(res, ld)
			}
		}
		var stmtDoc *stdlib.Doc
		if isRecTypes && i > 0 {
			stmtDoc = f.formatTypeDeclWithKeyword(id, "and ")
		} else {
			stmtDoc = f.formatDoc(id, allowZeroFirst && i == 0)
		}
		res = f.cat(res, stmtDoc)
		if hasTok && f.next < len(f.comments) && !isMultilineNode(f.arena, id) {
			if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
				res = f.cat(res, trail)
			}
		}
	}
	if res == nil {
		return docNilSingleton
	}
	return res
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
		return f.seq(prefixDoc, f.text(" = struct end"))
	}
	var innerParts []*stdlib.Doc
	if len(children) > 0 {
		innerParts = append(innerParts, dHardLine(), f.formatStmtList(children, false, false))
	}
	if endOff >= 0 {
		innerParts = append(innerParts, f.takeBlockCommentsBefore(endOff)...)
	}
	return f.seq(
		prefixDoc,
		f.text(" = struct"),
		f.nest(4, f.seq(innerParts...)),
		dHardLine(),
		f.text("end"),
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
			patDoc = f.seq(f.text("("), patDoc, f.text(")"))
		}
		rhsID := ast.NodeID(extra[1])
		inBodyID := ast.NodeID(extra[2])
		leadDocs := f.takeLeadingForNode(rhsID, false)
		rhsDoc := f.formatDoc(rhsID, false)
		letDoc := f.seq(f.text(kw), patDoc, f.text(" ="), f.nest(4, f.leadBody(dLine(), leadDocs, rhsDoc)))
		if !isMultilineNode(f.arena, rhsID) && len(leadDocs) == 0 {
			letDoc = f.group(letDoc)
		}
		if inBodyID != ast.NoNode {
			inLead := f.takeLeadingForNode(inBodyID, false)
			inDoc := f.formatDoc(inBodyID, false)
			return f.group(f.seq(letDoc, f.text(" in"), dLine(), f.seq(inLead...), inDoc))
		}
		return letDoc
	}
	name := s.String(token.StringID(n.Data))
	headDoc := f.cat(f.text(kw), f.text(name))
	rhsID := ast.NodeID(n.Left)
	for rhsID != ast.NoNode {
		rn := *f.arena.Get(rhsID)
		if rn.Kind == ast.KindLambda && !f.isPlaceholderLambda(rn) {
			pStr, nextRHS := f.formatLambdaParam(rn)
			headDoc = f.cat(headDoc, f.cat(docTxtSpace, f.text(pStr)))
			rhsID = nextRHS
		} else {
			break
		}
	}
	headDoc = f.cat(headDoc, docTxtEq)
	leadDocs := f.takeLeadingForNode(rhsID, false)
	rhsDoc := f.formatDoc(rhsID, false)
	letDoc := f.cat(headDoc, f.nest(4, f.leadBody(dLine(), leadDocs, rhsDoc)))
	if !isMultilineNode(f.arena, rhsID) && len(leadDocs) == 0 {
		letDoc = f.group(letDoc)
	}
	if n.Right != 0 {
		inID := ast.NodeID(n.Right)
		inNode := f.arena.Get(inID)
		if n.Kind == ast.KindLetRec && inNode.Kind == ast.KindLetRec {
			andLead := f.takeLeadingForNode(inID, false)
			andDoc := f.formatLet(inID, "and ")
			return f.seq(letDoc, dHardLine(), f.seq(andLead...), andDoc)
		}
		inLead := f.takeLeadingForNode(inID, false)
		inDoc := f.formatDoc(inID, false)
		return f.group(f.seq(letDoc, f.text(" in"), dLine(), f.seq(inLead...), inDoc))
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
				inner = append(inner, f.seq(f.text(fName+": "), f.formatDoc(ast.NodeID(fn.Left), false)))
				if hasTok {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return f.seq(f.text(kw+name+" = {"), f.nest(4, f.seq(inner...)), dHardLine(), f.text("}"))
		}
		var parts *stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = f.cat(parts, docTxtSemiSp)
			}
			fn := f.arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			var fieldHead *stdlib.Doc
			if fn.Flags&ast.FlagMutable != 0 {
				fieldHead = f.cat(docTxtMutSp, f.cat(f.text(fName), docTxtColonSp))
			} else {
				fieldHead = f.cat(f.text(fName), docTxtColonSp)
			}
			parts = f.cat(parts, f.cat(fieldHead, f.formatDoc(ast.NodeID(fn.Left), false)))
		}
		return f.seq(f.text(kw), f.text(name), docTxtEqLBraceSp, parts, docTxtSpRBrace)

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
					caseDocs = append(caseDocs, f.seq(f.text("| "+cName+" of "), f.formatDoc(ast.NodeID(cn.Left), false)))
				} else {
					caseDocs = append(caseDocs, f.text("| "+cName))
				}
				if hasTok {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						caseDocs = append(caseDocs, trail)
					}
				}
			}
			return f.seq(f.text(kw+name+" ="), f.nest(4, f.seq(caseDocs...)))
		}
		var parts *stdlib.Doc
		for i, cID := range cases {
			if i > 0 {
				parts = f.cat(parts, docTxtSpPipeSp)
			}
			cn := f.arena.Get(ast.NodeID(cID))
			cName := s.String(token.StringID(cn.Data))
			if cn.Left != 0 {
				parts = f.cat(parts, f.seq(f.text(cName), docTxtSpOfSp, f.formatDoc(ast.NodeID(cn.Left), false)))
			} else {
				parts = f.cat(parts, f.text(cName))
			}
		}
		return f.group(f.seq(f.text(kw), f.text(name), docTxtSpEqSp, parts))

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
			return f.text(header)
		}
		return f.seq(f.text(header+" = "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindTypeProvider:
		name := s.String(token.StringID(n.Data))
		return f.seq(f.text(kw+name+" = "), f.formatDoc(ast.NodeID(n.Left), false), f.text("<"), f.formatDoc(ast.NodeID(n.Right), false), f.text(">"))

	case ast.KindClass:
		name := s.String(token.StringID(n.Data))
		ctorID := ast.NodeID(n.Left)
		ctorNode := f.arena.Get(ctorID)
		ctorDoc := f.formatDoc(ctorID, false)
		if ctorNode.Kind != ast.KindTypeAnnot && ctorNode.Kind != ast.KindUnit && ctorNode.Kind != ast.KindPatTuple {
			ctorDoc = f.seq(f.text("("), ctorDoc, f.text(")"))
		}
		membersDoc := f.formatDoc(ast.NodeID(n.Right), false)
		return f.seq(f.text(kw+name), ctorDoc, f.text(" ="), f.nest(4, f.seq(dHardLine(), membersDoc)))

	case ast.KindInterface:
		name := s.String(token.StringID(n.Data))
		membersDoc := f.formatDoc(ast.NodeID(n.Left), false)
		return f.seq(f.text(kw+name+" ="), f.nest(4, f.seq(dHardLine(), membersDoc)))

	case ast.KindTypeExt:
		name := s.String(token.StringID(n.Data))
		membersDoc := f.formatDoc(ast.NodeID(n.Left), false)
		return f.seq(f.text(kw+name+" with"), f.nest(4, f.seq(dHardLine(), membersDoc)))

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
			tyStr := stdlib.Pretty(80, f.formatDoc(ast.NodeID(pn.Right), false))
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
			patStr := stdlib.Pretty(80, f.formatDoc(ast.NodeID(extra[0]), false))
			return patStr, ast.NodeID(extra[2])
		}
	}
	return paramName, nextRHS
}

func (f *formatter) wrapChildLeft(childID ast.NodeID, parentPrec int) *stdlib.Doc {
	doc := f.formatDoc(childID, false)
	if childNeedsParensLeft(f.arena, childID, parentPrec) {
		return f.seq(f.text("("), doc, f.text(")"))
	}
	return doc
}

func (f *formatter) wrapChildRight(childID ast.NodeID, parentPrec int, parentRightAssoc bool) *stdlib.Doc {
	doc := f.formatDoc(childID, false)
	if childNeedsParensRight(f.arena, childID, parentPrec, parentRightAssoc) {
		return f.seq(f.text("("), doc, f.text(")"))
	}
	return doc
}

func (f *formatter) formatDoc(id ast.NodeID, allowZero bool) *stdlib.Doc {
	if id == ast.NoNode {
		return f.text("()")
	}
	n := *f.arena.Get(id)
	s := f.arena.Strings

	switch n.Kind {
	case ast.KindUnit:
		return f.text("()")
	case ast.KindBool:
		if n.Data != 0 {
			return f.text("true")
		}
		return f.text("false")
	case ast.KindInt:
		return f.text(strconv.FormatInt(int64(n.Data), 10))
	case ast.KindFloat:
		str := strconv.FormatFloat(math.Float64frombits(n.Data), 'g', -1, 64)
		if !strings.ContainsAny(str, ".eE") {
			str += ".0"
		}
		return f.text(str)
	case ast.KindString:
		return f.text(escapeFMLString(s.String(token.StringID(n.Data))))
	case ast.KindIdent:
		if f.isPlaceholderIdent(n) {
			return f.text("_")
		}
		return f.text(s.String(token.StringID(n.Data)))
	case ast.KindTypeIdent:
		return f.text(s.String(token.StringID(n.Data)))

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
		lamDoc := f.seq(f.text("fn "+pStr+" ->"), f.nest(4, f.leadBody(dLine(), leadDocs, body)))
		if !isMultilineNode(f.arena, nextRHS) && len(leadDocs) == 0 {
			return f.group(lamDoc)
		}
		return lamDoc

	case ast.KindTypeAnnot:
		return f.seq(f.text("("), f.formatDoc(ast.NodeID(n.Left), false), f.text(": "), f.formatDoc(ast.NodeID(n.Right), false), f.text(")"))

	case ast.KindInfix:
		opKind := token.TokenKind(n.Op)
		pPrec, pRight := exprPrec(f.arena, id)
		lID := ast.NodeID(n.Left)
		rID := ast.NodeID(n.Right)
		lDoc := f.wrapChildLeft(lID, pPrec)
		rDoc := f.wrapChildRight(rID, pPrec, pRight)
		// Wrap right unary minus after binary minus (`1 - (-2)`) for clarity and safety.
		if opKind == token.TokenMinus && rID != ast.NoNode {
			rn := f.arena.Get(rID)
			if rn.Kind == ast.KindPrefix && token.TokenKind(rn.Op) == token.TokenMinus && !childNeedsParensRight(f.arena, rID, pPrec, pRight) {
				rDoc = f.seq(docTxtLParen, rDoc, docTxtRParen)
			}
		}
		if opKind == token.TokenAssign {
			return f.group(f.seq(lDoc, docTxtAssignSp, rDoc))
		}
		return f.group(f.seq(lDoc, f.spacedInfixOpDoc(opKind), f.nest(4, f.cat(dLine(), rDoc))))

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
			inner = f.seq(f.text("("), inner, f.text(")"))
		}
		if opKind == token.TokenNot {
			return f.seq(f.text("not "), inner)
		}
		return f.seq(f.text("-"), inner)

	case ast.KindPipeRight:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecPipe)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecPipe, false)
		return f.group(f.seq(lDoc, f.nest(4, f.seq(dLine(), f.text("|> "), rDoc))))

	case ast.KindPipeLeft:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecPipe)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecPipe, true)
		return f.group(f.seq(lDoc, f.text(" <| "), rDoc))

	case ast.KindCompose:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecCompose)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecCompose, false)
		op := " >> "
		if n.Flags&ast.FlagBackward != 0 {
			op = " << "
		}
		return f.group(f.seq(lDoc, f.text(op), rDoc))

	case ast.KindRange:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecConsAppend)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecConsAppend, true)
		if n.Data != 0 {
			stepDoc := f.wrapChildLeft(ast.NodeID(n.Data), fmtPrecConsAppend)
			return f.seq(lDoc, f.text(" .. "), stepDoc, f.text(" .. "), rDoc)
		}
		return f.seq(lDoc, f.text(" .. "), rDoc)

	case ast.KindMutate:
		lDoc := f.wrapChildLeft(ast.NodeID(n.Left), fmtPrecMutate)
		rDoc := f.wrapChildRight(ast.NodeID(n.Right), fmtPrecMutate, true)
		return f.group(f.seq(lDoc, f.text(" <- "), rDoc))

	case ast.KindApply:
		fnID := ast.NodeID(n.Left)
		fnNode := f.arena.Get(fnID)
		fnDoc := f.formatDoc(fnID, false)
		if needsApplyFnParens(fnNode) {
			fnDoc = f.seq(f.text("("), fnDoc, f.text(")"))
		}
		argID := ast.NodeID(n.Right)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		argParens := needsApplyArgParens(f.arena, argNode)
		if argParens && f.isPlaceholderLambda(*argNode) && f.isPlaceholderFieldChain(ast.NodeID(argNode.Right)) {
			argParens = false
		}
		if argParens {
			argDoc = f.seq(f.text("("), argDoc, f.text(")"))
		}
		return f.group(f.seq(fnDoc, f.text(" "), argDoc))

	case ast.KindOption:
		if n.Data == 0 {
			return f.text("None")
		}
		argID := ast.NodeID(n.Left)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		if needsApplyArgParens(f.arena, argNode) {
			argDoc = f.seq(f.text("("), argDoc, f.text(")"))
		}
		return f.seq(f.text("Some "), argDoc)

	case ast.KindResult:
		ctor := "Error "
		if n.Data != 0 {
			ctor = "Ok "
		}
		argID := ast.NodeID(n.Left)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		if needsApplyArgParens(f.arena, argNode) {
			argDoc = f.seq(f.text("("), argDoc, f.text(")"))
		}
		return f.seq(f.text(ctor), argDoc)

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
			return f.group(f.seq(
				f.text("if "), cDoc, f.text(" then"),
				f.nest(4, f.leadBody(dLine(), thenLead, tDoc)),
				dLine(), f.seq(preElseDocs...), f.text("else"),
				f.nest(4, f.leadBody(dLine(), elseLead, eDoc)),
			))
		}
		return f.group(f.seq(
			f.text("if "), cDoc, f.text(" then"),
			f.nest(4, f.leadBody(dLine(), thenLead, tDoc)),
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
		return f.seq(append([]*stdlib.Doc{f.text("match "), scrutDoc, f.text(" with")}, armDocs...)...)

	case ast.KindMatchArm:
		patDoc := f.formatDoc(ast.NodeID(n.Left), false)
		var guardDoc *stdlib.Doc
		if n.Data != 0 {
			gn := f.arena.Get(ast.NodeID(n.Data))
			guardDoc = f.seq(f.text(" when "), f.formatDoc(ast.NodeID(gn.Left), false))
		}
		bodyID := ast.NodeID(n.Right)
		leadDocs := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		armDoc := f.seq(f.text("| "), patDoc, guardDoc, f.text(" ->"), f.nest(4, f.leadBody(dLine(), leadDocs, bodyDoc)))
		if !isMultilineNode(f.arena, bodyID) && len(leadDocs) == 0 {
			return f.group(armDoc)
		}
		return armDoc

	case ast.KindGuard:
		return f.seq(f.text("when "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindPatWildcard:
		return f.text("_")
	case ast.KindPatVar:
		return f.text(s.String(token.StringID(n.Data)))
	case ast.KindPatConst:
		if n.Left != 0 {
			return f.formatDoc(ast.NodeID(n.Left), false)
		}
		return f.text("()")
	case ast.KindPatTuple:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		var parts *stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = f.cat(parts, docTxtCommaSp)
			}
			parts = f.cat(parts, f.formatDoc(ast.NodeID(c), false))
		}
		if len(ch) == 1 {
			parts = f.cat(parts, f.text(","))
		}
		return f.seq(docTxtLParen, parts, docTxtRParen)
	case ast.KindPatList:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		var parts *stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = f.cat(parts, docTxtSemiSp)
			}
			parts = f.cat(parts, f.formatDoc(ast.NodeID(c), false))
		}
		return f.seq(docTxtLBrack, parts, docTxtRBrack)
	case ast.KindPatArray:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		var parts *stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = f.cat(parts, docTxtSemiSp)
			}
			parts = f.cat(parts, f.formatDoc(ast.NodeID(c), false))
		}
		return f.seq(f.text("[| "), parts, f.text(" |]"))
	case ast.KindPatCons:
		lID := ast.NodeID(n.Left)
		lNode := f.arena.Get(lID)
		lDoc := f.formatDoc(lID, false)
		if lNode.Kind == ast.KindPatCons || lNode.Kind == ast.KindPatAnd || lNode.Kind == ast.KindPatAs {
			lDoc = f.seq(f.text("("), lDoc, f.text(")"))
		}
		rID := ast.NodeID(n.Right)
		rNode := f.arena.Get(rID)
		rDoc := f.formatDoc(rID, false)
		if rNode.Kind == ast.KindPatAnd || rNode.Kind == ast.KindPatAs {
			rDoc = f.seq(f.text("("), rDoc, f.text(")"))
		}
		return f.seq(lDoc, f.text(" :: "), rDoc)
	case ast.KindPatRecord:
		fields := f.arena.ExtraSlice(n.Left, n.Right)
		var parts []*stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = append(parts, f.text("; "))
			}
			fn := f.arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			parts = append(parts, f.seq(f.text(fName+" = "), f.formatDoc(ast.NodeID(fn.Left), false)))
		}
		return f.seq(f.text("{ "), f.seq(parts...), f.text(" }"))
	case ast.KindPatDU:
		ctor := s.String(token.StringID(n.Data))
		var parts []*stdlib.Doc
		parts = append(parts, f.text(ctor))
		if n.Right != 0 {
			ab := f.arena.Get(ast.NodeID(n.Right))
			for _, aID := range f.arena.ExtraSlice(ab.Left, ab.Right) {
				parts = append(parts, f.text(" "), f.formatDoc(ast.NodeID(aID), false))
			}
		}
		if n.Left != 0 {
			subID := ast.NodeID(n.Left)
			subNode := f.arena.Get(subID)
			subDoc := f.formatDoc(subID, false)
			if (subNode.Kind == ast.KindPatDU && subNode.Left != 0) ||
				subNode.Kind == ast.KindPatCons || subNode.Kind == ast.KindPatAs || subNode.Kind == ast.KindPatAnd {
				subDoc = f.seq(f.text("("), subDoc, f.text(")"))
			}
			parts = append(parts, f.text(" "), subDoc)
		}
		return f.seq(parts...)
	case ast.KindPatAs:
		innerID := ast.NodeID(n.Left)
		innerNode := f.arena.Get(innerID)
		innerDoc := f.formatDoc(innerID, false)
		if innerNode.Kind == ast.KindPatCons || innerNode.Kind == ast.KindPatAnd || innerNode.Kind == ast.KindPatAs ||
			(innerNode.Kind == ast.KindPatDU && innerNode.Left != 0) {
			innerDoc = f.seq(f.text("("), innerDoc, f.text(")"))
		}
		return f.seq(innerDoc, f.text(" as "+s.String(token.StringID(n.Data))))
	case ast.KindPatAnd:
		lID := ast.NodeID(n.Left)
		rID := ast.NodeID(n.Right)
		lDoc := f.formatDoc(lID, false)
		rDoc := f.formatDoc(rID, false)
		if f.arena.Get(lID).Kind == ast.KindPatAs {
			lDoc = f.seq(f.text("("), lDoc, f.text(")"))
		}
		if f.arena.Get(rID).Kind == ast.KindPatAs {
			rDoc = f.seq(f.text("("), rDoc, f.text(")"))
		}
		return f.seq(lDoc, f.text(" & "), rDoc)
	case ast.KindPatTypeTest:
		return f.text(":? " + s.String(token.StringID(n.Data)))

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
					inner = append(inner, f.text(","))
				}
				if hasTok && !isMultilineNode(f.arena, cid) {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return f.seq(f.text("("), f.nest(4, f.seq(inner...)), dHardLine(), f.text(")"))
		}
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, f.text(", "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		if len(ch) == 1 {
			parts = append(parts, f.text(","))
		}
		return f.seq(f.text("("), f.seq(parts...), f.text(")"))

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
					inner = append(inner, f.text(";"))
				}
				if hasTok && !isMultilineNode(f.arena, cid) {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return f.seq(f.text("["), f.nest(4, f.seq(inner...)), dHardLine(), f.text("]"))
		}
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, f.text("; "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		return f.seq(f.text("["), f.seq(parts...), f.text("]"))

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
					inner = append(inner, f.text(";"))
				}
				if hasTok && !isMultilineNode(f.arena, cid) {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return f.seq(f.text("[|"), f.nest(4, f.seq(inner...)), dHardLine(), f.text("|]"))
		}
		var parts []*stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = append(parts, f.text("; "))
			}
			parts = append(parts, f.formatDoc(ast.NodeID(c), false))
		}
		if len(parts) == 0 {
			return f.text("[||]")
		}
		return f.seq(f.text("[| "), f.seq(parts...), f.text(" |]"))

	case ast.KindRecordLit:
		fields := f.arena.ExtraSlice(n.Left, n.Right)
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLBrace, token.TokenRBrace)
		if f.hasCommentBefore(closeOff) {
			header := f.text("{")
			if n.Data != 0 {
				header = f.seq(f.text("{ "), f.formatDoc(ast.NodeID(n.Data), false), f.text(" with"))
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
				inner = append(inner, f.seq(f.text(fName+" = "), f.formatDoc(valID, false)))
				if hasTok && !isMultilineNode(f.arena, valID) {
					if trail := f.takeTrailingDoc(int(tk.Line), nextOff); trail != nil {
						inner = append(inner, trail)
					}
				}
			}
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
			return f.seq(header, f.nest(4, f.seq(inner...)), dHardLine(), f.text("}"))
		}
		var parts []*stdlib.Doc
		for i, fID := range fields {
			if i > 0 {
				parts = append(parts, f.text("; "))
			}
			fn := f.arena.Get(ast.NodeID(fID))
			fName := s.String(token.StringID(fn.Data))
			parts = append(parts, f.seq(f.text(fName+" = "), f.formatDoc(ast.NodeID(fn.Left), false)))
		}
		if n.Data != 0 {
			return f.seq(f.text("{ "), f.formatDoc(ast.NodeID(n.Data), false), f.text(" with "), f.seq(parts...), f.text(" }"))
		}
		return f.seq(f.text("{ "), f.seq(parts...), f.text(" }"))

	case ast.KindRecordField:
		fName := s.String(token.StringID(n.Data))
		return f.seq(f.text(fName+" = "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindFieldAccess:
		recvID := ast.NodeID(n.Left)
		recvDoc := f.formatDoc(recvID, false)
		if fieldRecvNeedsParens(f.arena, recvID) {
			recvDoc = f.seq(f.text("("), recvDoc, f.text(")"))
		}
		return f.seq(recvDoc, f.text("."+s.String(token.StringID(n.Data))))

	case ast.KindSlice:
		recvID := ast.NodeID(n.Left)
		recvDoc := f.formatDoc(recvID, false)
		if fieldRecvNeedsParens(f.arena, recvID) {
			recvDoc = f.seq(f.text("("), recvDoc, f.text(")"))
		}
		var startDoc, endDoc *stdlib.Doc
		if n.Right != 0 {
			startDoc = f.formatDoc(ast.NodeID(n.Right), false)
		} else {
			startDoc = f.text("")
		}
		if n.Data != 0 {
			endDoc = f.formatDoc(ast.NodeID(n.Data), false)
		} else {
			endDoc = f.text("")
		}
		return f.seq(recvDoc, f.text(".["), startDoc, f.text(".."), endDoc, f.text("]"))

	case ast.KindMeasure:
		if n.Left == 0 {
			return f.text("[<Measure>] type " + s.String(token.StringID(n.Data)))
		}
		return f.seq(f.formatDoc(ast.NodeID(n.Left), false), f.text("<"), f.formatDoc(ast.NodeID(n.Right), false), f.text(">"))

	case ast.KindMeasureUnit:
		if n.Op == 0 {
			return f.text(s.String(token.StringID(n.Data)))
		}
		opStr := token.TokenKind(n.Op).String()
		return f.seq(f.formatDoc(ast.NodeID(n.Left), false), f.text(opStr), f.formatDoc(ast.NodeID(n.Right), false))

	case ast.KindRecordType, ast.KindDUType, ast.KindTypeAlias, ast.KindTypeProvider,
		ast.KindClass, ast.KindInterface, ast.KindTypeExt:
		return f.formatTypeDeclWithKeyword(id, "type ")

	case ast.KindDUCase:
		cName := s.String(token.StringID(n.Data))
		if n.Left != 0 {
			return f.seq(f.text(cName), docTxtSpOfSp, f.formatDoc(ast.NodeID(n.Left), false))
		}
		return f.text(cName)

	case ast.KindTypeTuple:
		ch := f.arena.ExtraSlice(n.Left, n.Right)
		var parts *stdlib.Doc
		for i, c := range ch {
			if i > 0 {
				parts = f.cat(parts, docTxtSpStarSp)
			}
			cd := f.formatDoc(ast.NodeID(c), false)
			if f.arena.Get(ast.NodeID(c)).Kind == ast.KindTypeArrow {
				cd = f.seq(docTxtLParen, cd, docTxtRParen)
			}
			parts = f.cat(parts, cd)
		}
		if parts == nil {
			return docNilSingleton
		}
		return parts

	case ast.KindTypeArrow:
		lDoc := f.formatDoc(ast.NodeID(n.Left), false)
		if f.arena.Get(ast.NodeID(n.Left)).Kind == ast.KindTypeArrow {
			lDoc = f.seq(f.text("("), lDoc, f.text(")"))
		}
		return f.seq(lDoc, f.text(" -> "), f.formatDoc(ast.NodeID(n.Right), false))

	case ast.KindTypeApp:
		rightNode := f.arena.Get(ast.NodeID(n.Right))
		if rightNode.Kind == ast.KindBlock {
			args := f.arena.ExtraSlice(rightNode.Left, rightNode.Right)
			var parts []*stdlib.Doc
			for i, aID := range args {
				if i > 0 {
					parts = append(parts, f.text(", "))
				}
				parts = append(parts, f.formatDoc(ast.NodeID(aID), false))
			}
			return f.seq(f.formatDoc(ast.NodeID(n.Left), false), f.text("<"), f.seq(parts...), f.text(">"))
		}
		return f.seq(f.formatDoc(ast.NodeID(n.Left), false), f.text("<"), f.formatDoc(ast.NodeID(n.Right), false), f.text(">"))

	case ast.KindWhile:
		condDoc := f.formatDoc(ast.NodeID(n.Left), false)
		bodyID := ast.NodeID(n.Right)
		leadDocs := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		return f.seq(f.text("while "), condDoc, f.text(" do"), f.nest(4, f.leadBody(dLine(), leadDocs, bodyDoc)))

	case ast.KindForIn:
		varName := s.String(token.StringID(n.Data))
		collDoc := f.formatDoc(ast.NodeID(n.Left), false)
		bodyID := ast.NodeID(n.Right)
		leadDocs := f.takeLeadingForNode(bodyID, false)
		bodyDoc := f.formatDoc(bodyID, false)
		return f.seq(f.text("for "+varName+" in "), collDoc, f.text(" do"), f.nest(4, f.leadBody(dLine(), leadDocs, bodyDoc)))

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
		return f.seq(f.text("for "+varName+" = "), startDoc, f.text(dir), endDoc, f.text(" do"), f.nest(4, f.leadBody(dLine(), leadDocs, bodyDoc)))

	case ast.KindCompExpr, ast.KindSeq:
		bName := s.String(token.StringID(n.Data))
		closeOff := f.findMatchingDelim(n.TokenIdx, token.TokenLBrace, token.TokenRBrace)
		bodyDoc := f.formatDoc(ast.NodeID(n.Left), false)
		inner := []*stdlib.Doc{dHardLine(), bodyDoc}
		if closeOff >= 0 {
			inner = append(inner, f.takeBlockCommentsBefore(closeOff)...)
		}
		return f.seq(f.text(bName+" {"), f.nest(4, f.seq(inner...)), dHardLine(), f.text("}"))

	case ast.KindBindBang:
		kw := "let! "
		if token.TokenKind(n.Op) == token.TokenDoBang {
			return f.seq(f.text("do! "), f.formatDoc(ast.NodeID(n.Left), false))
		} else if token.TokenKind(n.Op) == token.TokenUseBang {
			kw = "use! "
		}
		name := s.String(token.StringID(n.Data))
		return f.seq(f.text(kw+name+" = "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindReturn:
		kw := "return "
		if token.TokenKind(n.Op) == token.TokenReturnBang {
			kw = "return! "
		} else if token.TokenKind(n.Op) == token.TokenYield {
			kw = "yield "
		} else if token.TokenKind(n.Op) == token.TokenYieldBang {
			kw = "yield! "
		}
		return f.seq(f.text(kw), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindOpen:
		return f.text("open " + s.String(token.StringID(n.Data)))

	case ast.KindNamespace:
		return f.text("namespace " + s.String(token.StringID(n.Data)))

	case ast.KindExceptionDecl:
		name := s.String(token.StringID(n.Data))
		if n.Left != 0 {
			return f.seq(f.text("exception "+name+" of "), f.formatDoc(ast.NodeID(n.Left), false))
		}
		return f.text("exception " + name)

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
		return f.seq(append([]*stdlib.Doc{
			f.text("try"),
			f.nest(4, f.leadBody(dHardLine(), bodyLead, bodyDoc)),
			dHardLine(), f.seq(preWithDocs...), f.text("with"),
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
		return f.seq(
			f.text("try"),
			f.nest(4, f.leadBody(dHardLine(), bodyLead, bodyDoc)),
			dHardLine(), f.seq(preFinDocs...), f.text("finally"),
			f.nest(4, f.leadBody(dHardLine(), cleanupLead, cleanupDoc)),
		)

	case ast.KindRaise:
		argID := ast.NodeID(n.Left)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		if needsApplyArgParens(f.arena, argNode) {
			argDoc = f.seq(f.text("("), argDoc, f.text(")"))
		}
		return f.seq(f.text("raise "), argDoc)

	case ast.KindLazy:
		argID := ast.NodeID(n.Left)
		argNode := f.arena.Get(argID)
		argDoc := f.formatDoc(argID, false)
		if needsApplyArgParens(f.arena, argNode) {
			argDoc = f.seq(f.text("("), argDoc, f.text(")"))
		}
		return f.seq(f.text("lazy "), argDoc)

	case ast.KindInterpolatedString:
		parts := f.arena.ExtraSlice(n.Left, n.Right)
		docs := make([]*stdlib.Doc, 0, len(parts)+2)
		docs = append(docs, f.text(`$"`))
		for _, pID := range parts {
			pn := *f.arena.Get(ast.NodeID(pID))
			if pn.Kind == ast.KindString {
				docs = append(docs, f.text(escapeInterpLiteral(s.String(token.StringID(pn.Data)))))
			} else {
				docs = append(docs, f.formatDoc(ast.NodeID(pID), false))
			}
		}
		docs = append(docs, f.text(`"`))
		return f.seq(docs...)

	case ast.KindInterpHole:
		// Format hole expression without emitting inline comments inside single-line `{...}`.
		sub := &formatter{arena: f.arena, tokens: f.tokens, maxWidth: 1000}
		exprStr := strings.ReplaceAll(stdlib.Pretty(1000, sub.formatDoc(ast.NodeID(n.Left), false)), "\n", " ")
		if n.Data != 0 {
			return f.text("{" + exprStr + ":" + s.String(token.StringID(n.Data)) + "}")
		}
		return f.text("{" + exprStr + "}")

	case ast.KindAttr:
		attrDoc := f.text("[<" + s.String(token.StringID(n.Data)) + ">]")
		if n.Left != 0 {
			targetID := ast.NodeID(n.Left)
			leadDocs := f.takeLeadingForNode(targetID, false)
			return f.seq(attrDoc, dHardLine(), f.seq(leadDocs...), f.formatDoc(targetID, false))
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
		headerDoc := f.text("module " + name + " " + paramSpec)
		if paramNode.Right != 0 {
			outSigDoc := f.formatDoc(ast.NodeID(paramNode.Right), false)
			headerDoc = f.seq(headerDoc, f.text(" : "), outSigDoc)
		}
		bodyID := ast.NodeID(n.Right)
		bodyNode := *f.arena.Get(bodyID)
		if bodyNode.Kind == ast.KindBlock && bodyNode.Op == uint16(token.TokenStruct) {
			return f.formatStructBlock(bodyID, headerDoc)
		}
		bodyDoc := f.formatDoc(bodyID, false)
		return f.seq(headerDoc, f.text(" ="), f.nest(4, f.seq(dHardLine(), bodyDoc)))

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
			return f.seq(f.text("{ new "+iface+" with"), f.nest(4, f.seq(inner...)), dHardLine(), f.text("}"))
		}
		return f.seq(f.text("{ new "+iface+" with"), f.nest(4, f.seq(dLine(), membersDoc)), dLine(), f.text("}"))

	case ast.KindMember:
		if token.TokenKind(n.Op) == token.TokenInherit {
			return f.seq(f.text("inherit "), f.formatDoc(ast.NodeID(n.Left), false))
		}
		if token.TokenKind(n.Op) == token.TokenVal {
			kw := "val "
			if n.Flags&ast.FlagMutable != 0 {
				kw = "val mutable "
			}
			return f.seq(f.text(kw+s.String(token.StringID(n.Data))+" : "), f.formatDoc(ast.NodeID(n.Left), false))
		}
		prefix := ""
		if n.Flags&ast.FlagStatic != 0 {
			prefix += "static "
		}
		if n.Flags&ast.FlagAbstract != 0 {
			return f.seq(f.text(prefix+"abstract member "+s.String(token.StringID(n.Data))+" : "), f.formatDoc(ast.NodeID(n.Left), false))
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
		memDoc := f.seq(f.text(header), f.nest(4, f.leadBody(dLine(), leadDocs, rhsDoc)))
		if !isMultilineNode(f.arena, rhsID) && len(leadDocs) == 0 {
			return f.group(memDoc)
		}
		return memDoc

	case ast.KindValDecl:
		name := s.String(token.StringID(n.Data))
		kw := "val "
		if n.Flags&ast.FlagMutable != 0 {
			kw = "val mutable "
		}
		return f.seq(f.text(kw+name+" : "), f.formatDoc(ast.NodeID(n.Left), false))

	case ast.KindSig:
		specs := f.arena.ExtraSlice(n.Left, n.Right)
		endOff := f.findMatchingEnd(n.TokenIdx)
		prefix := "sig"
		if n.Data != 0 {
			prefix = "module type " + s.String(token.StringID(n.Data)) + " = sig"
		}
		if len(specs) == 0 && !f.hasCommentBefore(endOff) {
			return f.text(prefix + " end")
		}
		var inner []*stdlib.Doc
		if len(specs) > 0 {
			inner = append(inner, dHardLine(), f.formatStmtList(specs, false, false))
		}
		if endOff >= 0 {
			inner = append(inner, f.takeBlockCommentsBefore(endOff)...)
		}
		return f.seq(f.text(prefix), f.nest(4, f.seq(inner...)), dHardLine(), f.text("end"))

	case ast.KindModule:
		name := s.String(token.StringID(n.Data))
		headerDoc := f.cat(docTxtModuleSp, f.text(name))
		if n.Left == 0 {
			if n.Right != 0 {
				return f.seq(headerDoc, docTxtSpColonSp, f.formatDoc(ast.NodeID(n.Right), false))
			}
			return headerDoc
		}
		if n.Right != 0 {
			headerDoc = f.seq(headerDoc, f.text(" : "), f.formatDoc(ast.NodeID(n.Right), false))
		}
		bodyID := ast.NodeID(n.Left)
		bodyNode := *f.arena.Get(bodyID)
		if bodyNode.Kind == ast.KindIdent {
			return f.seq(headerDoc, f.text(" = "), f.formatDoc(bodyID, false))
		}
		if bodyNode.Kind == ast.KindApply &&
			f.arena.Get(ast.NodeID(bodyNode.Left)).Kind == ast.KindIdent &&
			f.arena.Get(ast.NodeID(bodyNode.Right)).Kind == ast.KindIdent {
			appDoc := f.seq(f.formatDoc(ast.NodeID(bodyNode.Left), false), f.text("("), f.formatDoc(ast.NodeID(bodyNode.Right), false), f.text(")"))
			return f.seq(headerDoc, f.text(" = "), appDoc)
		}
		if bodyNode.Kind == ast.KindBlock && bodyNode.Op == uint16(token.TokenStruct) {
			return f.formatStructBlock(bodyID, headerDoc)
		}
		if bodyNode.Kind == ast.KindBlock && bodyNode.Right == 0 {
			return f.seq(headerDoc, f.text(" = struct end"))
		}
		bodyDoc := f.formatDoc(bodyID, false)
		return f.seq(headerDoc, f.text(" ="), f.nest(4, f.seq(dHardLine(), bodyDoc)))

	case ast.KindQuote:
		return f.seq(f.text("<@ "), f.formatDoc(ast.NodeID(n.Left), false), f.text(" @>"))

	case ast.KindActivePattern:
		items := f.arena.ExtraSlice(n.Left, n.Right)
		if len(items) == 0 {
			return f.text("let (||) = ()")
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
		apDoc := f.seq(f.text(header), f.nest(4, f.leadBody(dLine(), leadDocs, bodyDoc)))
		if !isMultilineNode(f.arena, rhsID) && len(leadDocs) == 0 {
			return f.group(apDoc)
		}
		return apDoc

	default:
		return f.text(s.String(token.StringID(n.Data)))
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
		docs:     docArena{pooled: true},
	}
	defer f.docs.release()
	var out strings.Builder
	out.Grow(len(src) + len(src)/8 + 32)
	wroteAny := false
	writeLine := func(s string) {
		if wroteAny {
			out.WriteByte('\n')
		}
		out.WriteString(s)
		wroteAny = true
	}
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
				writeLine(f.comments[f.next].text)
				f.next++
			}
		}
		doc := f.formatDoc(id, i == 0)
		if wroteAny {
			out.WriteByte('\n')
		}
		hasNewline := stdlib.PrettyTo(&out, maxWidth, doc)
		wroteAny = true
		f.docs.reset()
		if hasTok && !hasNewline {
			if f.next < len(f.comments) {
				c := f.comments[f.next]
				if c.isTrailing && c.line == int(tk.Line) && (nextOff < 0 || c.offset < nextOff) {
					out.WriteByte(' ')
					out.WriteString(c.text)
					f.next++
				}
			}
		}
	}
	for f.next < len(f.comments) {
		writeLine(f.comments[f.next].text)
		f.next++
	}
	out.WriteByte('\n')
	return out.String(), nil
}

func dText(s string) *stdlib.Doc {
	if d := singletonTextDoc(s); d != nil {
		return d
	}
	return &stdlib.Doc{Kind: stdlib.DocText, Text: s}
}

func dLine() *stdlib.Doc {
	return docLineSingleton
}

func dHardLine() *stdlib.Doc {
	return docHardLineSingleton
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
		return docNilSingleton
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
		ast.KindTryWith, ast.KindTryFinally, ast.KindRaise, ast.KindLazy, ast.KindMutate, ast.KindRange,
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
