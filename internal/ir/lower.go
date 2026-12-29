package ir

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"

	"fml/internal/ast"
	"fml/internal/token"
	"fml/internal/types"
)

const (
	symFlagInt      uint8 = 1 << 0
	symFlagLocalVal uint8 = 1 << 1
)

type intSymUndo struct {
	sym  token.StringID
	prev uint8
}

// Lowerer translates a typed ast.Arena into a flat 10-opcode ir.Program.
// It lowers pipelines into direct calls, composition into lambdas, and nested
// `let` bindings into linear sequences. It also erases units of measure.
type Lowerer struct {
	AST                 *ast.Arena
	Types               *types.TypeArena
	Prog                *Program
	DUConstructors      map[token.StringID]bool // true if constructor takes a payload
	ActivePatFns        map[token.StringID]token.StringID
	PartialActivePats   map[token.StringID]token.StringID
	ActivePatParamArity map[token.StringID]int
	ModuleExports       map[token.StringID][]token.StringID
	FunctorExports      map[token.StringID][]token.StringID
	Signatures          map[token.StringID]map[token.StringID]bool
	symFlags            map[token.StringID]uint8
	staticClassSyms     map[token.StringID]bool
	intTrail            []intSymUndo
	BaseDir             string
	tempCounter         int
	inSeqGen            bool
	activeCompBuilder   token.StringID
}

// Lower lowers the AST rooted at root into a flat ir.Program.
func Lower(astArena *ast.Arena, typeArena *types.TypeArena, root ast.NodeID) *Program {
	return LowerInDir(astArena, typeArena, root, "")
}

// LowerInDir lowers the AST rooted at root with baseDir for relative type provider schemas.
func LowerInDir(astArena *ast.Arena, typeArena *types.TypeArena, root ast.NodeID, baseDir string) *Program {
	return LowerFrom(astArena, typeArena, root, baseDir, 0)
}

// LowerFrom lowers the AST rooted at root, populating compile-time tables from
// the first execFrom top-level statements while setting Program.Root to execute
// only statements from execFrom onward (used by stateful incremental REPL).
func LowerFrom(astArena *ast.Arena, typeArena *types.TypeArena, root ast.NodeID, baseDir string, execFrom int) *Program {
	if typeArena != nil {
		typeArena.EraseMeasures()
	}
	prog := NewProgram(len(astArena.Nodes)*2+32, astArena.Strings)
	l := &Lowerer{
		AST:                 astArena,
		Types:               typeArena,
		Prog:                prog,
		DUConstructors:      make(map[token.StringID]bool),
		ActivePatFns:        make(map[token.StringID]token.StringID),
		PartialActivePats:   make(map[token.StringID]token.StringID),
		ActivePatParamArity: make(map[token.StringID]int),
		ModuleExports:       make(map[token.StringID][]token.StringID),
		FunctorExports:      make(map[token.StringID][]token.StringID),
		Signatures:          make(map[token.StringID]map[token.StringID]bool),
		symFlags:            make(map[token.StringID]uint8),
		BaseDir:             baseDir,
	}
	l.registerBuiltinDUs()
	if execFrom > 0 && root != ast.NoNode && astArena.Get(root).Kind == ast.KindProgram {
		n := *astArena.Get(root)
		children := astArena.ExtraSlice(n.Left, n.Right)
		if execFrom > len(children) {
			execFrom = len(children)
		}
		for _, ch := range children[:execFrom] {
			_ = l.lowerNode(ast.NodeID(ch), false)
		}
		prog.Root = l.lowerBlockSlice(children[execFrom:], false)
	} else {
		prog.Root = l.lowerNode(root, false)
	}
	ConvertClosures(prog)
	return prog
}

func (l *Lowerer) registerBuiltinDUs() {
	s := l.AST.Strings
	l.DUConstructors[s.InternString("QUnit")] = false
	l.DUConstructors[s.InternString("QInt")] = true
	l.DUConstructors[s.InternString("QFloat")] = true
	l.DUConstructors[s.InternString("QBool")] = true
	l.DUConstructors[s.InternString("QString")] = true
	l.DUConstructors[s.InternString("QVar")] = true
	l.DUConstructors[s.InternString("QInfix")] = true
	l.DUConstructors[s.InternString("QApp")] = true
	l.DUConstructors[s.InternString("QLambda")] = true
	l.DUConstructors[s.InternString("QLet")] = true
	l.DUConstructors[s.InternString("Failure")] = true
	l.DUConstructors[s.InternString("Some")] = true
	l.DUConstructors[s.InternString("None")] = false
	l.DUConstructors[s.InternString("Ok")] = true
	l.DUConstructors[s.InternString("Error")] = true
	l.DUConstructors[s.InternString("MatchFailureException")] = true
}

func (l *Lowerer) freshTemp(prefix string) token.StringID {
	l.tempCounter++
	var stackBuf [64]byte
	b := append(stackBuf[:0], '_', '_')
	b = append(b, prefix...)
	b = append(b, '_')
	b = strconv.AppendInt(b, int64(l.tempCounter), 10)
	return l.AST.Strings.Intern(b)
}

func (l *Lowerer) internQual(recvSym, fieldSym token.StringID) token.StringID {
	var stackBuf [128]byte
	b := append(stackBuf[:0], l.AST.Strings.Bytes(recvSym)...)
	b = append(b, '.')
	b = append(b, l.AST.Strings.Bytes(fieldSym)...)
	return l.AST.Strings.Intern(b)
}

func (l *Lowerer) internQualStr(recvSym token.StringID, field string) token.StringID {
	var stackBuf [128]byte
	b := append(stackBuf[:0], l.AST.Strings.Bytes(recvSym)...)
	b = append(b, '.')
	b = append(b, field...)
	return l.AST.Strings.Intern(b)
}

func (l *Lowerer) pushIntSym(sym token.StringID, isInt bool) {
	if sym == token.NoString {
		return
	}
	if l.symFlags == nil {
		l.symFlags = make(map[token.StringID]uint8)
	}
	next := symFlagLocalVal
	if isInt {
		next |= symFlagInt
	}
	prev := l.symFlags[sym]
	if prev == next {
		return
	}
	l.intTrail = append(l.intTrail, intSymUndo{sym: sym, prev: prev})
	l.symFlags[sym] = next
}

func (l *Lowerer) unwindIntSyms(mark int) {
	for i := len(l.intTrail) - 1; i >= mark; i-- {
		u := l.intTrail[i]
		if u.prev != 0 {
			l.symFlags[u.sym] = u.prev
		} else {
			delete(l.symFlags, u.sym)
		}
	}
	l.intTrail = l.intTrail[:mark]
}

func (l *Lowerer) isLocalNonStaticVar(sym token.StringID) bool {
	if sym == token.NoString || l.symFlags == nil {
		return false
	}
	if l.symFlags[sym]&symFlagLocalVal == 0 {
		return false
	}
	return l.staticClassSyms == nil || !l.staticClassSyms[sym]
}

func (l *Lowerer) isIntTypeAST(tyID ast.NodeID) bool {
	if tyID == ast.NoNode || l.AST == nil || int(tyID) >= len(l.AST.Nodes) {
		return false
	}
	tn := l.AST.Get(tyID)
	if tn.Kind == ast.KindTypeIdent {
		return l.AST.Strings.String(token.StringID(tn.Data)) == "int"
	}
	return false
}

func (l *Lowerer) isKnownIntAST(id ast.NodeID) bool {
	if id == ast.NoNode || l.AST == nil || int(id) >= len(l.AST.Nodes) {
		return false
	}
	n := l.AST.Get(id)
	if n.Kind == ast.KindTypeAnnot {
		return l.isIntTypeAST(ast.NodeID(n.Right))
	}
	return false
}

func (l *Lowerer) isKnownIntInstr(id InstrID) bool {
	if id == NoInstr || int(id) >= len(l.Prog.Instrs) {
		return false
	}
	ins := l.Prog.Instrs[id]
	if isProvenIntInstr(ins) {
		return true
	}
	if ins.Kind == IRVar {
		return l.symFlags[token.StringID(ins.Data)]&symFlagInt != 0
	}
	return false
}

func (l *Lowerer) lowerNode(id ast.NodeID, tailPos bool) InstrID {
	if id == ast.NoNode {
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
	n := *l.AST.Get(id)

	switch n.Kind {
	case ast.KindProgram, ast.KindBlock:
		children := l.AST.ExtraSlice(n.Left, n.Right)
		return l.lowerBlockSlice(children, tailPos)

	case ast.KindUnit:
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	case ast.KindBool:
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: n.Data})
	case ast.KindInt:
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: n.Data})
	case ast.KindFloat:
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstFloat, Data: n.Data})
	case ast.KindString:
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: n.Data})
	case ast.KindInterpolatedString:
		return l.lowerInterpolatedString(n)
	case ast.KindInterpHole:
		return l.lowerNode(ast.NodeID(n.Left), false)

	case ast.KindIdent:
		name := token.StringID(n.Data)
		if hasPayload, isDU := l.DUConstructors[name]; isDU {
			if !hasPayload {
				return l.Prog.Emit(IRInstr{
					Kind:  IRAlloc,
					SubOp: AllocADT,
					Arg0:  uint32(NoInstr),
					Data:  uint64(name),
				})
			}
			paramSym := l.freshTemp("ctor_arg")
			paramVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(paramSym)})
			allocID := l.Prog.Emit(IRInstr{
				Kind:  IRAlloc,
				SubOp: AllocADT,
				Arg0:  uint32(paramVar),
				Data:  uint64(name),
			})
			return l.Prog.Emit(IRInstr{
				Kind: IRFn,
				Arg0: uint32(allocID),
				Arg1: uint32(NoInstr),
				Data: uint64(paramSym),
			})
		}
		return l.Prog.Emit(IRInstr{Kind: IRVar, Data: n.Data})

	case ast.KindMeasure:
		if n.Left == 0 {
			return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
		}
		// Erase unit-of-measure wrapper and lower underlying literal directly
		return l.lowerNode(ast.NodeID(n.Left), tailPos)

	case ast.KindTypeAnnot, ast.KindAttr:
		if n.Left != 0 {
			return l.lowerNode(ast.NodeID(n.Left), tailPos)
		}
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})

	case ast.KindQuote:
		return l.lowerQuote(ast.NodeID(n.Left))

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		return l.lowerLet(n, tailPos)

	case ast.KindMutate:
		lhsAst := l.AST.Get(ast.NodeID(n.Left))
		if lhsAst.Kind == ast.KindFieldAccess {
			recvID := l.lowerNode(ast.NodeID(lhsAst.Left), false)
			valID := l.lowerNode(ast.NodeID(n.Right), false)
			return l.Prog.Emit(IRInstr{
				Kind:  IRStore,
				SubOp: StoreRecordField,
				Arg0:  uint32(recvID),
				Arg1:  uint32(valID),
				Data:  lhsAst.Data,
			})
		}
		valID := l.lowerNode(ast.NodeID(n.Right), false)
		return l.Prog.Emit(IRInstr{
			Kind:  IRStore,
			SubOp: StoreVar,
			Arg0:  uint32(NoInstr),
			Arg1:  uint32(valID),
			Data:  n.Data,
		})

	case ast.KindLambda:
		paramName := token.StringID(n.Data)
		intMark := len(l.intTrail)
		paramIsInt := false
		if n.Left != 0 {
			paramNode := l.AST.Get(ast.NodeID(n.Left))
			if paramNode.Kind == ast.KindTypeAnnot && paramNode.Op != uint16(token.TokenQMark) {
				paramIsInt = l.isIntTypeAST(ast.NodeID(paramNode.Right))
			}
		}
		l.pushIntSym(paramName, paramIsInt)
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		bodyID := l.lowerNode(ast.NodeID(n.Right), true)
		l.inSeqGen = prevSeq
		l.unwindIntSyms(intMark)
		return l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(bodyID),
			Arg1: uint32(NoInstr),
			Data: uint64(paramName),
		})

	case ast.KindApply:
		// Check if applying a DU or Active Pattern constructor with payload: `Circle 5.0` or `Even (n / 2)`
		fnAst := l.AST.Get(ast.NodeID(n.Left))
		if fnAst.Kind == ast.KindIdent {
			cName := token.StringID(fnAst.Data)
			if hasPayload, isDU := l.DUConstructors[cName]; isDU && (hasPayload || l.ActivePatFns[cName] != 0) {
				argID := l.lowerNode(ast.NodeID(n.Right), false)
				return l.Prog.Emit(IRInstr{
					Kind:  IRAlloc,
					SubOp: AllocADT,
					Arg0:  uint32(argID),
					Data:  uint64(cName),
				})
			}
		}
		fnID := l.lowerNode(ast.NodeID(n.Left), false)
		argID := l.lowerCallArg(id, ast.NodeID(n.Right))
		var flags uint8
		if tailPos {
			flags |= IRFlagTailCall
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: flags,
			Arg0:  uint32(fnID),
			Arg1:  uint32(argID),
		})

	case ast.KindPipeRight:
		// Desugar `x |> f` into `f x`
		argID := l.lowerCallArg(id, ast.NodeID(n.Left))
		fnID := l.lowerNode(ast.NodeID(n.Right), false)
		var flags uint8
		if tailPos {
			flags |= IRFlagTailCall
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: flags,
			Arg0:  uint32(fnID),
			Arg1:  uint32(argID),
		})

	case ast.KindPipeLeft:
		// Desugar `f <| x` into `f x`
		fnID := l.lowerNode(ast.NodeID(n.Left), false)
		argID := l.lowerCallArg(id, ast.NodeID(n.Right))
		var flags uint8
		if tailPos {
			flags |= IRFlagTailCall
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: flags,
			Arg0:  uint32(fnID),
			Arg1:  uint32(argID),
		})

	case ast.KindCompose:
		// Desugar `f >> g` strictly (CBV): bind `f` and `g` outside the returned IRFn
		// so side-effecting function expressions evaluate once at composition time.
		fID := l.lowerNode(ast.NodeID(n.Left), false)
		gID := l.lowerNode(ast.NodeID(n.Right), false)
		fSym := l.freshTemp("comp_f")
		gSym := l.freshTemp("comp_g")
		paramSym := l.freshTemp("comp")
		fRef := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(fSym)})
		gRef := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(gSym)})
		varRef := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(paramSym)})
		var innerApp, outerApp InstrID
		if n.Flags&ast.FlagBackward != 0 {
			innerApp = l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(gRef), Arg1: uint32(varRef)})
			outerApp = l.Prog.Emit(IRInstr{Kind: IRApp, Flags: IRFlagTailCall, Arg0: uint32(fRef), Arg1: uint32(innerApp)})
		} else {
			innerApp = l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(fRef), Arg1: uint32(varRef)})
			outerApp = l.Prog.Emit(IRInstr{Kind: IRApp, Flags: IRFlagTailCall, Arg0: uint32(gRef), Arg1: uint32(innerApp)})
		}
		fnID := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(outerApp),
			Arg1: uint32(NoInstr),
			Data: uint64(paramSym),
		})
		letG := l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(gID),
			Arg1: uint32(fnID),
			Data: uint64(gSym),
		})
		return l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(fID),
			Arg1: uint32(letG),
			Data: uint64(fSym),
		})

	case ast.KindInfix:
		return l.lowerInfix(n, tailPos)

	case ast.KindPrefix:
		opID := l.lowerNode(ast.NodeID(n.Left), false)
		sub := PrimNeg
		var flags uint8
		if token.TokenKind(n.Op) == token.TokenNot {
			sub = PrimNot
		} else if l.isKnownIntInstr(opID) || l.isKnownIntAST(ast.NodeID(n.Left)) {
			flags |= IRFlagIntOp
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			Flags: flags,
			SubOp: sub,
			Arg0:  uint32(opID),
			Arg1:  uint32(NoInstr),
		})

	case ast.KindTuple, ast.KindList, ast.KindArray:
		children := l.AST.ExtraSlice(n.Left, n.Right)
		if (n.Kind == ast.KindList || n.Kind == ast.KindArray) && len(children) == 1 {
			childID := ast.NodeID(children[0])
			if rn := l.AST.Get(childID); rn.Kind == ast.KindRange {
				if n.Kind == ast.KindList {
					return l.lowerNode(childID, tailPos)
				}
				sID := l.lowerNode(ast.NodeID(rn.Left), false)
				var stepID InstrID
				if rn.Data != 0 {
					stepID = l.lowerNode(ast.NodeID(rn.Data), false)
				} else if rn.Flags != 0 {
					negOne := int64(-1)
					stepID = l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(negOne)})
				} else {
					stepID = l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
				}
				eID := l.lowerNode(ast.NodeID(rn.Right), false)
				return l.emitQualifiedApp3("Array.rangeStep", sID, stepID, eID)
			}
		}
		elemIDs := make([]InstrID, len(children))
		for i, ch := range children {
			elemIDs[i] = l.lowerNode(ast.NodeID(ch), false)
		}
		start, count := l.Prog.AddExtra(elemIDs)
		allocKind := AllocTuple
		if n.Kind == ast.KindList {
			allocKind = AllocList
		} else if n.Kind == ast.KindArray {
			allocKind = AllocArray
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: allocKind,
			Arg0:  start,
			Arg1:  count,
		})

	case ast.KindRange:
		sID := l.lowerNode(ast.NodeID(n.Left), false)
		if n.Data != 0 {
			stepID := l.lowerNode(ast.NodeID(n.Data), false)
			eID := l.lowerNode(ast.NodeID(n.Right), false)
			return l.emitQualifiedApp3("List.rangeStep", sID, stepID, eID)
		}
		eID := l.lowerNode(ast.NodeID(n.Right), false)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			Flags: n.Flags,
			SubOp: PrimRange,
			Arg0:  uint32(sID),
			Arg1:  uint32(eID),
		})

	case ast.KindSlice:
		targetID := l.lowerNode(ast.NodeID(n.Left), false)
		var hasStartData, hasEndData uint64
		var startID, endID InstrID
		if n.Right != 0 {
			hasStartData = 1
			startID = l.lowerNode(ast.NodeID(n.Right), false)
		} else {
			startID = l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
		}
		if n.Data != 0 {
			hasEndData = 1
			endID = l.lowerNode(ast.NodeID(n.Data), false)
		} else {
			endID = l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
		}
		hasStartID := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: hasStartData})
		hasEndID := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: hasEndData})
		sym := l.AST.Strings.InternString("__slice")
		fn := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(sym)})
		app1 := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(fn), Arg1: uint32(hasStartID)})
		app2 := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app1), Arg1: uint32(startID)})
		app3 := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app2), Arg1: uint32(hasEndID)})
		app4 := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app3), Arg1: uint32(endID)})
		return l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app4), Arg1: uint32(targetID)})

	case ast.KindOption:
		var tag token.StringID
		var payload InstrID = NoInstr
		if n.Data == 1 {
			tag = l.AST.Strings.InternString("Some")
			payload = l.lowerNode(ast.NodeID(n.Left), false)
		} else {
			tag = l.AST.Strings.InternString("None")
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(payload),
			Data:  uint64(tag),
		})

	case ast.KindResult:
		var tag token.StringID
		if n.Data == 1 {
			tag = l.AST.Strings.InternString("Ok")
		} else {
			tag = l.AST.Strings.InternString("Error")
		}
		payload := l.lowerNode(ast.NodeID(n.Left), false)
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(payload),
			Data:  uint64(tag),
		})

	case ast.KindRecordLit:
		var flags uint8
		var aux uint32
		if n.Data != 0 {
			baseID := l.lowerNode(ast.NodeID(n.Data), false)
			flags = 1
			aux = uint32(baseID)
		}
		fields := l.AST.ExtraSlice(n.Left, n.Right)
		var kvPairs []InstrID
		for _, fID := range fields {
			fn := l.AST.Get(ast.NodeID(fID))
			valID := l.lowerNode(ast.NodeID(fn.Left), false)
			kvPairs = append(kvPairs, InstrID(fn.Data), valID)
		}
		start, count := l.Prog.AddExtra(kvPairs)
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocRecord,
			Flags: flags,
			Arg0:  start,
			Arg1:  count,
			Aux:   aux,
		})

	case ast.KindFieldAccess:
		if extFnSym, isExt := l.Types.GetExtMethodCall(id); isExt {
			recvID := l.lowerNode(ast.NodeID(n.Left), false)
			fnVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(extFnSym)})
			var flags uint8
			if tailPos {
				flags |= IRFlagTailCall
			}
			return l.Prog.Emit(IRInstr{
				Kind:  IRApp,
				Flags: flags,
				Arg0:  uint32(fnVar),
				Arg1:  uint32(recvID),
			})
		}
		recvID := l.lowerNode(ast.NodeID(n.Left), false)
		// Also support qualified identifier lookup `Module.member` if receiver is IRVar
		// and not known to be a local non-static variable (e.g. local record/class value).
		if l.Prog.Instrs[recvID].Kind == IRVar {
			recvSym := token.StringID(l.Prog.Instrs[recvID].Data)
			if !l.isLocalNonStaticVar(recvSym) {
				qualSym := l.internQual(recvSym, token.StringID(n.Data))
				return l.Prog.Emit(IRInstr{
					Kind:  IRLoad,
					SubOp: LoadRecordField,
					Arg0:  uint32(recvID),
					Aux:   uint32(qualSym),
					Data:  n.Data,
				})
			}
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadRecordField,
			Arg0:  uint32(recvID),
			Data:  n.Data,
		})

	case ast.KindDUType:
		cases := l.AST.ExtraSlice(n.Left, n.Right)
		for _, cID := range cases {
			cn := l.AST.Get(ast.NodeID(cID))
			cName := token.StringID(cn.Data)
			l.DUConstructors[cName] = cn.Left != 0
		}
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})

	case ast.KindActivePattern:
		items := l.AST.ExtraSlice(n.Left, n.Right)
		if len(items) == 0 {
			return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
		}
		fnAstID := ast.NodeID(items[len(items)-1])
		lambdaCount := 0
		for cur := fnAstID; cur != ast.NoNode && l.AST.Get(cur).Kind == ast.KindLambda; cur = ast.NodeID(l.AST.Get(cur).Right) {
			lambdaCount++
		}
		paramArity := 0
		if lambdaCount > 1 {
			paramArity = lambdaCount - 1
		}
		fnSym := l.freshTemp("active_pat")
		for i := 0; i < len(items)-1; i++ {
			tn := l.AST.Get(ast.NodeID(items[i]))
			tName := token.StringID(tn.Data)
			l.DUConstructors[tName] = false
			l.ActivePatParamArity[tName] = paramArity
			if n.Flags&ast.FlagPartialPat != 0 {
				l.PartialActivePats[tName] = fnSym
			} else {
				l.ActivePatFns[tName] = fnSym
			}
		}
		fnInstr := l.lowerNode(fnAstID, false)
		return l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(fnInstr),
			Arg1: uint32(NoInstr),
			Data: uint64(fnSym),
		})

	case ast.KindMatch:
		return l.compileMatch(n, tailPos)

	case ast.KindIf:
		// Lower `if cond then t else f` into IRSwitch on boolean tag 1
		condID := l.lowerNode(ast.NodeID(n.Left), false)
		thenID := l.lowerNode(ast.NodeID(n.Right), tailPos)
		var elseID InstrID
		if n.Data != 0 {
			elseID = l.lowerNode(ast.NodeID(n.Data), tailPos)
		} else {
			elseID = l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
		}
		start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: thenID}})
		return l.Prog.Emit(IRInstr{
			Kind: IRSwitch,
			Arg0: uint32(condID),
			Arg1: start,
			Aux:  uint32(elseID),
			Data: uint64(count),
		})

	case ast.KindWhile:
		condID := l.lowerNode(ast.NodeID(n.Left), false)
		bodyID := l.lowerNode(ast.NodeID(n.Right), false)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimWhile,
			Arg0:  uint32(condID),
			Arg1:  uint32(bodyID),
		})

	case ast.KindForIn:
		collID := l.lowerNode(ast.NodeID(n.Left), false)
		intMark := len(l.intTrail)
		l.pushIntSym(token.StringID(n.Data), false)
		bodyID := l.lowerNode(ast.NodeID(n.Right), false)
		l.unwindIntSyms(intMark)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimForIn,
			Arg0:  uint32(collID),
			Arg1:  uint32(bodyID),
			Data:  n.Data,
		})

	case ast.KindForTo:
		rangeID := l.lowerNode(ast.NodeID(n.Left), false)
		intMark := len(l.intTrail)
		l.pushIntSym(token.StringID(n.Data), true)
		bodyID := l.lowerNode(ast.NodeID(n.Right), false)
		l.unwindIntSyms(intMark)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			Flags: n.Flags,
			SubOp: PrimForTo,
			Arg0:  uint32(rangeID),
			Arg1:  uint32(bodyID),
			Data:  n.Data,
		})

	case ast.KindTryFinally:
		bodyID := l.lowerNode(ast.NodeID(n.Left), false)
		cleanupID := l.lowerNode(ast.NodeID(n.Right), false)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimTryFinally,
			Arg0:  uint32(bodyID),
			Arg1:  uint32(cleanupID),
		})

	case ast.KindExceptionDecl:
		exnName := token.StringID(n.Data)
		l.DUConstructors[exnName] = n.Left != 0
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})

	case ast.KindTryWith:
		bodyID := l.lowerNode(ast.NodeID(n.Left), false)
		exnSym := l.freshTemp("exn")
		exnVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(exnSym)})
		reraiseID := l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimRaise,
			Arg0:  uint32(exnVar),
		})
		armsBlock := l.AST.Get(ast.NodeID(n.Right))
		arms := l.AST.ExtraSlice(armsBlock.Left, armsBlock.Right)
		var handlerID InstrID
		if len(arms) > 0 {
			handlerID = l.buildDecisionTreeWithFallback(arms, exnVar, exnVar, tailPos, reraiseID, n.TokenIdx)
		} else {
			handlerID = reraiseID
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimTryWith,
			Arg0:  uint32(bodyID),
			Arg1:  uint32(handlerID),
			Data:  uint64(exnSym),
		})

	case ast.KindRaise:
		argID := l.lowerNode(ast.NodeID(n.Left), false)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimRaise,
			Arg0:  uint32(argID),
		})

	case ast.KindLazy:
		bodyID := l.lowerNode(ast.NodeID(n.Left), false)
		param := l.freshTemp("lazy_thunk")
		thunk := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(bodyID),
			Arg1: uint32(NoInstr),
			Data: uint64(param),
		})
		sym := l.AST.Strings.InternString("Lazy.create")
		fn := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(sym)})
		return l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(fn), Arg1: uint32(thunk)})

	case ast.KindSeq:
		bodyAstID := ast.NodeID(n.Left)
		if l.containsSeqYield(bodyAstID) {
			return l.lowerSeqDelay(l.lowerSeqNode(bodyAstID))
		}
		bodyID := l.lowerNode(bodyAstID, false)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimSeqGen,
			Arg0:  uint32(bodyID),
		})

	case ast.KindCompExpr:
		return l.lowerCompExpr(n, tailPos)

	case ast.KindBindBang:
		// Desugar standalone/async `let! x = rhs`, `do! rhs`, `use! x = rhs` into IRLet
		valID := l.lowerNode(ast.NodeID(n.Left), false)
		var bodyID InstrID = NoInstr
		if n.Right != 0 {
			bodyID = l.lowerNode(ast.NodeID(n.Right), tailPos)
		}
		var flags uint8
		if n.Flags&ast.FlagUse != 0 {
			flags |= IRFlagDispose
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRLet,
			Flags: flags,
			Arg0:  uint32(valID),
			Arg1:  uint32(bodyID),
			Data:  n.Data,
		})

	case ast.KindReturn:
		return l.lowerNode(ast.NodeID(n.Left), tailPos)

	case ast.KindSig:
		if n.Data != 0 {
			l.Signatures[token.StringID(n.Data)] = l.extractSigValSet(n)
		}
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})

	case ast.KindModule, ast.KindFunctor:
		return l.lowerModuleOrFunctor(n)

	case ast.KindOpen:
		return l.lowerOpen(n)

	case ast.KindTypeProvider:
		return l.lowerTypeProvider(n)

	case ast.KindClass:
		return l.lowerClass(n)

	case ast.KindObjExpr:
		return l.lowerObjExpr(n)

	case ast.KindTypeExt:
		return l.lowerTypeExt(n)

	case ast.KindNamespace, ast.KindInterface:
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})

	default:
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
}

func (l *Lowerer) lowerCallArg(callID ast.NodeID, argNodeID ast.NodeID) InstrID {
	switch l.Types.GetOptionalCall(callID) {
	case types.OptCallDefaultNone:
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(NoInstr),
			Data:  uint64(l.AST.Strings.InternString("None")),
		})
	case types.OptCallWrapSome:
		val := l.lowerNode(argNodeID, false)
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(val),
			Data:  uint64(l.AST.Strings.InternString("Some")),
		})
	default:
		return l.lowerNode(argNodeID, false)
	}
}

func (l *Lowerer) containsSeqYield(id ast.NodeID) bool {
	if id == ast.NoNode {
		return false
	}
	n := l.AST.Get(id)
	switch n.Kind {
	case ast.KindReturn:
		op := token.TokenKind(n.Op)
		return op == token.TokenYield || op == token.TokenYieldBang
	case ast.KindBlock:
		for _, ch := range l.AST.ExtraSlice(n.Left, n.Right) {
			if l.containsSeqYield(ast.NodeID(ch)) {
				return true
			}
		}
		return false
	case ast.KindForIn, ast.KindForTo, ast.KindWhile:
		return l.containsSeqYield(ast.NodeID(n.Right))
	case ast.KindIf:
		return l.containsSeqYield(ast.NodeID(n.Right)) || l.containsSeqYield(ast.NodeID(n.Data))
	case ast.KindMatch:
		armsNode := l.AST.Get(ast.NodeID(n.Right))
		if armsNode.Kind == ast.KindBlock {
			for _, armID := range l.AST.ExtraSlice(armsNode.Left, armsNode.Right) {
				arm := l.AST.Get(ast.NodeID(armID))
				if l.containsSeqYield(ast.NodeID(arm.Right)) {
					return true
				}
			}
		}
		return false
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			extra := l.AST.ExtraSlice(n.Left, 3)
			return l.containsSeqYield(ast.NodeID(extra[2]))
		}
		return l.containsSeqYield(ast.NodeID(n.Right))
	case ast.KindBindBang:
		return l.containsSeqYield(ast.NodeID(n.Right))
	case ast.KindTryFinally:
		return l.containsSeqYield(ast.NodeID(n.Left))
	case ast.KindTryWith:
		if l.containsSeqYield(ast.NodeID(n.Left)) {
			return true
		}
		armsNode := l.AST.Get(ast.NodeID(n.Right))
		if armsNode.Kind == ast.KindBlock {
			for _, armID := range l.AST.ExtraSlice(armsNode.Left, armsNode.Right) {
				arm := l.AST.Get(ast.NodeID(armID))
				if l.containsSeqYield(ast.NodeID(arm.Right)) {
					return true
				}
			}
		}
		return false
	default:
		return false
	}
}

func (l *Lowerer) emitSeqHelper(name string) InstrID {
	sym := l.AST.Strings.InternString("Seq." + name)
	return l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(sym)})
}

func (l *Lowerer) emitSeqApp1(name string, arg0 InstrID) InstrID {
	fn := l.emitSeqHelper(name)
	return l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(fn), Arg1: uint32(arg0)})
}

func (l *Lowerer) emitSeqApp2(name string, arg0, arg1 InstrID) InstrID {
	app1 := l.emitSeqApp1(name, arg0)
	return l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app1), Arg1: uint32(arg1)})
}

func (l *Lowerer) emitQualifiedApp3(qualName string, arg0, arg1, arg2 InstrID) InstrID {
	sym := l.AST.Strings.InternString(qualName)
	fn := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(sym)})
	app1 := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(fn), Arg1: uint32(arg0)})
	app2 := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app1), Arg1: uint32(arg1)})
	return l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app2), Arg1: uint32(arg2)})
}

func (l *Lowerer) lowerSeqDelay(bodyInstr InstrID) InstrID {
	param := l.freshTemp("seq_delay")
	thunk := l.Prog.Emit(IRInstr{
		Kind: IRFn,
		Arg0: uint32(bodyInstr),
		Arg1: uint32(NoInstr),
		Data: uint64(param),
	})
	return l.emitSeqApp1("delay", thunk)
}

func (l *Lowerer) lowerSeqStmts(stmts []uint32) InstrID {
	if len(stmts) == 0 {
		return l.emitSeqHelper("empty")
	}
	firstID := ast.NodeID(stmts[0])
	firstNode := *l.AST.Get(firstID)
	rest := stmts[1:]
	if !l.containsSeqYield(firstID) {
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		firstInstr := l.lowerNode(firstID, false)
		l.inSeqGen = prevSeq
		var restInstr InstrID
		if len(rest) == 0 {
			restInstr = l.emitSeqHelper("empty")
		} else {
			restInstr = l.lowerSeqStmts(rest)
		}
		restInstr = l.wrapUseDispose(firstNode, firstInstr, restInstr)
		start, count := l.Prog.AddExtra([]InstrID{firstInstr, restInstr})
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimSeqBlock,
			Arg0:  start,
			Arg1:  count,
		})
	}
	firstSeq := l.lowerSeqNode(firstID)
	if len(rest) == 0 {
		return firstSeq
	}
	restSeq := l.lowerSeqDelay(l.lowerSeqStmts(rest))
	return l.emitSeqApp2("append", firstSeq, restSeq)
}

func (l *Lowerer) lowerSeqNode(id ast.NodeID) InstrID {
	if id == ast.NoNode {
		return l.emitSeqHelper("empty")
	}
	n := *l.AST.Get(id)
	switch n.Kind {
	case ast.KindBlock:
		orig := l.AST.ExtraSlice(n.Left, n.Right)
		stmts := make([]uint32, len(orig))
		copy(stmts, orig)
		return l.lowerSeqStmts(stmts)

	case ast.KindReturn:
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		valID := l.lowerNode(ast.NodeID(n.Left), false)
		l.inSeqGen = prevSeq
		if token.TokenKind(n.Op) == token.TokenYieldBang {
			return l.emitSeqApp1("ofSeq", valID)
		}
		return l.emitSeqApp1("singleton", valID)

	case ast.KindIf:
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		condID := l.lowerNode(ast.NodeID(n.Left), false)
		l.inSeqGen = prevSeq
		thenSeq := l.lowerSeqNode(ast.NodeID(n.Right))
		var elseSeq InstrID
		if n.Data != 0 {
			elseSeq = l.lowerSeqNode(ast.NodeID(n.Data))
		} else {
			elseSeq = l.emitSeqHelper("empty")
		}
		start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: thenSeq}})
		return l.Prog.Emit(IRInstr{
			Kind: IRSwitch,
			Arg0: uint32(condID),
			Arg1: start,
			Aux:  uint32(elseSeq),
			Data: uint64(count),
		})

	case ast.KindForIn:
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		collID := l.lowerNode(ast.NodeID(n.Left), false)
		l.inSeqGen = prevSeq
		bodySeq := l.lowerSeqNode(ast.NodeID(n.Right))
		fn := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(bodySeq),
			Arg1: uint32(NoInstr),
			Data: n.Data,
		})
		seqColl := l.emitSeqApp1("ofSeq", collID)
		return l.emitSeqApp2("collect", fn, seqColl)

	case ast.KindForTo:
		rangeNode := *l.AST.Get(ast.NodeID(n.Left))
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		startID := l.lowerNode(ast.NodeID(rangeNode.Left), false)
		endID := l.lowerNode(ast.NodeID(rangeNode.Right), false)
		l.inSeqGen = prevSeq
		stepVal := int64(1)
		if n.Flags&ast.FlagBackward != 0 {
			stepVal = -1
		}
		stepID := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(stepVal)})
		bodySeq := l.lowerSeqNode(ast.NodeID(n.Right))
		fn := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(bodySeq),
			Arg1: uint32(NoInstr),
			Data: n.Data,
		})
		app1 := l.emitSeqApp1("forTo", startID)
		app2 := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app1), Arg1: uint32(endID)})
		app3 := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app2), Arg1: uint32(stepID)})
		return l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app3), Arg1: uint32(fn)})

	case ast.KindWhile:
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		condID := l.lowerNode(ast.NodeID(n.Left), false)
		l.inSeqGen = prevSeq
		condParam := l.freshTemp("wcond")
		condFn := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(condID),
			Arg1: uint32(NoInstr),
			Data: uint64(condParam),
		})
		bodySeq := l.lowerSeqNode(ast.NodeID(n.Right))
		bodyParam := l.freshTemp("wbody")
		bodyFn := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(bodySeq),
			Arg1: uint32(NoInstr),
			Data: uint64(bodyParam),
		})
		return l.emitSeqApp2("whileLoop", condFn, bodyFn)

	case ast.KindMatch:
		prevSeq := l.inSeqGen
		l.inSeqGen = true
		res := l.compileMatch(n, false)
		l.inSeqGen = prevSeq
		return res

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		prevSeq := l.inSeqGen
		l.inSeqGen = true
		res := l.lowerLet(n, false)
		l.inSeqGen = prevSeq
		return res

	case ast.KindBindBang:
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		valID := l.lowerNode(ast.NodeID(n.Left), false)
		l.inSeqGen = prevSeq
		var bodyID InstrID = NoInstr
		if n.Right != 0 {
			bodyID = l.lowerSeqNode(ast.NodeID(n.Right))
		}
		var flags uint8
		if n.Flags&ast.FlagUse != 0 {
			flags |= IRFlagDispose
		}
		return l.Prog.Emit(IRInstr{
			Kind:  IRLet,
			Flags: flags,
			Arg0:  uint32(valID),
			Arg1:  uint32(bodyID),
			Data:  n.Data,
		})

	default:
		prevSeq := l.inSeqGen
		l.inSeqGen = false
		valID := l.lowerNode(id, false)
		l.inSeqGen = prevSeq
		start, count := l.Prog.AddExtra([]InstrID{valID, l.emitSeqHelper("empty")})
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimSeqBlock,
			Arg0:  start,
			Arg1:  count,
		})
	}
}

func (l *Lowerer) lowerCompExpr(n ast.Node, tailPos bool) InstrID {
	builderSym := token.StringID(n.Data)
	if builderSym == token.NoString {
		return l.lowerNode(ast.NodeID(n.Left), tailPos)
	}
	bodyNode := *l.AST.Get(ast.NodeID(n.Left))
	var stmts []uint32
	var singleBuf [1]uint32
	if bodyNode.Kind == ast.KindBlock {
		stmts = l.AST.ExtraSlice(bodyNode.Left, bodyNode.Right)
	} else {
		singleBuf[0] = n.Left
		stmts = singleBuf[:]
	}
	builderBytes := l.AST.Strings.Bytes(builderSym)
	if string(builderBytes) == "async" || string(builderBytes) == "task" {
		bodyInstr := l.lowerCompStmts(builderSym, stmts, true)
		thunkSym := l.freshTemp("async_delay")
		thunkFn := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(bodyInstr),
			Arg1: uint32(NoInstr),
			Data: uint64(thunkSym),
		})
		delayFn := l.emitBuilderMethod(builderSym, "Delay")
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: tailFlags(tailPos),
			Arg0:  uint32(delayFn),
			Arg1:  uint32(thunkFn),
		})
	}
	return l.lowerCompStmts(builderSym, stmts, tailPos)
}

func (l *Lowerer) lowerCompBranch(builderSym token.StringID, nodeID ast.NodeID, tailPos bool) InstrID {
	if nodeID == ast.NoNode {
		zeroFn := l.emitBuilderMethod(builderSym, "Zero")
		unitArg := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: tailFlags(tailPos),
			Arg0:  uint32(zeroFn),
			Arg1:  uint32(unitArg),
		})
	}
	bn := *l.AST.Get(nodeID)
	if bn.Kind == ast.KindBlock {
		return l.lowerCompStmts(builderSym, l.AST.ExtraSlice(bn.Left, bn.Right), tailPos)
	}
	var singleBuf [1]uint32
	singleBuf[0] = uint32(nodeID)
	return l.lowerCompStmts(builderSym, singleBuf[:], tailPos)
}

func (l *Lowerer) lowerCompStmts(builderSym token.StringID, stmts []uint32, tailPos bool) InstrID {
	if len(stmts) == 0 {
		zeroFn := l.emitBuilderMethod(builderSym, "Zero")
		unitArg := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: tailFlags(tailPos),
			Arg0:  uint32(zeroFn),
			Arg1:  uint32(unitArg),
		})
	}
	// Reverse stmts onto a stack-backed worklist so KindBlock flattening and
	// KindBindBang continuations push to the top in O(1) instead of O(M^2) copies.
	var workBuf [16]uint32
	var work []uint32
	if len(stmts) <= len(workBuf) {
		work = workBuf[:len(stmts)]
	} else {
		work = make([]uint32, len(stmts))
	}
	for i := range stmts {
		work[len(stmts)-1-i] = stmts[i]
	}
	return l.lowerCompWork(builderSym, work, tailPos)
}

func (l *Lowerer) lowerCompWork(builderSym token.StringID, work []uint32, tailPos bool) InstrID {
	if len(work) == 0 {
		zeroFn := l.emitBuilderMethod(builderSym, "Zero")
		unitArg := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: tailFlags(tailPos),
			Arg0:  uint32(zeroFn),
			Arg1:  uint32(unitArg),
		})
	}

	firstID := ast.NodeID(work[len(work)-1])
	first := *l.AST.Get(firstID)
	rest := work[:len(work)-1]

	switch first.Kind {
	case ast.KindBlock:
		orig := l.AST.ExtraSlice(first.Left, first.Right)
		for i := len(orig) - 1; i >= 0; i-- {
			rest = append(rest, orig[i])
		}
		return l.lowerCompWork(builderSym, rest, tailPos)

	case ast.KindBindBang:
		if first.Right != 0 {
			rest = append(rest, first.Right)
		}
		rhsID := l.lowerNode(ast.NodeID(first.Left), false)
		paramSym := token.StringID(first.Data)
		if paramSym == token.NoString {
			paramSym = l.freshTemp("do_bang")
		}
		isUse := first.Flags&ast.FlagUse != 0
		contBody := l.lowerCompWork(builderSym, rest, !isUse)
		fnParam := paramSym
		if isUse {
			rawParam := l.freshTemp("use_bang")
			rawVar := l.Prog.Emit(IRInstr{
				Kind: IRVar,
				Data: uint64(rawParam),
			})
			contBody = l.Prog.Emit(IRInstr{
				Kind:  IRLet,
				Flags: IRFlagDispose,
				Arg0:  uint32(rawVar),
				Arg1:  uint32(contBody),
				Data:  uint64(paramSym),
			})
			fnParam = rawParam
		}
		contFn := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(contBody),
			Arg1: uint32(NoInstr),
			Data: uint64(fnParam),
		})
		bindFn := l.emitBuilderMethod(builderSym, "Bind")
		app1 := l.Prog.Emit(IRInstr{
			Kind: IRApp,
			Arg0: uint32(bindFn),
			Arg1: uint32(rhsID),
		})
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: tailFlags(tailPos),
			Arg0:  uint32(app1),
			Arg1:  uint32(contFn),
		})

	case ast.KindReturn:
		valID := l.lowerNode(ast.NodeID(first.Left), false)
		op := token.TokenKind(first.Op)
		method := "Return"
		switch op {
		case token.TokenYield:
			method = "Yield"
		case token.TokenYieldBang:
			method = "YieldFrom"
		default:
			if first.Flags&ast.FlagBang != 0 {
				method = "ReturnFrom"
			}
		}
		retFn := l.emitBuilderMethod(builderSym, method)
		firstCE := l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: tailFlags(len(rest) == 0 && tailPos),
			Arg0:  uint32(retFn),
			Arg1:  uint32(valID),
		})
		if len(rest) == 0 {
			return firstCE
		}
		restCE := l.lowerCompWork(builderSym, rest, false)
		combFn := l.emitBuilderMethod(builderSym, "Combine")
		app1 := l.Prog.Emit(IRInstr{
			Kind: IRApp,
			Arg0: uint32(combFn),
			Arg1: uint32(firstCE),
		})
		return l.Prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: tailFlags(tailPos),
			Arg0:  uint32(app1),
			Arg1:  uint32(restCE),
		})

	case ast.KindIf:
		condID := l.lowerNode(ast.NodeID(first.Left), false)
		branchTail := len(rest) == 0 && tailPos
		thenCE := l.lowerCompBranch(builderSym, ast.NodeID(first.Right), branchTail)
		var elseCE InstrID
		if first.Data != 0 {
			elseCE = l.lowerCompBranch(builderSym, ast.NodeID(first.Data), branchTail)
		} else {
			zeroFn := l.emitBuilderMethod(builderSym, "Zero")
			unitArg := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
			elseCE = l.Prog.Emit(IRInstr{
				Kind:  IRApp,
				Flags: tailFlags(branchTail),
				Arg0:  uint32(zeroFn),
				Arg1:  uint32(unitArg),
			})
		}
		start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: thenCE}})
		ifInstr := l.Prog.Emit(IRInstr{
			Kind: IRSwitch,
			Arg0: uint32(condID),
			Arg1: start,
			Aux:  uint32(elseCE),
			Data: uint64(count),
		})
		if len(rest) == 0 {
			return ifInstr
		}
		return l.bindCompSequenceWork(builderSym, ifInstr, rest, tailPos)

	case ast.KindMatch:
		prevBuilder := l.activeCompBuilder
		l.activeCompBuilder = builderSym
		matchInstr := l.compileMatch(first, len(rest) == 0 && tailPos)
		l.activeCompBuilder = prevBuilder
		if len(rest) == 0 {
			return matchInstr
		}
		return l.bindCompSequenceWork(builderSym, matchInstr, rest, tailPos)

	case ast.KindTryWith:
		bodyCE := l.lowerCompBranch(builderSym, ast.NodeID(first.Left), false)
		exnSym := l.freshTemp("exn")
		exnVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(exnSym)})
		reraiseID := l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimRaise,
			Arg0:  uint32(exnVar),
		})
		armsBlock := l.AST.Get(ast.NodeID(first.Right))
		arms := l.AST.ExtraSlice(armsBlock.Left, armsBlock.Right)
		var handlerID InstrID
		if len(arms) > 0 {
			prevBuilder := l.activeCompBuilder
			l.activeCompBuilder = builderSym
			handlerID = l.buildDecisionTreeWithFallback(arms, exnVar, exnVar, len(rest) == 0 && tailPos, reraiseID, first.TokenIdx)
			l.activeCompBuilder = prevBuilder
		} else {
			handlerID = reraiseID
		}
		tryInstr := l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimTryWith,
			Arg0:  uint32(bodyCE),
			Arg1:  uint32(handlerID),
			Data:  uint64(exnSym),
		})
		if len(rest) == 0 {
			return tryInstr
		}
		return l.bindCompSequenceWork(builderSym, tryInstr, rest, tailPos)

	case ast.KindTryFinally:
		bodyCE := l.lowerCompBranch(builderSym, ast.NodeID(first.Left), false)
		cleanupID := l.lowerNode(ast.NodeID(first.Right), false)
		tryInstr := l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimTryFinally,
			Arg0:  uint32(bodyCE),
			Arg1:  uint32(cleanupID),
		})
		if len(rest) == 0 {
			return tryInstr
		}
		return l.bindCompSequenceWork(builderSym, tryInstr, rest, tailPos)

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		prevBuilder := l.activeCompBuilder
		l.activeCompBuilder = builderSym
		letInstr := l.lowerLet(first, len(rest) == 0 && tailPos)
		l.activeCompBuilder = prevBuilder
		if len(rest) == 0 {
			return letInstr
		}
		isUse := l.isStatementUse(first)
		restInstr := l.lowerCompWork(builderSym, rest, tailPos && !isUse)
		restInstr = l.wrapUseDispose(first, letInstr, restInstr)
		start, count := l.Prog.AddExtra([]InstrID{letInstr, restInstr})
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimSeqBlock,
			Arg0:  start,
			Arg1:  count,
		})

	default:
		firstInstr := l.lowerNode(firstID, len(rest) == 0 && tailPos)
		if len(rest) == 0 {
			return firstInstr
		}
		restInstr := l.lowerCompWork(builderSym, rest, tailPos)
		start, count := l.Prog.AddExtra([]InstrID{firstInstr, restInstr})
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimSeqBlock,
			Arg0:  start,
			Arg1:  count,
		})
	}
}

func (l *Lowerer) bindCompSequenceWork(builderSym token.StringID, firstCE InstrID, rest []uint32, tailPos bool) InstrID {
	paramSym := l.freshTemp("ce_seq")
	contBody := l.lowerCompWork(builderSym, rest, true)
	contFn := l.Prog.Emit(IRInstr{
		Kind: IRFn,
		Arg0: uint32(contBody),
		Arg1: uint32(NoInstr),
		Data: uint64(paramSym),
	})
	bindFn := l.emitBuilderMethod(builderSym, "Bind")
	app1 := l.Prog.Emit(IRInstr{
		Kind: IRApp,
		Arg0: uint32(bindFn),
		Arg1: uint32(firstCE),
	})
	return l.Prog.Emit(IRInstr{
		Kind:  IRApp,
		Flags: tailFlags(tailPos),
		Arg0:  uint32(app1),
		Arg1:  uint32(contFn),
	})
}

func (l *Lowerer) emitBuilderMethod(builderSym token.StringID, method string) InstrID {
	recvID := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(builderSym)})
	fieldSym := l.AST.Strings.InternString(method)
	qualSym := l.internQualStr(builderSym, method)
	return l.Prog.Emit(IRInstr{
		Kind:  IRLoad,
		SubOp: LoadRecordField,
		Arg0:  uint32(recvID),
		Aux:   uint32(qualSym),
		Data:  uint64(fieldSym),
	})
}

func tailFlags(tailPos bool) uint8 {
	if tailPos {
		return IRFlagTailCall
	}
	return 0
}

func (l *Lowerer) lowerOpen(n ast.Node) InstrID {
	var seq []InstrID
	if n.Left != 0 {
		seq = append(seq, l.lowerNode(ast.NodeID(n.Left), false))
	}
	modName := token.StringID(n.Data)
	for _, sym := range l.ModuleExports[modName] {
		modVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(modName)})
		loadField := l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadRecordField,
			Arg0:  uint32(modVar),
			Data:  uint64(sym),
		})
		seq = append(seq, l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(loadField),
			Arg1: uint32(NoInstr),
			Data: uint64(sym),
		}))
	}
	if len(seq) == 0 {
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
	if len(seq) == 1 {
		return seq[0]
	}
	start, count := l.Prog.AddExtra(seq)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSeqBlock,
		Arg0:  start,
		Arg1:  count,
	})
}

func (l *Lowerer) lowerTypeProvider(n ast.Node) InstrID {
	typeName := token.StringID(n.Data)
	provNode := l.AST.Get(ast.NodeID(n.Left))
	provName := l.AST.Strings.String(token.StringID(provNode.Data))
	argNode := l.AST.Get(ast.NodeID(n.Right))
	argStr := l.AST.Strings.String(token.StringID(argNode.Data))

	rawSchema := strings.TrimSpace(argStr)
	decodeSymName := "Json.decode"
	isInline := strings.HasPrefix(rawSchema, "{")

	switch provName {
	case "CsvProvider":
		decodeSymName = "Csv.decode"
		isInline = strings.Contains(rawSchema, ",") || strings.Contains(rawSchema, "\n")
	case "EnvProvider":
		decodeSymName = "Env.decode"
		isInline = strings.Contains(rawSchema, "=")
	}

	if !isInline {
		path := argStr
		if l.BaseDir != "" && !filepath.IsAbs(path) {
			path = filepath.Join(l.BaseDir, path)
		}
		if b, err := os.ReadFile(path); err == nil {
			rawSchema = string(b)
		}
	}

	s := l.AST.Strings
	decodeSym := s.InternString(decodeSymName)
	fileReadSym := s.InternString("File.readText")

	// Parse = <Provider>.decode
	parseVal := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(decodeSym)})

	// Load = fn __p -> <Provider>.decode (File.readText __p)
	pSym := l.freshTemp("prov_path")
	readFn := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(fileReadSym)})
	pVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(pSym)})
	readApp := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(readFn), Arg1: uint32(pVar)})
	decFn1 := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(decodeSym)})
	decApp1 := l.Prog.Emit(IRInstr{Kind: IRApp, Flags: IRFlagTailCall, Arg0: uint32(decFn1), Arg1: uint32(readApp)})
	loadVal := l.Prog.Emit(IRInstr{
		Kind: IRFn,
		Arg0: uint32(decApp1),
		Arg1: uint32(NoInstr),
		Data: uint64(pSym),
	})

	// Sample = <Provider>.decode <rawSchema>
	rawSym := s.InternString(rawSchema)
	rawConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: uint64(rawSym)})
	decFn2 := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(decodeSym)})
	sampleVal := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(decFn2), Arg1: uint32(rawConst)})

	kvPairs := []InstrID{
		InstrID(s.InternString("Parse")), parseVal,
		InstrID(s.InternString("Load")), loadVal,
		InstrID(s.InternString("Sample")), sampleVal,
	}
	start, count := l.Prog.AddExtra(kvPairs)
	recAlloc := l.Prog.Emit(IRInstr{
		Kind:  IRAlloc,
		SubOp: AllocRecord,
		Arg0:  start,
		Arg1:  count,
	})
	return l.Prog.Emit(IRInstr{
		Kind: IRLet,
		Arg0: uint32(recAlloc),
		Arg1: uint32(NoInstr),
		Data: uint64(typeName),
	})
}

func (l *Lowerer) lowerQuote(exprID ast.NodeID) InstrID {
	s := l.AST.Strings
	if exprID == ast.NoNode {
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(NoInstr),
			Data:  uint64(s.InternString("QUnit")),
		})
	}
	n := *l.AST.Get(exprID)
	switch n.Kind {
	case ast.KindBlock:
		children := l.AST.ExtraSlice(n.Left, n.Right)
		if len(children) == 0 {
			return l.lowerQuote(ast.NoNode)
		}
		if len(children) == 1 {
			return l.lowerQuote(ast.NodeID(children[0]))
		}
		first := *l.AST.Get(ast.NodeID(children[0]))
		if first.Kind == ast.KindLet || first.Kind == ast.KindLetRec || first.Kind == ast.KindLetMutable {
			nameConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: first.Data})
			rhsQ := l.lowerQuote(ast.NodeID(first.Left))
			restBlock := l.AST.Add(ast.Node{Kind: ast.KindBlock, Left: n.Left + 1, Right: n.Right - 1})
			bodyQ := l.lowerQuote(restBlock)
			tStart, tCount := l.Prog.AddExtra([]InstrID{nameConst, rhsQ, bodyQ})
			tup := l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: tStart, Arg1: tCount})
			return l.Prog.Emit(IRInstr{
				Kind:  IRAlloc,
				SubOp: AllocADT,
				Arg0:  uint32(tup),
				Data:  uint64(s.InternString("QLet")),
			})
		}
		return l.lowerQuote(ast.NodeID(children[len(children)-1]))

	case ast.KindInt:
		c := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: n.Data})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(c),
			Data:  uint64(s.InternString("QInt")),
		})
	case ast.KindFloat:
		c := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstFloat, Data: n.Data})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(c),
			Data:  uint64(s.InternString("QFloat")),
		})
	case ast.KindBool:
		c := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: n.Data})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(c),
			Data:  uint64(s.InternString("QBool")),
		})
	case ast.KindString:
		c := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: n.Data})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(c),
			Data:  uint64(s.InternString("QString")),
		})
	case ast.KindIdent:
		c := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: n.Data})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(c),
			Data:  uint64(s.InternString("QVar")),
		})
	case ast.KindInfix:
		opSym := s.InternString(token.TokenKind(n.Op).String())
		opConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: uint64(opSym)})
		lhsQ := l.lowerQuote(ast.NodeID(n.Left))
		rhsQ := l.lowerQuote(ast.NodeID(n.Right))
		tStart, tCount := l.Prog.AddExtra([]InstrID{opConst, lhsQ, rhsQ})
		tup := l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: tStart, Arg1: tCount})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(tup),
			Data:  uint64(s.InternString("QInfix")),
		})
	case ast.KindApply, ast.KindPipeLeft:
		fnQ := l.lowerQuote(ast.NodeID(n.Left))
		argQ := l.lowerQuote(ast.NodeID(n.Right))
		tStart, tCount := l.Prog.AddExtra([]InstrID{fnQ, argQ})
		tup := l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: tStart, Arg1: tCount})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(tup),
			Data:  uint64(s.InternString("QApp")),
		})
	case ast.KindPipeRight:
		argQ := l.lowerQuote(ast.NodeID(n.Left))
		fnQ := l.lowerQuote(ast.NodeID(n.Right))
		tStart, tCount := l.Prog.AddExtra([]InstrID{fnQ, argQ})
		tup := l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: tStart, Arg1: tCount})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(tup),
			Data:  uint64(s.InternString("QApp")),
		})
	case ast.KindLambda:
		paramConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: n.Data})
		bodyQ := l.lowerQuote(ast.NodeID(n.Right))
		tStart, tCount := l.Prog.AddExtra([]InstrID{paramConst, bodyQ})
		tup := l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: tStart, Arg1: tCount})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(tup),
			Data:  uint64(s.InternString("QLambda")),
		})
	case ast.KindLet, ast.KindLetRec, ast.KindLetMutable:
		nameConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: n.Data})
		rhsQ := l.lowerQuote(ast.NodeID(n.Left))
		bodyQ := l.lowerQuote(ast.NodeID(n.Right))
		tStart, tCount := l.Prog.AddExtra([]InstrID{nameConst, rhsQ, bodyQ})
		tup := l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: tStart, Arg1: tCount})
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(tup),
			Data:  uint64(s.InternString("QLet")),
		})
	default:
		return l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocADT,
			Arg0:  uint32(NoInstr),
			Data:  uint64(s.InternString("QUnit")),
		})
	}
}

func (l *Lowerer) extractSigValSet(n ast.Node) map[token.StringID]bool {
	allowed := make(map[token.StringID]bool)
	specs := l.AST.ExtraSlice(n.Left, n.Right)
	for _, specID := range specs {
		sn := *l.AST.Get(ast.NodeID(specID))
		if sn.Kind == ast.KindValDecl {
			allowed[token.StringID(sn.Data)] = true
		}
	}
	return allowed
}

func (l *Lowerer) resolveSigExportSet(sigNodeID ast.NodeID) map[token.StringID]bool {
	if sigNodeID == ast.NoNode {
		return nil
	}
	sn := *l.AST.Get(sigNodeID)
	if sn.Kind == ast.KindSig {
		return l.extractSigValSet(sn)
	}
	if sn.Kind == ast.KindIdent {
		return l.Signatures[token.StringID(sn.Data)]
	}
	return nil
}

func (l *Lowerer) lowerModuleOrFunctor(n ast.Node) InstrID {
	modName := token.StringID(n.Data)
	if n.Kind == ast.KindFunctor {
		paramNode := l.AST.Get(ast.NodeID(n.Left))
		paramSym := token.StringID(paramNode.Data)
		outAllowed := l.resolveSigExportSet(ast.NodeID(paramNode.Right))
		modRec, exports := l.lowerModuleRecordBody(ast.NodeID(n.Right), outAllowed)
		l.FunctorExports[modName] = exports
		fnInstr := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(modRec),
			Arg1: uint32(NoInstr),
			Data: uint64(paramSym),
		})
		return l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(fnInstr),
			Arg1: uint32(NoInstr),
			Data: uint64(modName),
		})
	}

	if n.Left == 0 {
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
	allowed := l.resolveSigExportSet(ast.NodeID(n.Right))

	bodyNode := l.AST.Get(ast.NodeID(n.Left))
	// Functor application: `module IntMap [: MAP] = MakeMap(IntOrd)`
	if bodyNode.Kind == ast.KindApply {
		fnNode := l.AST.Get(ast.NodeID(bodyNode.Left))
		fnExports := l.FunctorExports[token.StringID(fnNode.Data)]
		appInstr := l.lowerNode(ast.NodeID(n.Left), false)
		if allowed != nil {
			tmpSym := l.freshTemp("mod_app")
			bindTmp := l.Prog.Emit(IRInstr{
				Kind: IRLet,
				Arg0: uint32(appInstr),
				Arg1: uint32(NoInstr),
				Data: uint64(tmpSym),
			})
			var kvPairs []InstrID
			var filteredExports []token.StringID
			for _, sym := range fnExports {
				if !allowed[sym] {
					continue
				}
				tmpRef := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(tmpSym)})
				fieldVal := l.Prog.Emit(IRInstr{
					Kind:  IRLoad,
					SubOp: LoadRecordField,
					Arg0:  uint32(tmpRef),
					Data:  uint64(sym),
				})
				kvPairs = append(kvPairs, InstrID(sym), fieldVal)
				filteredExports = append(filteredExports, sym)
			}
			l.ModuleExports[modName] = filteredExports
			startKV, countKV := l.Prog.AddExtra(kvPairs)
			recAlloc := l.Prog.Emit(IRInstr{
				Kind:  IRAlloc,
				SubOp: AllocRecord,
				Arg0:  startKV,
				Arg1:  countKV,
			})
			startSeq, countSeq := l.Prog.AddExtra([]InstrID{bindTmp, recAlloc})
			seqInstr := l.Prog.Emit(IRInstr{
				Kind:  IRPrim,
				SubOp: PrimSeqBlock,
				Arg0:  startSeq,
				Arg1:  countSeq,
			})
			return l.Prog.Emit(IRInstr{
				Kind: IRLet,
				Arg0: uint32(seqInstr),
				Arg1: uint32(NoInstr),
				Data: uint64(modName),
			})
		}
		l.ModuleExports[modName] = fnExports
		return l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(appInstr),
			Arg1: uint32(NoInstr),
			Data: uint64(modName),
		})
	}

	modRec, exports := l.lowerModuleRecordBody(ast.NodeID(n.Left), allowed)
	l.ModuleExports[modName] = exports
	// Isolate module-internal bindings inside a lexical closure scope (IIFE) so
	// private helpers and mutable cells never leak into or collide in the outer env.
	scopeSym := l.freshTemp("mod_scope")
	initFn := l.Prog.Emit(IRInstr{
		Kind: IRFn,
		Arg0: uint32(modRec),
		Arg1: uint32(NoInstr),
		Data: uint64(scopeSym),
	})
	unitVal := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	initCall := l.Prog.Emit(IRInstr{
		Kind: IRApp,
		Arg0: uint32(initFn),
		Arg1: uint32(unitVal),
	})
	return l.Prog.Emit(IRInstr{
		Kind: IRLet,
		Arg0: uint32(initCall),
		Arg1: uint32(NoInstr),
		Data: uint64(modName),
	})
}

func (l *Lowerer) lowerModuleRecordBody(bodyAstID ast.NodeID, allowed map[token.StringID]bool) (InstrID, []token.StringID) {
	bodyNode := *l.AST.Get(bodyAstID)
	var stmts []uint32
	if bodyNode.Kind == ast.KindBlock {
		stmts = l.AST.ExtraSlice(bodyNode.Left, bodyNode.Right)
	} else {
		stmts = []uint32{uint32(bodyAstID)}
	}
	var seq []InstrID
	var kvPairs []InstrID
	var exports []token.StringID
	for _, sID := range stmts {
		sn := *l.AST.Get(ast.NodeID(sID))
		insID := l.lowerNode(ast.NodeID(sID), false)
		seq = append(seq, insID)
		exportSym := func(sym token.StringID) {
			if sym != token.NoString && (allowed == nil || allowed[sym]) {
				varRef := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(sym)})
				kvPairs = append(kvPairs, InstrID(sym), varRef)
				exports = append(exports, sym)
			}
		}
		switch sn.Kind {
		case ast.KindLet, ast.KindLetRec, ast.KindLetMutable:
			if sn.Op == 1 {
				extra := l.AST.ExtraSlice(sn.Left, 3)
				if ast.NodeID(extra[2]) == ast.NoNode {
					for _, sym := range l.collectPatternVarSyms(ast.NodeID(extra[0])) {
						exportSym(sym)
					}
				}
			} else {
				curr := sn
				for {
					exportSym(token.StringID(curr.Data))
					if curr.Kind == ast.KindLetRec && curr.Right != 0 && l.AST.Get(ast.NodeID(curr.Right)).Kind == ast.KindLetRec {
						curr = *l.AST.Get(ast.NodeID(curr.Right))
						continue
					}
					break
				}
			}
		case ast.KindModule, ast.KindFunctor, ast.KindClass, ast.KindTypeProvider:
			exportSym(token.StringID(sn.Data))
		}
	}
	startKV, countKV := l.Prog.AddExtra(kvPairs)
	recAlloc := l.Prog.Emit(IRInstr{
		Kind:  IRAlloc,
		SubOp: AllocRecord,
		Arg0:  startKV,
		Arg1:  countKV,
	})
	seq = append(seq, recAlloc)
	startSeq, countSeq := l.Prog.AddExtra(seq)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSeqBlock,
		Arg0:  startSeq,
		Arg1:  countSeq,
	}), exports
}

func (l *Lowerer) lowerClass(n ast.Node) InstrID {
	className := token.StringID(n.Data)
	paramNodeID := ast.NodeID(n.Left)
	paramNode := l.AST.Get(paramNodeID)
	paramSym := token.StringID(paramNode.Data)
	recAlloc := l.lowerMembersToRecord(ast.NodeID(n.Right))

	if paramNode.Kind == ast.KindPatTuple || paramNode.Kind == ast.KindPatRecord || paramNode.Kind == ast.KindPatList {
		paramSym = l.freshTemp("ctor_arg")
		argVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(paramSym)})
		bindings := l.emitPatternBindings(paramNodeID, argVar)
		seq := append(bindings, recAlloc)
		start, count := l.Prog.AddExtra(seq)
		recAlloc = l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimSeqBlock,
			Arg0:  start,
			Arg1:  count,
		})
	}

	ctorFn := l.Prog.Emit(IRInstr{
		Kind: IRFn,
		Arg0: uint32(recAlloc),
		Arg1: uint32(NoInstr),
		Data: uint64(paramSym),
	})
	ctorLet := l.Prog.Emit(IRInstr{
		Kind: IRLet,
		Arg0: uint32(ctorFn),
		Arg1: uint32(NoInstr),
		Data: uint64(className),
	})
	// Also emit static member bindings as `<ClassName>.<Member>` so static calls work at runtime.
	var staticLets []InstrID
	if n.Right != 0 {
		block := l.AST.Get(ast.NodeID(n.Right))
		for _, mID := range l.AST.ExtraSlice(block.Left, block.Right) {
			mn := *l.AST.Get(ast.NodeID(mID))
			if mn.Kind == ast.KindMember && mn.Flags&ast.FlagStatic != 0 && mn.Flags&ast.FlagAbstract == 0 {
				if l.staticClassSyms == nil {
					l.staticClassSyms = make(map[token.StringID]bool, 4)
				}
				l.staticClassSyms[className] = true
				mVal := l.lowerNode(ast.NodeID(mn.Left), false)
				qualSym := l.internQual(className, token.StringID(mn.Data))
				staticLets = append(staticLets, l.Prog.Emit(IRInstr{
					Kind: IRLet,
					Arg0: uint32(mVal),
					Arg1: uint32(NoInstr),
					Data: uint64(qualSym),
				}))
			}
		}
	}
	if len(staticLets) == 0 {
		return ctorLet
	}
	seq := append([]InstrID{ctorLet}, staticLets...)
	start, count := l.Prog.AddExtra(seq)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSeqBlock,
		Arg0:  start,
		Arg1:  count,
	})
}

func (l *Lowerer) lowerObjExpr(n ast.Node) InstrID {
	return l.lowerMembersToRecord(ast.NodeID(n.Left))
}

func (l *Lowerer) lowerTypeExt(n ast.Node) InstrID {
	if n.Left == 0 {
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
	targetName := l.AST.Strings.String(token.StringID(n.Data))
	canonName := targetName
	switch targetName {
	case "System.Int32", "Int32":
		canonName = "int"
	case "System.Double", "Double", "Float":
		canonName = "float"
	case "System.String", "String":
		canonName = "string"
	case "System.Boolean", "Boolean":
		canonName = "bool"
	}
	block := l.AST.Get(ast.NodeID(n.Left))
	var lets []InstrID
	for _, mID := range l.AST.ExtraSlice(block.Left, block.Right) {
		mn := *l.AST.Get(ast.NodeID(mID))
		if mn.Kind != ast.KindMember || mn.Flags&ast.FlagAbstract != 0 {
			continue
		}
		mName := l.AST.Strings.String(token.StringID(mn.Data))
		fnSym, hasSym := l.Types.GetExtMethodCall(ast.NodeID(mID))
		if !hasSym {
			fnSym = l.AST.Strings.InternString("__ext_" + canonName + "_" + mName)
		}
		selfSym := token.StringID(mn.Right)
		if selfSym == token.NoString {
			selfSym = l.freshTemp("self")
		}
		bodyID := l.lowerNode(ast.NodeID(mn.Left), true)
		fnInstr := l.Prog.Emit(IRInstr{
			Kind: IRFn,
			Arg0: uint32(bodyID),
			Arg1: uint32(NoInstr),
			Data: uint64(selfSym),
		})
		lets = append(lets, l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(fnInstr),
			Arg1: uint32(NoInstr),
			Data: uint64(fnSym),
		}))
	}
	if len(lets) == 0 {
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
	if len(lets) == 1 {
		return lets[0]
	}
	start, count := l.Prog.AddExtra(lets)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSeqBlock,
		Arg0:  start,
		Arg1:  count,
	})
}

func (l *Lowerer) defaultValForTypeAST(tyNodeID ast.NodeID) InstrID {
	if tyNodeID != ast.NoNode {
		tn := l.AST.Get(tyNodeID)
		if tn.Kind == ast.KindTypeIdent {
			switch l.AST.Strings.String(token.StringID(tn.Data)) {
			case "int":
				return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
			case "float":
				return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstFloat, Data: 0})
			case "bool":
				return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: 0})
			case "string":
				empty := l.AST.Strings.InternString("")
				return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: uint64(empty)})
			}
		}
	}
	return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
}

func (l *Lowerer) lowerMembersToRecord(memberBlockID ast.NodeID) InstrID {
	if memberBlockID == ast.NoNode {
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
	block := l.AST.Get(memberBlockID)
	members := l.AST.ExtraSlice(block.Left, block.Right)

	var preamble []InstrID
	var baseFlags uint8
	var baseAux uint32
	hasSelfRef := false
	for _, mID := range members {
		mn := *l.AST.Get(ast.NodeID(mID))
		if mn.Kind != ast.KindMember {
			preamble = append(preamble, l.lowerNode(ast.NodeID(mID), false))
			continue
		}
		if token.TokenKind(mn.Op) == token.TokenInherit {
			baseID := l.lowerNode(ast.NodeID(mn.Left), false)
			baseFlags = 1
			baseAux = uint32(baseID)
		} else if mn.Flags&ast.FlagAbstract == 0 && mn.Right != 0 {
			hasSelfRef = true
		}
	}

	if !hasSelfRef {
		var kvPairs []InstrID
		for _, mID := range members {
			mn := *l.AST.Get(ast.NodeID(mID))
			if mn.Kind != ast.KindMember {
				continue
			}
			if token.TokenKind(mn.Op) == token.TokenInherit {
				continue
			}
			if token.TokenKind(mn.Op) == token.TokenVal {
				defVal := l.defaultValForTypeAST(ast.NodeID(mn.Left))
				kvPairs = append(kvPairs, InstrID(mn.Data), defVal)
				continue
			}
			if mn.Flags&ast.FlagAbstract != 0 {
				continue
			}
			valInstr := l.lowerNode(ast.NodeID(mn.Left), false)
			kvPairs = append(kvPairs, InstrID(mn.Data), valInstr)
		}
		start, count := l.Prog.AddExtra(kvPairs)
		recAlloc := l.Prog.Emit(IRInstr{
			Kind:  IRAlloc,
			SubOp: AllocRecord,
			Flags: baseFlags,
			Arg0:  start,
			Arg1:  count,
			Aux:   baseAux,
		})
		if len(preamble) == 0 {
			return recAlloc
		}
		seq := append(preamble, recAlloc)
		sStart, sCount := l.Prog.AddExtra(seq)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimSeqBlock,
			Arg0:  sStart,
			Arg1:  sCount,
		})
	}

	// Members reference `self` (e.g. `member this.Foo = ...`): allocate the record
	// with placeholder slots first, bind `self`, then populate concrete members via StoreRecordField.
	var initPairs []InstrID
	for _, mID := range members {
		mn := *l.AST.Get(ast.NodeID(mID))
		if mn.Kind != ast.KindMember || token.TokenKind(mn.Op) == token.TokenInherit {
			continue
		}
		if token.TokenKind(mn.Op) == token.TokenVal {
			defVal := l.defaultValForTypeAST(ast.NodeID(mn.Left))
			initPairs = append(initPairs, InstrID(mn.Data), defVal)
			continue
		}
		if mn.Flags&ast.FlagAbstract != 0 {
			continue
		}
		placeholder := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
		initPairs = append(initPairs, InstrID(mn.Data), placeholder)
	}
	initStart, initCount := l.Prog.AddExtra(initPairs)
	recAlloc := l.Prog.Emit(IRInstr{
		Kind:  IRAlloc,
		SubOp: AllocRecord,
		Flags: baseFlags,
		Arg0:  initStart,
		Arg1:  initCount,
		Aux:   baseAux,
	})
	selfTmp := l.freshTemp("self_obj")
	seq := append(preamble,
		l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(recAlloc),
			Arg1: uint32(NoInstr),
			Data: uint64(selfTmp),
		}),
	)
	for _, mID := range members {
		mn := *l.AST.Get(ast.NodeID(mID))
		if mn.Kind != ast.KindMember || token.TokenKind(mn.Op) == token.TokenInherit || token.TokenKind(mn.Op) == token.TokenVal || mn.Flags&ast.FlagAbstract != 0 {
			continue
		}
		var valInstr InstrID
		if mn.Right != 0 {
			selfRef := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(selfTmp)})
			bodyInstr := l.lowerNode(ast.NodeID(mn.Left), false)
			valInstr = l.Prog.Emit(IRInstr{
				Kind: IRLet,
				Arg0: uint32(selfRef),
				Arg1: uint32(bodyInstr),
				Data: uint64(mn.Right),
			})
		} else {
			valInstr = l.lowerNode(ast.NodeID(mn.Left), false)
		}
		recvVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(selfTmp)})
		seq = append(seq, l.Prog.Emit(IRInstr{
			Kind:  IRStore,
			SubOp: StoreRecordField,
			Arg0:  uint32(recvVar),
			Arg1:  uint32(valInstr),
			Data:  mn.Data,
		}))
	}
	seq = append(seq, l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(selfTmp)}))
	start, count := l.Prog.AddExtra(seq)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSeqBlock,
		Arg0:  start,
		Arg1:  count,
	})
}

// lowerLet flattens nested `let` bindings on the RHS (`let x = (let a = 1 in a + 1)`)
// into linear IRLet instructions so the IR remains flat.
func (l *Lowerer) lowerInterpolatedString(n ast.Node) InstrID {
	parts := l.AST.ExtraSlice(n.Left, n.Right)
	if len(parts) == 0 {
		emptyID := l.AST.Strings.InternString("")
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: uint64(emptyID)})
	}

	// Fast path: if all parts are literal string chunks, fold at compile time into a single ConstString.
	allLiteral := true
	for _, pID := range parts {
		if l.AST.Get(ast.NodeID(pID)).Kind != ast.KindString {
			allLiteral = false
			break
		}
	}
	if allLiteral {
		if len(parts) == 1 {
			pn := l.AST.Get(ast.NodeID(parts[0]))
			return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: pn.Data})
		}
		var sb strings.Builder
		for _, pID := range parts {
			pn := l.AST.Get(ast.NodeID(pID))
			sb.WriteString(l.AST.Strings.String(token.StringID(pn.Data)))
		}
		sid := l.AST.Strings.InternString(sb.String())
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: uint64(sid)})
	}

	pairs := make([]InstrID, 0, len(parts)*2)
	for _, pID := range parts {
		pn := *l.AST.Get(ast.NodeID(pID))
		if pn.Kind == ast.KindString {
			litID := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstString, Data: pn.Data})
			pairs = append(pairs, litID, InstrID(token.NoString))
		} else if pn.Kind == ast.KindInterpHole {
			exprID := l.lowerNode(ast.NodeID(pn.Left), false)
			pairs = append(pairs, exprID, InstrID(pn.Data))
		}
	}
	start, count := l.Prog.AddExtra(pairs)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSprintf,
		Arg0:  start,
		Arg1:  count,
	})
}

func (l *Lowerer) isStatementUse(n ast.Node) bool {
	if n.Kind != ast.KindUse && n.Flags&ast.FlagUse == 0 {
		return false
	}
	if n.Op == 1 {
		extra := l.AST.ExtraSlice(n.Left, 3)
		return ast.NodeID(extra[2]) == ast.NoNode
	}
	return n.Right == 0 && n.Data != 0
}

// wrapUseDispose wraps restInstr with LIFO PrimTryFinally(IRFlagDispose) guards
// for any statement-form `use` binding (single identifier, wildcard `use _`, or
// destructuring pattern).
func (l *Lowerer) wrapUseDispose(useNode ast.Node, letInstr InstrID, restInstr InstrID) InstrID {
	if !l.isStatementUse(useNode) {
		return restInstr
	}
	if useNode.Op == 1 {
		extra := l.AST.ExtraSlice(useNode.Left, 3)
		syms := l.collectPatternVarSyms(ast.NodeID(extra[0]))
		if len(syms) == 0 {
			if int(letInstr) < len(l.Prog.Instrs) {
				li := l.Prog.Instrs[letInstr]
				if li.Kind == IRPrim && li.SubOp == PrimSeqBlock && li.Arg1 > 0 && int(li.Arg0) < len(l.Prog.Extra) {
					firstID := InstrID(l.Prog.Extra[li.Arg0])
					if int(firstID) < len(l.Prog.Instrs) {
						first := l.Prog.Instrs[firstID]
						if first.Kind == IRLet && first.Data != 0 {
							syms = []token.StringID{token.StringID(first.Data)}
						}
					}
				}
			}
		}
		for i := len(syms) - 1; i >= 0; i-- {
			disposeVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(syms[i])})
			restInstr = l.Prog.Emit(IRInstr{
				Kind:  IRPrim,
				Flags: IRFlagDispose,
				SubOp: PrimTryFinally,
				Arg0:  uint32(restInstr),
				Arg1:  uint32(disposeVar),
			})
		}
		return restInstr
	}
	disposeVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: useNode.Data})
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		Flags: IRFlagDispose,
		SubOp: PrimTryFinally,
		Arg0:  uint32(restInstr),
		Arg1:  uint32(disposeVar),
	})
}

func (l *Lowerer) lowerLet(n ast.Node, tailPos bool) InstrID {
	var flags uint8
	if n.Kind == ast.KindLetRec || (n.Flags&ast.FlagRec != 0) {
		flags |= IRFlagRec
	}
	if n.Kind == ast.KindLetMutable || (n.Flags&ast.FlagMutable != 0) {
		flags |= IRFlagMutable
	}
	if n.Kind == ast.KindUse || (n.Flags&ast.FlagUse != 0) {
		flags |= IRFlagDispose
	}

	// Pattern destructuring `let pat = rhs`
	if n.Op == 1 {
		extra := l.AST.ExtraSlice(n.Left, 3)
		patID := ast.NodeID(extra[0])
		rhsID := ast.NodeID(extra[1])
		inID := ast.NodeID(extra[2])
		prevSeq := l.inSeqGen
		prevBuilder := l.activeCompBuilder
		l.inSeqGen = false
		l.activeCompBuilder = token.NoString
		valInstr := l.lowerNode(rhsID, false)
		l.inSeqGen = prevSeq
		l.activeCompBuilder = prevBuilder
		tmpSym := l.freshTemp("tup")
		var tmpFlags uint8
		if flags&IRFlagDispose != 0 && len(l.collectPatternVarSyms(patID)) == 0 {
			tmpFlags = IRFlagDispose
		}
		var seq []InstrID
		seq = append(seq, l.Prog.Emit(IRInstr{
			Kind:  IRLet,
			Flags: tmpFlags,
			Arg0:  uint32(valInstr),
			Arg1:  uint32(NoInstr),
			Data:  uint64(tmpSym),
		}))
		tmpVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(tmpSym)})
		dispatchVar := tmpVar
		checkPat := *l.AST.Get(patID)
		innerPat := checkPat
		for innerPat.Kind == ast.KindPatAs {
			innerPat = *l.AST.Get(ast.NodeID(innerPat.Left))
		}
		if innerPat.Kind == ast.KindPatDU {
			if aFnSym, isActive := l.ActivePatFns[token.StringID(innerPat.Data)]; isActive {
				if _, isPartial := l.PartialActivePats[token.StringID(innerPat.Data)]; !isPartial {
					fnVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(aFnSym)})
					apCall := l.Prog.Emit(IRInstr{
						Kind: IRApp,
						Arg0: uint32(fnVar),
						Arg1: uint32(tmpVar),
					})
					apSym := l.freshTemp("ap_res")
					seq = append(seq, l.Prog.Emit(IRInstr{
						Kind: IRLet,
						Arg0: uint32(apCall),
						Arg1: uint32(NoInstr),
						Data: uint64(apSym),
					}))
					dispatchVar = l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(apSym)})
				}
			}
		}
		var partialCache map[ast.NodeID]InstrID
		if condInstr := l.emitPatternConditionWithCache(patID, dispatchVar, &seq, &partialCache, true); condInstr != NoInstr {
			okConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
			failMsg := l.formatLetMatchFailure(patID, n.TokenIdx)
			failStr := l.Prog.Emit(IRInstr{
				Kind:  IRConst,
				SubOp: ConstString,
				Data:  uint64(l.AST.Strings.InternString(failMsg)),
			})
			failRaise := l.Prog.Emit(IRInstr{
				Kind:  IRPrim,
				SubOp: PrimRaise,
				Arg0:  uint32(failStr),
			})
			start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: okConst}})
			checkSwitch := l.Prog.Emit(IRInstr{
				Kind: IRSwitch,
				Arg0: uint32(condInstr),
				Arg1: start,
				Aux:  uint32(failRaise),
				Data: uint64(count),
			})
			seq = append(seq, checkSwitch)
		}
		intMark := len(l.intTrail)
		patFlags := flags & (IRFlagMutable | IRFlagDispose)
		seq = append(seq, l.emitPatternBindingsWithFlags(patID, tmpVar, dispatchVar, partialCache, patFlags)...)
		if inID != ast.NoNode {
			isDispose := flags&IRFlagDispose != 0
			var bodyInstr InstrID
			if l.inSeqGen {
				bodyInstr = l.lowerSeqNode(inID)
			} else if l.activeCompBuilder != token.NoString {
				bodyInstr = l.lowerCompBranch(l.activeCompBuilder, inID, tailPos && !isDispose)
			} else {
				bodyInstr = l.lowerNode(inID, tailPos && !isDispose)
			}
			if isDispose {
				syms := l.collectPatternVarSyms(patID)
				if len(syms) == 0 {
					disposeVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(tmpSym)})
					bodyInstr = l.Prog.Emit(IRInstr{
						Kind:  IRPrim,
						Flags: IRFlagDispose,
						SubOp: PrimTryFinally,
						Arg0:  uint32(bodyInstr),
						Arg1:  uint32(disposeVar),
					})
				} else {
					for i := len(syms) - 1; i >= 0; i-- {
						disposeVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(syms[i])})
						bodyInstr = l.Prog.Emit(IRInstr{
							Kind:  IRPrim,
							Flags: IRFlagDispose,
							SubOp: PrimTryFinally,
							Arg0:  uint32(bodyInstr),
							Arg1:  uint32(disposeVar),
						})
					}
				}
			}
			seq = append(seq, bodyInstr)
			l.unwindIntSyms(intMark)
		}
		start, count := l.Prog.AddExtra(seq)
		return l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimSeqBlock,
			Arg0:  start,
			Arg1:  count,
		})
	}

	rhsAstID := ast.NodeID(n.Left)
	prevSeq := l.inSeqGen
	prevBuilder := l.activeCompBuilder
	l.inSeqGen = false
	l.activeCompBuilder = token.NoString
	valID := l.lowerNode(rhsAstID, false)
	l.inSeqGen = prevSeq
	l.activeCompBuilder = prevBuilder
	valIsInt := l.isKnownIntInstr(valID) || l.isKnownIntAST(rhsAstID)

	var inID InstrID = NoInstr
	if n.Right != 0 {
		intMark := len(l.intTrail)
		l.pushIntSym(token.StringID(n.Data), valIsInt)
		isDispose := flags&IRFlagDispose != 0
		if l.inSeqGen {
			inID = l.lowerSeqNode(ast.NodeID(n.Right))
		} else if l.activeCompBuilder != token.NoString {
			inID = l.lowerCompBranch(l.activeCompBuilder, ast.NodeID(n.Right), tailPos && !isDispose)
		} else {
			inID = l.lowerNode(ast.NodeID(n.Right), tailPos && !isDispose)
		}
		l.unwindIntSyms(intMark)
	} else {
		l.pushIntSym(token.StringID(n.Data), valIsInt)
	}
	return l.Prog.Emit(IRInstr{
		Kind:  IRLet,
		Flags: flags,
		Arg0:  uint32(valID),
		Arg1:  uint32(inID),
		Data:  n.Data,
	})
}

func (l *Lowerer) lowerBlockSlice(children []uint32, tailPos bool) InstrID {
	if len(children) == 0 {
		return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
	if len(children) == 1 {
		return l.lowerNode(ast.NodeID(children[0]), tailPos)
	}
	intMark := len(l.intTrail)
	defer l.unwindIntSyms(intMark)
	var seq []InstrID
	for i, ch := range children {
		isLast := i == len(children)-1
		chID := ast.NodeID(ch)
		chNode := *l.AST.Get(chID)

		if chNode.Kind == ast.KindTypeAlias && !isLast {
			continue
		}

		// If a statement-form `use` binding appears in a block, wrap the remainder of the
		// block in PrimTryFinally(IRFlagDispose) so cleanup is guaranteed.
		if l.isStatementUse(chNode) && !isLast {
			letInstr := l.lowerLet(chNode, false)
			seq = append(seq, letInstr)
			restInstr := l.lowerBlockSlice(children[i+1:], false)
			seq = append(seq, l.wrapUseDispose(chNode, letInstr, restInstr))
			break
		}

		seq = append(seq, l.lowerNode(chID, isLast && tailPos))
	}
	if len(seq) == 1 {
		return seq[0]
	}
	start, count := l.Prog.AddExtra(seq)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSeqBlock,
		Arg0:  start,
		Arg1:  count,
	})
}

func (l *Lowerer) lowerInfix(n ast.Node, tailPos bool) InstrID {
	opKind := token.TokenKind(n.Op)
	// Desugar && and || to short-circuiting IRSwitch so all backends and the optimizer
	// share exact short-circuit semantics (RHS is never evaluated when LHS determines result).
	if opKind == token.TokenAndAnd {
		lhs := l.lowerNode(ast.NodeID(n.Left), false)
		rhs := l.lowerNode(ast.NodeID(n.Right), tailPos)
		falseID := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: 0})
		start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: rhs}})
		return l.Prog.Emit(IRInstr{
			Kind: IRSwitch,
			Arg0: uint32(lhs),
			Arg1: start,
			Aux:  uint32(falseID),
			Data: uint64(count),
		})
	}
	if opKind == token.TokenOrOr {
		lhs := l.lowerNode(ast.NodeID(n.Left), false)
		rhs := l.lowerNode(ast.NodeID(n.Right), tailPos)
		trueID := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: 1})
		start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: trueID}})
		return l.Prog.Emit(IRInstr{
			Kind: IRSwitch,
			Arg0: uint32(lhs),
			Arg1: start,
			Aux:  uint32(rhs),
			Data: uint64(count),
		})
	}

	lhs := l.lowerNode(ast.NodeID(n.Left), false)
	rhs := l.lowerNode(ast.NodeID(n.Right), false)
	var sub uint16
	switch opKind {
	case token.TokenPlus:
		sub = PrimAdd
	case token.TokenMinus:
		sub = PrimSub
	case token.TokenStar:
		sub = PrimMul
	case token.TokenSlash:
		sub = PrimDiv
	case token.TokenPercent:
		sub = PrimMod
	case token.TokenAssign, token.TokenEq:
		sub = PrimEq
	case token.TokenNeq:
		sub = PrimNeq
	case token.TokenLt:
		sub = PrimLt
	case token.TokenLe:
		sub = PrimLe
	case token.TokenGt:
		sub = PrimGt
	case token.TokenGe:
		sub = PrimGe
	case token.TokenCons:
		sub = PrimCons
	case token.TokenAppend:
		sub = PrimAppend
	case token.TokenCaret:
		// OCaml-style string concatenation (`string -> string -> string`).
		sub = PrimAdd
	default:
		sub = PrimAdd
	}
	var flags uint8
	switch sub {
	case PrimMod:
		flags |= IRFlagIntOp
	case PrimAdd, PrimSub, PrimMul, PrimDiv, PrimEq, PrimNeq, PrimLt, PrimLe, PrimGt, PrimGe:
		if opKind != token.TokenCaret && (l.isKnownIntInstr(lhs) || l.isKnownIntInstr(rhs) ||
			l.isKnownIntAST(ast.NodeID(n.Left)) || l.isKnownIntAST(ast.NodeID(n.Right))) {
			flags |= IRFlagIntOp
		}
	}
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		Flags: flags,
		SubOp: sub,
		Arg0:  uint32(lhs),
		Arg1:  uint32(rhs),
	})
}

func (l *Lowerer) formatLetMatchFailure(patID ast.NodeID, letTokIdx uint32) string {
	if l.AST != nil && len(l.AST.Tokens) > 0 {
		if tk, ok := l.findTokenForNode(patID); ok && tk.Line > 0 {
			return fmt.Sprintf("match failure in let binding at line %d, col %d", tk.Line, tk.Col)
		}
		if int(letTokIdx) < len(l.AST.Tokens) {
			tk := l.AST.Tokens[letTokIdx]
			if tk.Line > 0 {
				return fmt.Sprintf("match failure in let binding at line %d, col %d", tk.Line, tk.Col)
			}
		}
	}
	return "match failure in let binding"
}

func (l *Lowerer) findTokenForNode(id ast.NodeID) (token.Token, bool) {
	if id == ast.NoNode || l.AST == nil || len(l.AST.Tokens) == 0 || int(id) >= len(l.AST.Nodes) {
		return token.Token{}, false
	}
	n := *l.AST.Get(id)
	if n.TokenIdx > 0 && int(n.TokenIdx) < len(l.AST.Tokens) {
		tk := l.AST.Tokens[n.TokenIdx]
		if tk.Line > 0 {
			return tk, true
		}
	}
	if n.Kind == ast.KindPatList || n.Kind == ast.KindPatTuple || n.Kind == ast.KindPatRecord {
		for _, ch := range l.AST.ExtraSlice(n.Left, n.Right) {
			if tk, ok := l.findTokenForNode(ast.NodeID(ch)); ok {
				return tk, true
			}
		}
		return token.Token{}, false
	}
	if n.Left != 0 && int(n.Left) < len(l.AST.Nodes) {
		if tk, ok := l.findTokenForNode(ast.NodeID(n.Left)); ok {
			return tk, true
		}
	}
	if n.Right != 0 && int(n.Right) < len(l.AST.Nodes) {
		if tk, ok := l.findTokenForNode(ast.NodeID(n.Right)); ok {
			return tk, true
		}
	}
	return token.Token{}, false
}
