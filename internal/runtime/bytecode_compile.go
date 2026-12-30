package runtime

import (
	"cmp"
	"fmt"
	"math"
	"slices"
	"strings"

	"fml/internal/ir"
	"fml/internal/token"
)

// BCOp identifies a flat bytecode VM instruction.
type BCOp uint8

const (
	OpConst BCOp = iota
	OpPushUnit
	OpPop
	OpDup

	OpGetLocal
	OpSetLocal
	OpSetMutLocal
	OpSetRecLocal
	OpGetCapture
	OpGetGlobal
	OpTryLoadQual

	OpClosure
	OpCall
	OpTailCall
	OpReturn

	OpJump
	OpJumpIfFalse
	OpSwitch

	OpForIntInit
	OpForIntStep
	OpForIterInit
	OpForIterStep

	OpAdd
	OpSub
	OpMul
	OpDiv
	OpMod
	OpNeg
	OpEq
	OpNeq
	OpLt
	OpLe
	OpGt
	OpGe
	OpAnd
	OpOr
	OpNot
	OpCons
	OpAppend
	OpRange
	OpSprintf

	OpAllocTuple
	OpAllocArray
	OpAllocList
	OpAllocRecord
	OpAllocADT

	OpLoadTupleElem
	OpLoadRecordField
	OpLoadADTTag
	OpLoadADTPayload
	OpLoadListIsEmpty
	OpLoadListHead
	OpLoadListTail

	OpStoreLocalDirect
	OpStoreLocalVar
	OpStoreCaptureVar
	OpStoreGlobalVar
	OpStoreArrayElem
	OpStoreRecordField

	OpPushTry
	OpPopTry
	OpPushFinally
	OpEnterFinallyNormal
	OpEndFinally
	OpPushDispose
	OpPopDispose
	OpRaise

	// Superinstructions emitted by peepholeOptimize.
	OpStoreLocalDirectPop
	OpBinOpLocals
	OpBinOpLocalConst
	OpAddLocalsToLocal
	OpCmpLocalConstJumpFalse
	OpCmpLocalsJumpFalse
	OpSwitchLocal
	OpLoadADTPayloadToLocal
)

const (
	bcBinAdd uint8 = iota
	bcBinSub
	bcBinMul
)

const (
	bcCmpEq uint8 = iota
	bcCmpNeq
	bcCmpLt
	bcCmpLe
	bcCmpGt
	bcCmpGe
)

const bcNoSlot uint16 = 0xFFFF

// bcValKind tags unboxed scalar and ADT values on the VM operand/local stack to
// avoid per-operation interface heap allocations.
type bcValKind uint8

const (
	bcNil bcValKind = iota
	bcBoxed
	bcInt
	bcFloat
	bcBool
	bcUnit
	bcADT
)

// bcVal is a stack-resident tagged runtime value (32 bytes, unboxed scalars & ADTs).
// The payload/tag fields occupy the existing 7 bytes of alignment padding after kind.
type bcVal struct {
	kind    bcValKind
	payload bcValKind
	_       uint16
	tag     token.StringID
	bits    int64
	obj     Value
}

func bcFromInt(v int64) bcVal     { return bcVal{kind: bcInt, bits: v} }
func bcFromFloat(v float64) bcVal { return bcVal{kind: bcFloat, bits: int64(math.Float64bits(v))} }
func bcFromBool(v bool) bcVal {
	if v {
		return bcVal{kind: bcBool, bits: 1}
	}
	return bcVal{kind: bcBool}
}

func bcFromValue(v Value) bcVal {
	if v == nil {
		return bcVal{}
	}
	switch tv := v.(type) {
	case IntVal:
		return bcVal{kind: bcInt, bits: tv.V}
	case BoolVal:
		if tv.V {
			return bcVal{kind: bcBool, bits: 1}
		}
		return bcVal{kind: bcBool}
	case FloatVal:
		return bcVal{kind: bcFloat, bits: int64(math.Float64bits(tv.V))}
	case UnitVal:
		return bcVal{kind: bcUnit}
	default:
		return bcVal{kind: bcBoxed, obj: v}
	}
}

func bcADTToValue(v bcVal, strs *token.StringTable) Value {
	var payload Value
	switch v.payload {
	case bcInt:
		payload = IntVal{V: v.bits}
	case bcBool:
		payload = BoolVal{V: v.bits != 0}
	case bcFloat:
		payload = FloatVal{V: math.Float64frombits(uint64(v.bits))}
	case bcUnit:
		payload = Unit
	case bcBoxed:
		payload = v.obj
	}
	tagName := ""
	if strs != nil && v.tag != token.NoString {
		tagName = strs.String(v.tag)
	}
	return ADTVal{Tag: v.tag, TagName: tagName, Payload: payload}
}

func bcToValue(v bcVal) Value {
	switch v.kind {
	case bcInt:
		return IntVal{V: v.bits}
	case bcBool:
		return BoolVal{V: v.bits != 0}
	case bcFloat:
		return FloatVal{V: math.Float64frombits(uint64(v.bits))}
	case bcUnit:
		return Unit
	case bcBoxed:
		return v.obj
	case bcADT:
		return bcADTToValue(v, nil)
	default:
		return nil
	}
}

func (vm *VM) bcADTToValue(v bcVal) Value {
	var strs *token.StringTable
	if vm.Prog != nil {
		strs = vm.Prog.Strings
	}
	return bcADTToValue(v, strs)
}

func (vm *VM) bcValToValue(v bcVal) Value {
	switch v.kind {
	case bcInt:
		return IntVal{V: v.bits}
	case bcBool:
		return BoolVal{V: v.bits != 0}
	case bcFloat:
		return FloatVal{V: math.Float64frombits(uint64(v.bits))}
	case bcUnit:
		return Unit
	case bcBoxed:
		return v.obj
	case bcADT:
		return vm.bcADTToValue(v)
	default:
		return nil
	}
}

func bcDerefCell(v bcVal) bcVal {
	if v.kind == bcBoxed {
		return bcDerefBoxedCell(v)
	}
	return v
}

func bcDerefBoxedCell(v bcVal) bcVal {
	if cell, ok := v.obj.(*RefCell); ok {
		return bcFromValue(cell.Get())
	}
	return v
}

func bcDerefValue(v bcVal) Value {
	switch v.kind {
	case bcInt:
		return IntVal{V: v.bits}
	case bcBool:
		return BoolVal{V: v.bits != 0}
	case bcFloat:
		return FloatVal{V: math.Float64frombits(uint64(v.bits))}
	case bcUnit:
		return Unit
	case bcBoxed:
		return Deref(v.obj)
	case bcADT:
		return bcADTToValue(v, nil)
	default:
		return Unit
	}
}

func (vm *VM) bcValDerefValue(v bcVal) Value {
	switch v.kind {
	case bcInt:
		return IntVal{V: v.bits}
	case bcBool:
		return BoolVal{V: v.bits != 0}
	case bcFloat:
		return FloatVal{V: math.Float64frombits(uint64(v.bits))}
	case bcUnit:
		return Unit
	case bcBoxed:
		return Deref(v.obj)
	case bcADT:
		return vm.bcADTToValue(v)
	default:
		return Unit
	}
}

// BCInstr is a compact 12-byte flat bytecode instruction.
type BCInstr struct {
	Op    BCOp
	Flags uint8
	A     uint16
	B     uint32
	C     uint32
}

// BCCaptureKind specifies how a closure captures a free variable from its enclosing scope.
type BCCaptureKind uint8

const (
	CaptureLocal BCCaptureKind = iota
	CaptureUpvalue
	CaptureGlobal
	CaptureForward
)

// BCCaptureSpec describes a single captured variable for a BCProto.
type BCCaptureSpec struct {
	Kind  BCCaptureKind
	Index uint16
	Sym   token.StringID
}

// BCSwitchCase maps a 32-bit switch tag to a target bytecode PC.
type BCSwitchCase struct {
	Tag    uint32
	Target uint32
}

// BCSwitchTable holds a compiled IRSwitch dispatch table.
type BCSwitchTable struct {
	Cases     []BCSwitchCase
	Default   uint32
	JumpTable []uint32 // dense O(1) dispatch table indexed by (tag - MinTag) when non-nil
	MinTag    uint32
	Sorted    bool
}

// BCRecordSpec holds pre-resolved field metadata for OpAllocRecord.
type BCRecordSpec struct {
	FieldIDs   []token.StringID
	FieldNames []string
	FieldIdx   map[token.StringID]int // shared immutable O(1) index for wide records (> 8 fields)
	Immutable  bool
	HasBase    bool
}

// BCTopLevelSlot maps a top-level local slot to its global symbol for CommitToGlobals.
type BCTopLevelSlot struct {
	Slot    uint16
	Sym     token.StringID
	Mutable bool
}

// BCProto is an immutable compiled bytecode function or top-level script chunk.
type BCProto struct {
	Code          []BCInstr
	Consts        []bcVal
	Strings       []string
	Switches      []BCSwitchTable
	Records       []BCRecordSpec
	Formats       [][]string
	QualRecvs     []token.StringID
	Captures      []BCCaptureSpec
	TopLevelSlots []BCTopLevelSlot
	RecSlots      []uint16
	ParamSym      token.StringID
	SelfSym       token.StringID
	BodyIR        ir.InstrID
	Closed        bool
	MaxLocals     uint16
	MaxStack      uint16
	ParamSlot     uint16
	SelfSlot      uint16
	// Multi-arg direct-call fast path for curried chains `fn p0 -> fn p1 -> ... -> body`.
	FastArity  int
	FastProto  *BCProto
	ParamSlots []uint16
	// Singleton holds a pre-allocated immutable ClosureVal for closed zero-capture
	// non-recursive lambdas (SelfSym == NoString), avoiding per-iteration OpClosure allocs.
	Singleton *ClosureVal
	// NeedsLocalClear indicates whether call entry must zero the local frame
	// (e.g. boxed mutable locals, nested closures, dispose/finally handlers, or top-level slots).
	NeedsLocalClear bool
}

// BCProgram holds all compiled bytecode prototypes for an ir.Program.
type BCProgram struct {
	Protos  []*BCProto
	Strings *token.StringTable
}

type bcLocal struct {
	sym        token.StringID
	slot       uint16
	unboxedMut bool
}

type bcCompiler struct {
	prog          *ir.Program
	bc            *BCProgram
	mutatedFields map[token.StringID]bool
	symNames      []string
}

type protoCompiler struct {
	root         *bcCompiler
	parent       *protoCompiler
	proto        *BCProto
	isTopLevel   bool
	locals       []bcLocal
	capMap       map[token.StringID]uint16
	forwardRecs  map[token.StringID]int
	escapedSyms  map[token.StringID]bool
	nextSlot     uint16
	handlerDepth int
	constIndex   map[bcVal]uint32
	strIndex     map[string]uint32
}

// collectProgramMeta computes mutated record fields and record field name caches
// in a single pass over prog.Instrs so RefreshProgram and CompileBytecode share them.
func collectProgramMeta(prog *ir.Program) (map[token.StringID]bool, []string) {
	if prog == nil {
		return nil, nil
	}
	mutatedFields := prog.ComputeMutatedFields()
	if prog.Strings == nil {
		return mutatedFields, nil
	}
	var symNames []string
	for _, ins := range prog.Instrs {
		if ins.Kind == ir.IRAlloc && ins.SubOp == ir.AllocRecord {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				fID := token.StringID(prog.Extra[ins.Arg0+i])
				if fID == token.NoString {
					continue
				}
				if int(fID) >= len(symNames) {
					need := int(fID) + 1
					if capHint := prog.Strings.Len() + 1; capHint > need {
						need = capHint
					}
					ns := make([]string, need)
					copy(ns, symNames)
					symNames = ns
				}
				if symNames[fID] == "" {
					symNames[fID] = prog.Strings.String(fID)
				}
			}
		}
	}
	return mutatedFields, symNames
}

// CompileBytecode lowers a flat 10-opcode ir.Program into an immutable BCProgram.
func CompileBytecode(prog *ir.Program) *BCProgram {
	if prog == nil || prog.Root == ir.NoInstr || len(prog.Instrs) == 0 {
		return nil
	}
	mutatedFields, symNames := collectProgramMeta(prog)
	return compileBytecodeWithMeta(prog, mutatedFields, symNames)
}

func compileBytecodeWithMeta(prog *ir.Program, mutatedFields map[token.StringID]bool, symNames []string) *BCProgram {
	if prog == nil || prog.Root == ir.NoInstr || len(prog.Instrs) == 0 {
		return nil
	}
	bc := &BCProgram{
		Strings: prog.Strings,
	}
	c := &bcCompiler{
		prog:          prog,
		bc:            bc,
		mutatedFields: mutatedFields,
		symNames:      symNames,
	}

	entryProto := &BCProto{
		ParamSlot: bcNoSlot,
		SelfSlot:  bcNoSlot,
		BodyIR:    prog.Root,
	}
	bc.Protos = append(bc.Protos, entryProto)
	pc := &protoCompiler{
		root:       c,
		proto:      entryProto,
		isTopLevel: true,
	}
	pc.scanEscaped(prog.Root)
	pc.compileNode(prog.Root, false)
	pc.emit(BCInstr{Op: OpReturn})
	entryProto.MaxLocals = pc.nextSlot
	peepholeOptimize(entryProto, true)
	entryProto.MaxStack = computeMaxStack(entryProto)
	return bc
}

func (pc *protoCompiler) scanEscaped(rootID ir.InstrID) {
	prog := pc.root.prog
	visited := make([]bool, len(prog.Instrs))
	var walk func(id ir.InstrID)
	walk = func(id ir.InstrID) {
		if id == ir.NoInstr || int(id) >= len(prog.Instrs) || visited[id] {
			return
		}
		visited[id] = true
		ins := prog.Instrs[id]
		switch ins.Kind {
		case ir.IRFn:
			for i := uint32(0); i < ins.Aux; i++ {
				if pc.escapedSyms == nil {
					pc.escapedSyms = make(map[token.StringID]bool, 8)
				}
				pc.escapedSyms[token.StringID(prog.Extra[ins.Arg1+i])] = true
			}
			if ins.Flags&ir.IRFlagClosed == 0 {
				if pc.escapedSyms == nil {
					pc.escapedSyms = make(map[token.StringID]bool, 8)
				}
				collectUnclosedBodyRefs(prog, ir.InstrID(ins.Arg0), token.StringID(ins.Data), token.NoString, pc.escapedSyms)
			}
			return
		case ir.IRLet, ir.IRApp:
			walk(ir.InstrID(ins.Arg0))
			walk(ir.InstrID(ins.Arg1))
		case ir.IRSwitch:
			walk(ir.InstrID(ins.Arg0))
			walk(ir.InstrID(ins.Aux))
			count := uint32(ins.Data)
			for i := uint32(0); i < count; i++ {
				walk(ir.InstrID(prog.Extra[ins.Arg1+i*2+1]))
			}
		case ir.IRPrim:
			switch ins.SubOp {
			case ir.PrimSeqBlock:
				for i := uint32(0); i < ins.Arg1; i++ {
					walk(ir.InstrID(prog.Extra[ins.Arg0+i]))
				}
			case ir.PrimSprintf:
				for i := uint32(0); i < ins.Arg1; i += 2 {
					walk(ir.InstrID(prog.Extra[ins.Arg0+i]))
				}
			case ir.PrimNeg, ir.PrimNot, ir.PrimRaise, ir.PrimSeqGen:
				walk(ir.InstrID(ins.Arg0))
			default:
				walk(ir.InstrID(ins.Arg0))
				walk(ir.InstrID(ins.Arg1))
			}
		case ir.IRAlloc:
			switch ins.SubOp {
			case ir.AllocTuple, ir.AllocArray, ir.AllocList:
				for i := uint32(0); i < ins.Arg1; i++ {
					walk(ir.InstrID(prog.Extra[ins.Arg0+i]))
				}
			case ir.AllocRecord:
				if ins.Flags != 0 {
					walk(ir.InstrID(ins.Aux))
				}
				for i := uint32(0); i < ins.Arg1; i += 2 {
					walk(ir.InstrID(prog.Extra[ins.Arg0+i+1]))
				}
			case ir.AllocADT:
				walk(ir.InstrID(ins.Arg0))
			}
		case ir.IRLoad:
			walk(ir.InstrID(ins.Arg0))
			if ins.SubOp == ir.LoadADTPayload && ins.Arg1 != 0 && ir.InstrID(ins.Arg1) != ir.NoInstr {
				walk(ir.InstrID(ins.Arg1))
			}
		case ir.IRStore:
			if ins.SubOp == ir.StoreVar {
				walk(ir.InstrID(ins.Arg1))
			} else {
				walk(ir.InstrID(ins.Arg0))
				walk(ir.InstrID(ins.Arg1))
				if ins.SubOp == ir.StoreArrayElem {
					walk(ir.InstrID(ins.Aux))
				}
			}
		}
	}
	walk(rootID)
}

func (pc *protoCompiler) isEscaped(sym token.StringID) bool {
	return pc.escapedSyms != nil && pc.escapedSyms[sym]
}

// collectUnclosedBodyRefs walks rootID (descending into nested unclosed IRFn
// bodies and collecting explicit captures of nested closed IRFns) and adds all
// referenced variable symbols (except skipParam/skipSelf) to out.
func collectUnclosedBodyRefs(prog *ir.Program, rootID ir.InstrID, skipParam, skipSelf token.StringID, out map[token.StringID]bool) {
	if rootID == ir.NoInstr || int(rootID) >= len(prog.Instrs) {
		return
	}
	visited := make([]bool, len(prog.Instrs))
	var walk func(id ir.InstrID)
	walk = func(id ir.InstrID) {
		if id == ir.NoInstr || int(id) >= len(prog.Instrs) || visited[id] {
			return
		}
		visited[id] = true
		ins := prog.Instrs[id]
		switch ins.Kind {
		case ir.IRVar:
			sym := token.StringID(ins.Data)
			if sym != token.NoString && sym != skipParam && sym != skipSelf {
				out[sym] = true
			}
		case ir.IRFn:
			for i := uint32(0); i < ins.Aux; i++ {
				sym := token.StringID(prog.Extra[ins.Arg1+i])
				if sym != token.NoString && sym != skipParam && sym != skipSelf {
					out[sym] = true
				}
			}
			if ins.Flags&ir.IRFlagClosed == 0 {
				// Descend into nested unclosed IRFn so transitively captured mutable
				// locals in outer scopes are still marked escaped / captured.
				walk(ir.InstrID(ins.Arg0))
			}
		case ir.IRLet, ir.IRApp:
			walk(ir.InstrID(ins.Arg0))
			walk(ir.InstrID(ins.Arg1))
		case ir.IRSwitch:
			walk(ir.InstrID(ins.Arg0))
			walk(ir.InstrID(ins.Aux))
			count := uint32(ins.Data)
			for i := uint32(0); i < count; i++ {
				walk(ir.InstrID(prog.Extra[ins.Arg1+i*2+1]))
			}
		case ir.IRPrim:
			switch ins.SubOp {
			case ir.PrimSeqBlock:
				for i := uint32(0); i < ins.Arg1; i++ {
					walk(ir.InstrID(prog.Extra[ins.Arg0+i]))
				}
			case ir.PrimSprintf:
				for i := uint32(0); i < ins.Arg1; i += 2 {
					walk(ir.InstrID(prog.Extra[ins.Arg0+i]))
				}
			case ir.PrimNeg, ir.PrimNot, ir.PrimRaise, ir.PrimSeqGen:
				walk(ir.InstrID(ins.Arg0))
			default:
				walk(ir.InstrID(ins.Arg0))
				walk(ir.InstrID(ins.Arg1))
			}
		case ir.IRAlloc:
			switch ins.SubOp {
			case ir.AllocTuple, ir.AllocArray, ir.AllocList:
				for i := uint32(0); i < ins.Arg1; i++ {
					walk(ir.InstrID(prog.Extra[ins.Arg0+i]))
				}
			case ir.AllocRecord:
				if ins.Flags != 0 {
					walk(ir.InstrID(ins.Aux))
				}
				for i := uint32(0); i < ins.Arg1; i += 2 {
					walk(ir.InstrID(prog.Extra[ins.Arg0+i+1]))
				}
			case ir.AllocADT:
				walk(ir.InstrID(ins.Arg0))
			}
		case ir.IRLoad:
			walk(ir.InstrID(ins.Arg0))
			if ins.SubOp == ir.LoadADTPayload && ins.Arg1 != 0 && ir.InstrID(ins.Arg1) != ir.NoInstr {
				walk(ir.InstrID(ins.Arg1))
			}
		case ir.IRStore:
			if ins.SubOp == ir.StoreVar {
				sym := token.StringID(ins.Data)
				if sym != token.NoString && sym != skipParam && sym != skipSelf {
					out[sym] = true
				}
				walk(ir.InstrID(ins.Arg1))
			} else {
				walk(ir.InstrID(ins.Arg0))
				walk(ir.InstrID(ins.Arg1))
				if ins.SubOp == ir.StoreArrayElem {
					walk(ir.InstrID(ins.Aux))
				}
			}
		}
	}
	walk(rootID)
}

func (c *bcCompiler) symName(id token.StringID) string {
	if int(id) < len(c.symNames) && c.symNames[id] != "" {
		return c.symNames[id]
	}
	if c.prog.Strings != nil && id != token.NoString {
		return c.prog.Strings.String(id)
	}
	return ""
}

func (pc *protoCompiler) emit(ins BCInstr) int {
	idx := len(pc.proto.Code)
	pc.proto.Code = append(pc.proto.Code, ins)
	return idx
}

func (pc *protoCompiler) currentPC() uint32 {
	return uint32(len(pc.proto.Code))
}

func (pc *protoCompiler) addConst(v bcVal) uint32 {
	if v.kind != bcBoxed {
		if pc.constIndex == nil {
			pc.constIndex = make(map[bcVal]uint32, 16)
		}
		if idx, ok := pc.constIndex[v]; ok {
			return idx
		}
		idx := uint32(len(pc.proto.Consts))
		pc.proto.Consts = append(pc.proto.Consts, v)
		pc.constIndex[v] = idx
		return idx
	}
	if _, ok := v.obj.(StringVal); ok {
		if pc.constIndex == nil {
			pc.constIndex = make(map[bcVal]uint32, 16)
		}
		if idx, ok := pc.constIndex[v]; ok {
			return idx
		}
		idx := uint32(len(pc.proto.Consts))
		pc.proto.Consts = append(pc.proto.Consts, v)
		pc.constIndex[v] = idx
		return idx
	}
	idx := uint32(len(pc.proto.Consts))
	pc.proto.Consts = append(pc.proto.Consts, v)
	return idx
}

func (pc *protoCompiler) addString(s string) uint32 {
	if pc.strIndex == nil {
		pc.strIndex = make(map[string]uint32, 8)
	}
	if idx, ok := pc.strIndex[s]; ok {
		return idx
	}
	idx := uint32(len(pc.proto.Strings))
	pc.proto.Strings = append(pc.proto.Strings, s)
	pc.strIndex[s] = idx
	return idx
}

func (pc *protoCompiler) allocSlot(sym token.StringID) uint16 {
	return pc.allocSlotMut(sym, false, false)
}

func (pc *protoCompiler) allocSlotMut(sym token.StringID, unboxedMut bool, topMut bool) uint16 {
	slot := pc.nextSlot
	pc.nextSlot++
	if sym != token.NoString {
		pc.locals = append(pc.locals, bcLocal{sym: sym, slot: slot, unboxedMut: unboxedMut})
		if pc.isTopLevel {
			pc.proto.TopLevelSlots = append(pc.proto.TopLevelSlots, BCTopLevelSlot{Slot: slot, Sym: sym, Mutable: topMut})
		}
	}
	return slot
}

func (pc *protoCompiler) resolveLocalInfo(sym token.StringID) (uint16, bool, bool) {
	if sym == token.NoString {
		return bcNoSlot, false, false
	}
	for i := len(pc.locals) - 1; i >= 0; i-- {
		if pc.locals[i].sym == sym {
			return pc.locals[i].slot, pc.locals[i].unboxedMut, true
		}
	}
	return bcNoSlot, false, false
}

func (pc *protoCompiler) resolveLocal(sym token.StringID) (uint16, bool) {
	slot, _, ok := pc.resolveLocalInfo(sym)
	return slot, ok
}

func (pc *protoCompiler) resolveCapture(sym token.StringID) (uint16, bool) {
	if sym == token.NoString || pc.capMap == nil {
		return bcNoSlot, false
	}
	idx, ok := pc.capMap[sym]
	return idx, ok
}

func (pc *protoCompiler) isForwardRec(sym token.StringID) bool {
	return pc.forwardRecs != nil && pc.forwardRecs[sym] > 0
}

func (pc *protoCompiler) pushForwardRec(sym token.StringID) {
	if sym == token.NoString {
		return
	}
	if pc.forwardRecs == nil {
		pc.forwardRecs = make(map[token.StringID]int, 4)
	}
	pc.forwardRecs[sym]++
}

func (pc *protoCompiler) popForwardRec(sym token.StringID) {
	if sym == token.NoString || pc.forwardRecs == nil {
		return
	}
	if pc.forwardRecs[sym] <= 1 {
		delete(pc.forwardRecs, sym)
	} else {
		pc.forwardRecs[sym]--
	}
}

func (pc *protoCompiler) compileNode(id ir.InstrID, tailPos bool) {
	prog := pc.root.prog
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		pc.emit(BCInstr{Op: OpPushUnit})
		return
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst:
		switch ins.SubOp {
		case ir.ConstUnit:
			pc.emit(BCInstr{Op: OpPushUnit})
		case ir.ConstBool:
			idx := pc.addConst(bcFromBool(ins.Data != 0))
			pc.emit(BCInstr{Op: OpConst, B: idx})
		case ir.ConstInt:
			idx := pc.addConst(bcFromInt(int64(ins.Data)))
			pc.emit(BCInstr{Op: OpConst, B: idx})
		case ir.ConstFloat:
			idx := pc.addConst(bcFromFloat(math.Float64frombits(ins.Data)))
			pc.emit(BCInstr{Op: OpConst, B: idx})
		case ir.ConstString:
			idx := pc.addConst(bcVal{kind: bcBoxed, obj: StringVal{V: prog.Strings.String(token.StringID(ins.Data))}})
			pc.emit(BCInstr{Op: OpConst, B: idx})
		default:
			pc.emit(BCInstr{Op: OpPushUnit})
		}

	case ir.IRVar:
		sym := token.StringID(ins.Data)
		if slot, ok := pc.resolveLocal(sym); ok {
			pc.emit(BCInstr{Op: OpGetLocal, A: slot})
		} else if capIdx, ok := pc.resolveCapture(sym); ok {
			pc.emit(BCInstr{Op: OpGetCapture, A: capIdx})
		} else {
			pc.emit(BCInstr{Op: OpGetGlobal, B: uint32(sym)})
		}

	case ir.IRLet:
		pc.compileLet(ins, tailPos)

	case ir.IRFn:
		pc.compileFn(id, token.NoString)

	case ir.IRApp:
		pc.compileApp(ins, tailPos)

	case ir.IRSwitch:
		pc.compileSwitch(ins, tailPos)

	case ir.IRPrim:
		pc.compilePrim(ins, tailPos)

	case ir.IRAlloc:
		pc.compileAlloc(ins)

	case ir.IRLoad:
		pc.compileLoad(ins)

	case ir.IRStore:
		pc.compileStore(ins)

	default:
		pc.emit(BCInstr{Op: OpPushUnit})
	}
}

func (pc *protoCompiler) compileLet(ins ir.IRInstr, tailPos bool) {
	prog := pc.root.prog
	sym := token.StringID(ins.Data)
	isRec := ins.Flags&ir.IRFlagRec != 0
	isMut := ins.Flags&ir.IRFlagMutable != 0
	isDispose := ins.Flags&ir.IRFlagDispose != 0
	hasBody := ir.InstrID(ins.Arg1) != ir.NoInstr

	var chainedRecs []token.StringID
	if isRec && hasBody {
		cur := ir.InstrID(ins.Arg1)
		for cur != ir.NoInstr && int(cur) < len(prog.Instrs) {
			next := prog.Instrs[cur]
			if next.Kind == ir.IRLet && next.Flags&ir.IRFlagRec != 0 {
				ns := token.StringID(next.Data)
				if ns != token.NoString {
					pc.pushForwardRec(ns)
					chainedRecs = append(chainedRecs, ns)
				}
				cur = ir.InstrID(next.Arg1)
				continue
			}
			break
		}
	}

	rhsID := ir.InstrID(ins.Arg0)
	if isRec && sym != token.NoString && rhsID != ir.NoInstr && int(rhsID) < len(prog.Instrs) && prog.Instrs[rhsID].Kind == ir.IRFn {
		pc.compileFn(rhsID, sym)
	} else {
		pc.compileNode(rhsID, false)
	}

	for _, ns := range chainedRecs {
		pc.popForwardRec(ns)
	}

	localMark := len(pc.locals)
	if sym == token.NoString {
		if hasBody {
			if isDispose {
				slot := pc.allocSlot(token.NoString)
				pc.emit(BCInstr{Op: OpSetLocal, A: slot})
				pc.emit(BCInstr{Op: OpPushDispose, A: slot})
				pc.handlerDepth++
				pc.compileNode(ir.InstrID(ins.Arg1), false)
				pc.handlerDepth--
				pc.emit(BCInstr{Op: OpPopDispose, A: slot})
			} else {
				pc.emit(BCInstr{Op: OpPop})
				pc.compileNode(ir.InstrID(ins.Arg1), tailPos)
			}
		}
		return
	}

	unboxedMut := isMut && !isRec && !isDispose && !pc.isEscaped(sym)
	slot := pc.allocSlotMut(sym, unboxedMut, isMut && unboxedMut)
	if isRec {
		pc.proto.RecSlots = append(pc.proto.RecSlots, slot)
		if isMut {
			pc.emit(BCInstr{Op: OpSetRecLocal, A: slot, B: uint32(sym), Flags: 1})
		} else {
			pc.emit(BCInstr{Op: OpSetRecLocal, A: slot, B: uint32(sym)})
		}
	} else if isMut && !unboxedMut {
		pc.emit(BCInstr{Op: OpSetMutLocal, A: slot})
	} else {
		pc.emit(BCInstr{Op: OpSetLocal, A: slot})
	}

	if hasBody {
		if isDispose {
			pc.emit(BCInstr{Op: OpPushDispose, A: slot})
			pc.handlerDepth++
			pc.compileNode(ir.InstrID(ins.Arg1), false)
			pc.handlerDepth--
			pc.emit(BCInstr{Op: OpPopDispose, A: slot})
		} else {
			pc.compileNode(ir.InstrID(ins.Arg1), tailPos)
		}
		if !(isRec && pc.isBlockRecChain(ir.InstrID(ins.Arg1))) {
			pc.locals = pc.locals[:localMark]
		}
	} else {
		pc.emit(BCInstr{Op: OpGetLocal, A: slot})
	}
}

func (pc *protoCompiler) isBlockRecChain(id ir.InstrID) bool {
	prog := pc.root.prog
	cur := id
	for cur != ir.NoInstr && int(cur) < len(prog.Instrs) {
		ins := prog.Instrs[cur]
		if ins.Kind != ir.IRLet || ins.Flags&ir.IRFlagRec == 0 {
			return false
		}
		if ir.InstrID(ins.Arg1) == ir.NoInstr {
			return true
		}
		cur = ir.InstrID(ins.Arg1)
	}
	return false
}

func (pc *protoCompiler) compileFn(fnID ir.InstrID, selfSym token.StringID) {
	prog := pc.root.prog
	ins := prog.Instrs[fnID]
	paramSym := token.StringID(ins.Data)
	bodyID := ir.InstrID(ins.Arg0)
	closed := ins.Flags&ir.IRFlagClosed != 0

	var capSyms []token.StringID
	if ins.Aux > 0 {
		capSyms = make([]token.StringID, ins.Aux)
		for i := uint32(0); i < ins.Aux; i++ {
			capSyms[i] = token.StringID(prog.Extra[ins.Arg1+i])
		}
	} else if !closed {
		capSyms = pc.collectUnclosedCaptures(bodyID, paramSym, selfSym)
	}

	childProto := &BCProto{
		ParamSym:  paramSym,
		SelfSym:   selfSym,
		BodyIR:    bodyID,
		Closed:    closed,
		ParamSlot: bcNoSlot,
		SelfSlot:  bcNoSlot,
	}
	protoIdx := uint32(len(pc.root.bc.Protos))
	pc.root.bc.Protos = append(pc.root.bc.Protos, childProto)

	child := &protoCompiler{
		root:   pc.root,
		parent: pc,
		proto:  childProto,
	}

	if len(capSyms) > 0 {
		child.capMap = make(map[token.StringID]uint16, len(capSyms))
		childProto.Captures = make([]BCCaptureSpec, len(capSyms))
		for i, cSym := range capSyms {
			child.capMap[cSym] = uint16(i)
			if slot, ok := pc.resolveLocal(cSym); ok {
				childProto.Captures[i] = BCCaptureSpec{Kind: CaptureLocal, Index: slot, Sym: cSym}
			} else if capIdx, ok := pc.resolveCapture(cSym); ok {
				childProto.Captures[i] = BCCaptureSpec{Kind: CaptureUpvalue, Index: capIdx, Sym: cSym}
			} else if pc.isForwardRec(cSym) {
				childProto.Captures[i] = BCCaptureSpec{Kind: CaptureForward, Sym: cSym}
			} else {
				childProto.Captures[i] = BCCaptureSpec{Kind: CaptureGlobal, Sym: cSym}
			}
		}
	}

	if selfSym != token.NoString {
		childProto.SelfSlot = child.allocSlot(selfSym)
	}
	if paramSym != token.NoString {
		childProto.ParamSlot = child.allocSlot(paramSym)
	}

	child.scanEscaped(bodyID)
	child.compileNode(bodyID, true)
	child.emit(BCInstr{Op: OpReturn})
	childProto.MaxLocals = child.nextSlot
	peepholeOptimize(childProto, false)
	childProto.MaxStack = computeMaxStack(childProto)

	// Compile a flat multi-argument fast-path prototype for curried chains
	// `fn p0 -> fn p1 -> ... -> body` (arity 2..8) so saturated calls avoid
	// allocating intermediate closures and frames.
	if closed {
		params := []token.StringID{paramSym}
		curBody := bodyID
		for len(params) < 8 && curBody != ir.NoInstr && int(curBody) < len(prog.Instrs) {
			nextIns := prog.Instrs[curBody]
			if nextIns.Kind != ir.IRFn || nextIns.Flags&ir.IRFlagClosed == 0 {
				break
			}
			params = append(params, token.StringID(nextIns.Data))
			curBody = ir.InstrID(nextIns.Arg0)
		}
		if len(params) >= 2 {
			fastProto := &BCProto{
				ParamSym:   paramSym,
				SelfSym:    selfSym,
				BodyIR:     curBody,
				Closed:     true,
				ParamSlot:  bcNoSlot,
				SelfSlot:   bcNoSlot,
				Captures:   childProto.Captures,
				ParamSlots: make([]uint16, len(params)),
			}
			fastComp := &protoCompiler{
				root:   pc.root,
				parent: pc,
				proto:  fastProto,
				capMap: child.capMap,
			}
			if selfSym != token.NoString {
				fastProto.SelfSlot = fastComp.allocSlot(selfSym)
			}
			for i, pSym := range params {
				if pSym != token.NoString {
					fastProto.ParamSlots[i] = fastComp.allocSlot(pSym)
				} else {
					fastProto.ParamSlots[i] = bcNoSlot
				}
			}
			fastComp.scanEscaped(curBody)
			fastComp.compileNode(curBody, true)
			fastComp.emit(BCInstr{Op: OpReturn})
			fastProto.MaxLocals = fastComp.nextSlot
			peepholeOptimize(fastProto, false)
			fastProto.MaxStack = computeMaxStack(fastProto)
			childProto.FastArity = len(params)
			childProto.FastProto = fastProto
		}
	}

	if closed && len(childProto.Captures) == 0 && selfSym == token.NoString {
		childProto.Singleton = &ClosureVal{
			Param:  childProto.ParamSym,
			Body:   childProto.BodyIR,
			Closed: true,
			Proto:  childProto,
		}
	}

	pc.emit(BCInstr{Op: OpClosure, B: protoIdx})
}

func (pc *protoCompiler) collectUnclosedCaptures(bodyID ir.InstrID, paramSym, selfSym token.StringID) []token.StringID {
	refs := make(map[token.StringID]bool, 8)
	collectUnclosedBodyRefs(pc.root.prog, bodyID, paramSym, selfSym, refs)
	if len(refs) == 0 {
		return nil
	}
	seen := make(map[token.StringID]bool, len(refs))
	var out []token.StringID
	add := func(sym token.StringID) {
		if sym == token.NoString || sym == paramSym || sym == selfSym || seen[sym] || !refs[sym] {
			return
		}
		seen[sym] = true
		out = append(out, sym)
	}
	for i := len(pc.locals) - 1; i >= 0; i-- {
		add(pc.locals[i].sym)
	}
	for _, spec := range pc.proto.Captures {
		add(spec.Sym)
	}
	return out
}

func (pc *protoCompiler) compileApp(ins ir.IRInstr, tailPos bool) {
	prog := pc.root.prog
	var argIDs [8]ir.InstrID
	nArgs := 1
	argIDs[0] = ir.InstrID(ins.Arg1)
	headID := ir.InstrID(ins.Arg0)
	for nArgs < len(argIDs) && int(headID) < len(prog.Instrs) && prog.Instrs[headID].Kind == ir.IRApp {
		h := prog.Instrs[headID]
		argIDs[nArgs] = ir.InstrID(h.Arg1)
		nArgs++
		headID = ir.InstrID(h.Arg0)
	}
	for l, r := 0, nArgs-1; l < r; l, r = l+1, r-1 {
		argIDs[l], argIDs[r] = argIDs[r], argIDs[l]
	}

	pc.compileNode(headID, false)
	for i := 0; i < nArgs; i++ {
		pc.compileNode(argIDs[i], false)
	}

	isTail := tailPos && pc.handlerDepth == 0 && (ins.Flags&ir.IRFlagTailCall != 0)
	if isTail {
		pc.emit(BCInstr{Op: OpTailCall, A: uint16(nArgs)})
	} else {
		pc.emit(BCInstr{Op: OpCall, A: uint16(nArgs)})
	}
}

func (pc *protoCompiler) compileSwitch(ins ir.IRInstr, tailPos bool) {
	prog := pc.root.prog
	count := uint32(ins.Data)
	pc.compileNode(ir.InstrID(ins.Arg0), false)

	if count == 1 && prog.Extra[ins.Arg1] == 1 {
		thenTarget := ir.InstrID(prog.Extra[ins.Arg1+1])
		elseTarget := ir.InstrID(ins.Aux)
		jfIdx := pc.emit(BCInstr{Op: OpJumpIfFalse})
		mark := len(pc.locals)
		pc.compileNode(thenTarget, tailPos)
		pc.locals = pc.locals[:mark]
		jmpEndIdx := pc.emit(BCInstr{Op: OpJump})
		pc.proto.Code[jfIdx].B = pc.currentPC()
		pc.compileNode(elseTarget, tailPos)
		pc.locals = pc.locals[:mark]
		pc.proto.Code[jmpEndIdx].B = pc.currentPC()
		return
	}

	tableIdx := uint32(len(pc.proto.Switches))
	pc.proto.Switches = append(pc.proto.Switches, BCSwitchTable{
		Cases: make([]BCSwitchCase, count),
	})
	pc.emit(BCInstr{Op: OpSwitch, B: tableIdx})

	endJumps := make([]int, 0, count+1)
	mark := len(pc.locals)
	for i := uint32(0); i < count; i++ {
		tag := prog.Extra[ins.Arg1+i*2]
		target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
		pc.proto.Switches[tableIdx].Cases[i] = BCSwitchCase{
			Tag:    tag,
			Target: pc.currentPC(),
		}
		pc.compileNode(target, tailPos)
		pc.locals = pc.locals[:mark]
		endJumps = append(endJumps, pc.emit(BCInstr{Op: OpJump}))
	}

	pc.proto.Switches[tableIdx].Default = pc.currentPC()
	pc.compileNode(ir.InstrID(ins.Aux), tailPos)
	pc.locals = pc.locals[:mark]

	endPC := pc.currentPC()
	for _, jIdx := range endJumps {
		pc.proto.Code[jIdx].B = endPC
	}

	// Optimize large switches (> 4 cases) with sorted binary search or O(1) dense jump table.
	tbl := &pc.proto.Switches[tableIdx]
	if len(tbl.Cases) > 4 {
		slices.SortStableFunc(tbl.Cases, func(a, b BCSwitchCase) int {
			return cmp.Compare(a.Tag, b.Tag)
		})
		// Deduplicate preserving the first case in source order for any repeated tag.
		uniq := tbl.Cases[:0]
		for _, c := range tbl.Cases {
			if len(uniq) > 0 && uniq[len(uniq)-1].Tag == c.Tag {
				continue
			}
			uniq = append(uniq, c)
		}
		tbl.Cases = uniq
		tbl.Sorted = true
		if len(tbl.Cases) > 4 {
			minTag := tbl.Cases[0].Tag
			maxTag := tbl.Cases[len(tbl.Cases)-1].Tag
			span := uint64(maxTag) - uint64(minTag)
			if span <= uint64(len(tbl.Cases))*2 && span <= 4096 {
				jt := make([]uint32, int(span)+1)
				for i := range jt {
					jt[i] = tbl.Default
				}
				for _, c := range tbl.Cases {
					jt[c.Tag-minTag] = c.Target
				}
				tbl.MinTag = minTag
				tbl.JumpTable = jt
			}
		}
	}
}

func (pc *protoCompiler) compilePrim(ins ir.IRInstr, tailPos bool) {
	prog := pc.root.prog
	switch ins.SubOp {
	case ir.PrimSeqBlock:
		if ins.Arg1 == 0 {
			pc.emit(BCInstr{Op: OpPushUnit})
			return
		}
		localMark := len(pc.locals)
		var blockRecs []token.StringID
		for i := uint32(0); i < ins.Arg1; i++ {
			chID := ir.InstrID(prog.Extra[ins.Arg0+i])
			if int(chID) < len(prog.Instrs) {
				ch := prog.Instrs[chID]
				if ch.Kind == ir.IRLet && ch.Flags&ir.IRFlagRec != 0 {
					if s := token.StringID(ch.Data); s != token.NoString {
						pc.pushForwardRec(s)
						blockRecs = append(blockRecs, s)
					}
				}
			}
		}
		for i := uint32(0); i < ins.Arg1-1; i++ {
			ch := ir.InstrID(prog.Extra[ins.Arg0+i])
			pc.compileNode(ch, false)
			pc.emit(BCInstr{Op: OpPop})
		}
		last := ir.InstrID(prog.Extra[ins.Arg0+ins.Arg1-1])
		pc.compileNode(last, tailPos)
		for _, s := range blockRecs {
			pc.popForwardRec(s)
		}
		if !ir.SeqBlockExportsLets(prog, ins) {
			pc.locals = pc.locals[:localMark]
		}
		return

	case ir.PrimWhile:
		loopStart := pc.currentPC()
		pc.compileNode(ir.InstrID(ins.Arg0), false)
		jfIdx := pc.emit(BCInstr{Op: OpJumpIfFalse})
		pc.compileNode(ir.InstrID(ins.Arg1), false)
		pc.emit(BCInstr{Op: OpPop})
		pc.emit(BCInstr{Op: OpJump, B: loopStart})
		pc.proto.Code[jfIdx].B = pc.currentPC()
		pc.emit(BCInstr{Op: OpPushUnit})
		return

	case ir.PrimForTo:
		varSym := token.StringID(ins.Data)
		if int(ins.Arg0) < len(prog.Instrs) {
			rIns := prog.Instrs[ins.Arg0]
			if rIns.Kind == ir.IRPrim && rIns.SubOp == ir.PrimRange {
				pc.compileNode(ir.InstrID(rIns.Arg0), false)
				pc.compileNode(ir.InstrID(rIns.Arg1), false)
				mark := len(pc.locals)
				varSlot := pc.allocSlot(varSym)
				var downto uint8
				if ins.Flags != 0 || rIns.Flags != 0 {
					downto = 1
				}
				initIdx := pc.emit(BCInstr{Op: OpForIntInit, Flags: downto, A: varSlot})
				bodyStart := pc.currentPC()
				pc.compileNode(ir.InstrID(ins.Arg1), false)
				pc.emit(BCInstr{Op: OpPop})
				pc.emit(BCInstr{Op: OpForIntStep, A: varSlot, B: bodyStart})
				pc.proto.Code[initIdx].B = pc.currentPC()
				pc.locals = pc.locals[:mark]
				pc.emit(BCInstr{Op: OpPushUnit})
				return
			}
		}
		pc.compileForIter(ins)
		return

	case ir.PrimForIn:
		pc.compileForIter(ins)
		return

	case ir.PrimTryWith:
		exnSym := token.StringID(ins.Data)
		exnSlot := bcNoSlot
		if exnSym != token.NoString {
			exnSlot = pc.nextSlot
			pc.nextSlot++
		}

		pushIdx := pc.emit(BCInstr{Op: OpPushTry, A: exnSlot})
		pc.handlerDepth++
		bodyMark := len(pc.locals)
		pc.compileNode(ir.InstrID(ins.Arg0), false)
		pc.locals = pc.locals[:bodyMark]
		pc.handlerDepth--
		pc.emit(BCInstr{Op: OpPopTry})
		jmpEndIdx := pc.emit(BCInstr{Op: OpJump})

		pc.proto.Code[pushIdx].B = pc.currentPC()
		handlerMark := len(pc.locals)
		if exnSym != token.NoString {
			pc.locals = append(pc.locals, bcLocal{sym: exnSym, slot: exnSlot})
		}
		pc.compileNode(ir.InstrID(ins.Arg1), tailPos)
		pc.locals = pc.locals[:handlerMark]
		pc.proto.Code[jmpEndIdx].B = pc.currentPC()
		return

	case ir.PrimTryFinally:
		var disposeFlags uint8
		disposeSlot := bcNoSlot
		if ins.Flags&ir.IRFlagDispose != 0 {
			disposeFlags = 3
			if int(ins.Arg1) < len(prog.Instrs) {
				sym := token.StringID(prog.Instrs[ins.Arg1].Data)
				if slot, ok := pc.resolveLocal(sym); ok {
					disposeFlags = 1
					disposeSlot = slot
				} else if capIdx, ok := pc.resolveCapture(sym); ok {
					disposeFlags = 2
					disposeSlot = capIdx
				}
			}
		}
		pushIdx := pc.emit(BCInstr{Op: OpPushFinally, Flags: disposeFlags, A: disposeSlot})
		pc.handlerDepth++
		pc.compileNode(ir.InstrID(ins.Arg0), false)
		pc.handlerDepth--
		pc.emit(BCInstr{Op: OpEnterFinallyNormal})
		pc.proto.Code[pushIdx].B = pc.currentPC()
		pc.compileNode(ir.InstrID(ins.Arg1), false)
		pc.emit(BCInstr{Op: OpEndFinally, Flags: disposeFlags, A: disposeSlot})
		return

	case ir.PrimRaise:
		pc.compileNode(ir.InstrID(ins.Arg0), false)
		pc.emit(BCInstr{Op: OpRaise})
		return

	case ir.PrimSeqGen:
		pc.compileNode(ir.InstrID(ins.Arg0), tailPos)
		return

	case ir.PrimSprintf:
		specs := make([]string, 0, ins.Arg1/2)
		for i := uint32(0); i+1 < ins.Arg1; i += 2 {
			valID := ir.InstrID(prog.Extra[ins.Arg0+i])
			specID := token.StringID(prog.Extra[ins.Arg0+i+1])
			pc.compileNode(valID, false)
			if specID == token.NoString {
				specs = append(specs, "")
			} else {
				specs = append(specs, prog.Strings.String(specID))
			}
		}
		fmtIdx := uint32(len(pc.proto.Formats))
		pc.proto.Formats = append(pc.proto.Formats, specs)
		pc.emit(BCInstr{Op: OpSprintf, B: fmtIdx})
		return

	case ir.PrimNeg:
		pc.compileNode(ir.InstrID(ins.Arg0), false)
		pc.emit(BCInstr{Op: OpNeg})
		return

	case ir.PrimNot:
		pc.compileNode(ir.InstrID(ins.Arg0), false)
		pc.emit(BCInstr{Op: OpNot})
		return
	}

	pc.compileNode(ir.InstrID(ins.Arg0), false)
	pc.compileNode(ir.InstrID(ins.Arg1), false)
	var op BCOp
	switch ins.SubOp {
	case ir.PrimAdd:
		op = OpAdd
	case ir.PrimSub:
		op = OpSub
	case ir.PrimMul:
		op = OpMul
	case ir.PrimDiv:
		op = OpDiv
	case ir.PrimMod:
		op = OpMod
	case ir.PrimEq:
		op = OpEq
	case ir.PrimNeq:
		op = OpNeq
	case ir.PrimLt:
		op = OpLt
	case ir.PrimLe:
		op = OpLe
	case ir.PrimGt:
		op = OpGt
	case ir.PrimGe:
		op = OpGe
	case ir.PrimAnd:
		op = OpAnd
	case ir.PrimOr:
		op = OpOr
	case ir.PrimCons:
		op = OpCons
	case ir.PrimAppend:
		op = OpAppend
	case ir.PrimRange:
		op = OpRange
	default:
		pc.emit(BCInstr{Op: OpPop})
		pc.emit(BCInstr{Op: OpPop})
		pc.emit(BCInstr{Op: OpPushUnit})
		return
	}
	pc.emit(BCInstr{Op: op, Flags: ins.Flags})
}

func (pc *protoCompiler) compileForIter(ins ir.IRInstr) {
	varSym := token.StringID(ins.Data)
	pc.compileNode(ir.InstrID(ins.Arg0), false)
	mark := len(pc.locals)
	varSlot := pc.allocSlot(varSym)
	initIdx := pc.emit(BCInstr{Op: OpForIterInit, A: varSlot})
	bodyStart := pc.currentPC()
	pc.compileNode(ir.InstrID(ins.Arg1), false)
	pc.emit(BCInstr{Op: OpPop})
	pc.emit(BCInstr{Op: OpForIterStep, A: varSlot, B: bodyStart})
	pc.proto.Code[initIdx].B = pc.currentPC()
	pc.locals = pc.locals[:mark]
	pc.emit(BCInstr{Op: OpPushUnit})
}

func (pc *protoCompiler) compileAlloc(ins ir.IRInstr) {
	prog := pc.root.prog
	switch ins.SubOp {
	case ir.AllocTuple:
		for i := uint32(0); i < ins.Arg1; i++ {
			pc.compileNode(ir.InstrID(prog.Extra[ins.Arg0+i]), false)
		}
		pc.emit(BCInstr{Op: OpAllocTuple, A: uint16(ins.Arg1)})

	case ir.AllocArray:
		for i := uint32(0); i < ins.Arg1; i++ {
			pc.compileNode(ir.InstrID(prog.Extra[ins.Arg0+i]), false)
		}
		pc.emit(BCInstr{Op: OpAllocArray, A: uint16(ins.Arg1)})

	case ir.AllocList:
		for i := uint32(0); i < ins.Arg1; i++ {
			pc.compileNode(ir.InstrID(prog.Extra[ins.Arg0+i]), false)
		}
		pc.emit(BCInstr{Op: OpAllocList, A: uint16(ins.Arg1)})

	case ir.AllocRecord:
		hasBase := ins.Flags != 0
		if hasBase {
			pc.compileNode(ir.InstrID(ins.Aux), false)
		}
		nFields := int(ins.Arg1 / 2)
		spec := BCRecordSpec{
			FieldIDs:   make([]token.StringID, nFields),
			FieldNames: make([]string, nFields),
			Immutable:  true,
			HasBase:    hasBase,
		}
		hasMut := len(pc.root.mutatedFields) > 0
		for i := 0; i < nFields; i++ {
			fID := token.StringID(prog.Extra[ins.Arg0+uint32(i*2)])
			valInstr := ir.InstrID(prog.Extra[ins.Arg0+uint32(i*2+1)])
			pc.compileNode(valInstr, false)
			spec.FieldIDs[i] = fID
			spec.FieldNames[i] = pc.root.symName(fID)
			if hasMut && pc.root.mutatedFields[fID] {
				spec.Immutable = false
			}
		}
		if !hasBase && nFields > 8 {
			idx := make(map[token.StringID]int, nFields)
			for i, fID := range spec.FieldIDs {
				if fID != token.NoString {
					idx[fID] = i
				}
			}
			spec.FieldIdx = idx
		}
		recIdx := uint32(len(pc.proto.Records))
		pc.proto.Records = append(pc.proto.Records, spec)
		pc.emit(BCInstr{Op: OpAllocRecord, B: recIdx})

	case ir.AllocADT:
		tag := token.StringID(ins.Data)
		nameIdx := pc.addString(pc.root.symName(tag))
		var hasPayload uint8
		if ir.InstrID(ins.Arg0) != ir.NoInstr {
			pc.compileNode(ir.InstrID(ins.Arg0), false)
			hasPayload = 1
		}
		pc.emit(BCInstr{Op: OpAllocADT, Flags: hasPayload, B: uint32(tag), C: nameIdx})

	default:
		pc.emit(BCInstr{Op: OpPushUnit})
	}
}

func (pc *protoCompiler) compileLoad(ins ir.IRInstr) {
	prog := pc.root.prog
	if ins.SubOp == ir.LoadRecordField && ins.Aux != 0 {
		qualSym := token.StringID(ins.Aux)
		if slot, ok := pc.resolveLocal(qualSym); ok {
			pc.emit(BCInstr{Op: OpGetLocal, A: slot})
			return
		}
		if capIdx, ok := pc.resolveCapture(qualSym); ok {
			pc.emit(BCInstr{Op: OpGetCapture, A: capIdx})
			return
		}
		recvShadowed := false
		var recvIdx uint16
		if int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRVar {
			recvSym := token.StringID(prog.Instrs[ins.Arg0].Data)
			if _, ok := pc.resolveLocal(recvSym); ok {
				recvShadowed = true
			} else if _, ok := pc.resolveCapture(recvSym); ok {
				recvShadowed = true
			} else if recvSym != token.NoString {
				pc.proto.QualRecvs = append(pc.proto.QualRecvs, recvSym)
				recvIdx = uint16(len(pc.proto.QualRecvs))
			}
		}
		if !recvShadowed {
			tryIdx := pc.emit(BCInstr{Op: OpTryLoadQual, A: recvIdx, B: uint32(qualSym)})
			pc.compileNode(ir.InstrID(ins.Arg0), false)
			fID := token.StringID(ins.Data)
			nameIdx := pc.addString(pc.root.symName(fID))
			pc.emit(BCInstr{Op: OpLoadRecordField, B: uint32(fID), C: nameIdx})
			pc.proto.Code[tryIdx].C = pc.currentPC()
			return
		}
	}

	pc.compileNode(ir.InstrID(ins.Arg0), false)
	switch ins.SubOp {
	case ir.LoadTupleElem:
		pc.emit(BCInstr{Op: OpLoadTupleElem, A: uint16(ins.Arg1)})
	case ir.LoadRecordField:
		fID := token.StringID(ins.Data)
		nameIdx := pc.addString(pc.root.symName(fID))
		pc.emit(BCInstr{Op: OpLoadRecordField, B: uint32(fID), C: nameIdx})
	case ir.LoadADTTag:
		pc.emit(BCInstr{Op: OpLoadADTTag})
	case ir.LoadADTPayload:
		if ins.Arg1 != 0 {
			loadIdx := pc.emit(BCInstr{Op: OpLoadADTPayload, Flags: 1, B: uint32(ins.Data)})
			pc.compileNode(ir.InstrID(ins.Arg1), false)
			pc.proto.Code[loadIdx].C = pc.currentPC()
		} else {
			pc.emit(BCInstr{Op: OpLoadADTPayload, B: uint32(ins.Data)})
		}
	case ir.LoadListIsEmpty:
		pc.emit(BCInstr{Op: OpLoadListIsEmpty})
	case ir.LoadListHead:
		pc.emit(BCInstr{Op: OpLoadListHead})
	case ir.LoadListTail:
		pc.emit(BCInstr{Op: OpLoadListTail})
	}
}

func (pc *protoCompiler) compileStore(ins ir.IRInstr) {
	switch ins.SubOp {
	case ir.StoreRecordField:
		pc.compileNode(ir.InstrID(ins.Arg0), false)
		pc.compileNode(ir.InstrID(ins.Arg1), false)
		fID := token.StringID(ins.Data)
		nameIdx := pc.addString(pc.root.symName(fID))
		pc.emit(BCInstr{Op: OpStoreRecordField, B: uint32(fID), C: nameIdx})

	case ir.StoreArrayElem:
		pc.compileNode(ir.InstrID(ins.Arg1), false)
		pc.compileNode(ir.InstrID(ins.Arg0), false)
		pc.compileNode(ir.InstrID(ins.Aux), false)
		pc.emit(BCInstr{Op: OpStoreArrayElem})

	default:
		pc.compileNode(ir.InstrID(ins.Arg1), false)
		sym := token.StringID(ins.Data)
		if slot, unboxed, ok := pc.resolveLocalInfo(sym); ok {
			if unboxed {
				pc.emit(BCInstr{Op: OpStoreLocalDirect, A: slot})
			} else {
				pc.emit(BCInstr{Op: OpStoreLocalVar, A: slot})
			}
		} else if capIdx, ok := pc.resolveCapture(sym); ok {
			pc.emit(BCInstr{Op: OpStoreCaptureVar, A: capIdx})
		} else {
			pc.emit(BCInstr{Op: OpStoreGlobalVar, B: uint32(sym)})
		}
	}
}

func bcCmpOpKind(op BCOp) (uint8, bool) {
	switch op {
	case OpEq:
		return bcCmpEq, true
	case OpNeq:
		return bcCmpNeq, true
	case OpLt:
		return bcCmpLt, true
	case OpLe:
		return bcCmpLe, true
	case OpGt:
		return bcCmpGt, true
	case OpGe:
		return bcCmpGe, true
	default:
		return 0, false
	}
}

// peepholeOptimize fuses adjacent hot bytecode patterns into superinstructions
// while preserving jump targets, remapping all branch PCs, and computing
// p.NeedsLocalClear.
func peepholeOptimize(p *BCProto, isTopLevel bool) {
	code := p.Code
	n := len(code)
	if n == 0 {
		p.NeedsLocalClear = isTopLevel
		return
	}

	isTarget := make([]bool, n+1)
	mark := func(pc uint32) {
		if int(pc) <= n {
			isTarget[pc] = true
		}
	}
	for _, ins := range code {
		switch ins.Op {
		case OpJump, OpJumpIfFalse, OpForIntInit, OpForIntStep, OpForIterInit, OpForIterStep, OpPushTry, OpPushFinally:
			mark(ins.B)
		case OpTryLoadQual:
			mark(ins.C)
		case OpLoadADTPayload:
			if ins.Flags != 0 {
				mark(ins.C)
			}
		case OpSwitch:
			tbl := &p.Switches[ins.B]
			mark(tbl.Default)
			for _, c := range tbl.Cases {
				mark(c.Target)
			}
		}
	}

	canFuse := func(start, length int) bool {
		if start+length > n {
			return false
		}
		for j := start + 1; j < start+length; j++ {
			if isTarget[j] {
				return false
			}
		}
		return true
	}

	pcMap := make([]uint32, n+1)
	out := make([]BCInstr, 0, n)

	for i := 0; i < n; {
		newPC := uint32(len(out))
		pcMap[i] = newPC
		ins0 := code[i]

		// 5-op fusion: OpGetLocal s1, OpGetLocal s2, OpAdd, OpStoreLocalDirect dst, OpPop
		if ins0.Op == OpGetLocal && canFuse(i, 5) {
			ins1, ins2, ins3, ins4 := code[i+1], code[i+2], code[i+3], code[i+4]
			if ins1.Op == OpGetLocal && ins2.Op == OpAdd && ins3.Op == OpStoreLocalDirect && ins4.Op == OpPop {
				out = append(out, BCInstr{
					Op:    OpAddLocalsToLocal,
					Flags: ins2.Flags,
					A:     ins3.A,
					B:     uint32(ins0.A),
					C:     uint32(ins1.A),
				})
				for k := 1; k < 5; k++ {
					pcMap[i+k] = newPC
				}
				i += 5
				continue
			}
		}

		// 4-op fusions: GetLocal + (Const|GetLocal) + Cmp + JumpIfFalse
		if ins0.Op == OpGetLocal && canFuse(i, 4) {
			ins1, ins2, ins3 := code[i+1], code[i+2], code[i+3]
			if cmpKind, ok := bcCmpOpKind(ins2.Op); ok && ins3.Op == OpJumpIfFalse {
				if ins1.Op == OpConst {
					out = append(out, BCInstr{
						Op:    OpCmpLocalConstJumpFalse,
						Flags: cmpKind,
						A:     ins0.A,
						B:     ins1.B,
						C:     ins3.B,
					})
					for k := 1; k < 4; k++ {
						pcMap[i+k] = newPC
					}
					i += 4
					continue
				}
				if ins1.Op == OpGetLocal {
					out = append(out, BCInstr{
						Op:    OpCmpLocalsJumpFalse,
						Flags: cmpKind,
						A:     ins0.A,
						B:     uint32(ins1.A),
						C:     ins3.B,
					})
					for k := 1; k < 4; k++ {
						pcMap[i+k] = newPC
					}
					i += 4
					continue
				}
			}
		}

		// 3-op fusions: GetLocal + (GetLocal|Const) + (Add|Sub|Mul), and GetLocal + LoadADTPayload + SetLocal
		if ins0.Op == OpGetLocal && canFuse(i, 3) {
			ins1, ins2 := code[i+1], code[i+2]
			var binKind uint8
			isBin := false
			switch ins2.Op {
			case OpAdd:
				binKind, isBin = bcBinAdd, true
			case OpSub:
				binKind, isBin = bcBinSub, true
			case OpMul:
				binKind, isBin = bcBinMul, true
			}
			if isBin && ins2.Flags < 64 {
				packedFlags := (ins2.Flags << 2) | binKind
				if ins1.Op == OpGetLocal {
					out = append(out, BCInstr{
						Op:    OpBinOpLocals,
						Flags: packedFlags,
						A:     ins0.A,
						B:     uint32(ins1.A),
					})
					pcMap[i+1] = newPC
					pcMap[i+2] = newPC
					i += 3
					continue
				}
				if ins1.Op == OpConst {
					out = append(out, BCInstr{
						Op:    OpBinOpLocalConst,
						Flags: packedFlags,
						A:     ins0.A,
						B:     ins1.B,
					})
					pcMap[i+1] = newPC
					pcMap[i+2] = newPC
					i += 3
					continue
				}
			}
			if ins1.Op == OpLoadADTPayload && ins1.Flags == 0 && ins2.Op == OpSetLocal {
				out = append(out, BCInstr{
					Op: OpLoadADTPayloadToLocal,
					A:  ins0.A,
					B:  ins1.B,
					C:  uint32(ins2.A),
				})
				pcMap[i+1] = newPC
				pcMap[i+2] = newPC
				i += 3
				continue
			}
		}

		// 2-op fusions: StoreLocalDirect + Pop, and GetLocal + Switch
		if canFuse(i, 2) {
			ins1 := code[i+1]
			if ins0.Op == OpStoreLocalDirect && ins1.Op == OpPop {
				out = append(out, BCInstr{Op: OpStoreLocalDirectPop, A: ins0.A})
				pcMap[i+1] = newPC
				i += 2
				continue
			}
			if ins0.Op == OpGetLocal && ins1.Op == OpSwitch {
				out = append(out, BCInstr{Op: OpSwitchLocal, A: ins0.A, B: ins1.B})
				pcMap[i+1] = newPC
				i += 2
				continue
			}
		}

		// 1-op tail jump-to-return folding
		if ins0.Op == OpJump && int(ins0.B) < n && code[ins0.B].Op == OpReturn {
			out = append(out, BCInstr{Op: OpReturn})
			i++
			continue
		}

		out = append(out, ins0)
		i++
	}
	pcMap[n] = uint32(len(out))

	// Remap all jump targets in emitted instructions and switch tables.
	needsClear := isTopLevel || len(p.TopLevelSlots) > 0 || len(p.RecSlots) > 0
	for i := range out {
		ins := &out[i]
		switch ins.Op {
		case OpJump, OpJumpIfFalse, OpForIntInit, OpForIntStep, OpForIterInit, OpForIterStep, OpPushTry, OpPushFinally:
			ins.B = pcMap[ins.B]
		case OpTryLoadQual, OpCmpLocalConstJumpFalse, OpCmpLocalsJumpFalse:
			ins.C = pcMap[ins.C]
		case OpLoadADTPayload:
			if ins.Flags != 0 {
				ins.C = pcMap[ins.C]
			}
		}
		switch ins.Op {
		case OpClosure, OpStoreLocalVar, OpPushDispose, OpPushFinally, OpSetMutLocal, OpSetRecLocal:
			needsClear = true
		}
	}
	for i := range p.Switches {
		tbl := &p.Switches[i]
		tbl.Default = pcMap[tbl.Default]
		for j := range tbl.Cases {
			tbl.Cases[j].Target = pcMap[tbl.Cases[j].Target]
		}
		for j := range tbl.JumpTable {
			tbl.JumpTable[j] = pcMap[tbl.JumpTable[j]]
		}
	}

	p.Code = out
	p.NeedsLocalClear = needsClear
}

func computeMaxStack(p *BCProto) uint16 {
	n := len(p.Code)
	if n == 0 {
		return 8
	}
	depths := make([]int, n)
	for i := range depths {
		depths[i] = -1
	}
	queue := make([]int, 0, n)
	visit := func(pc int, d int) {
		if pc < 0 || pc >= n {
			return
		}
		if d < 0 {
			d = 0
		}
		if depths[pc] < d {
			depths[pc] = d
			queue = append(queue, pc)
		}
	}
	visit(0, 0)
	maxD := 0
	for head := 0; head < len(queue); head++ {
		pc := queue[head]
		d := depths[pc]
		if d > maxD {
			maxD = d
		}
		ins := p.Code[pc]
		switch ins.Op {
		case OpConst, OpPushUnit, OpDup, OpGetLocal, OpGetCapture, OpGetGlobal, OpClosure,
			OpBinOpLocals, OpBinOpLocalConst:
			visit(pc+1, d+1)
		case OpPop, OpSetLocal, OpSetMutLocal, OpSetRecLocal, OpRaise, OpStoreLocalDirectPop:
			visit(pc+1, d-1)
		case OpTryLoadQual:
			visit(int(ins.C), d+1)
			visit(pc+1, d)
		case OpCall, OpTailCall:
			visit(pc+1, d-int(ins.A))
		case OpReturn:
		case OpJump:
			visit(int(ins.B), d)
		case OpJumpIfFalse:
			visit(int(ins.B), d-1)
			visit(pc+1, d-1)
		case OpCmpLocalConstJumpFalse, OpCmpLocalsJumpFalse:
			visit(int(ins.C), d)
			visit(pc+1, d)
		case OpSwitch:
			tbl := &p.Switches[ins.B]
			visit(int(tbl.Default), d-1)
			for _, c := range tbl.Cases {
				visit(int(c.Target), d-1)
			}
		case OpSwitchLocal:
			tbl := &p.Switches[ins.B]
			visit(int(tbl.Default), d)
			for _, c := range tbl.Cases {
				visit(int(c.Target), d)
			}
		case OpForIntInit:
			visit(int(ins.B), d-2)
			visit(pc+1, d-2)
		case OpForIntStep, OpForIterStep:
			visit(int(ins.B), d)
			visit(pc+1, d)
		case OpForIterInit:
			visit(int(ins.B), d-1)
			visit(pc+1, d-1)
		case OpAdd, OpSub, OpMul, OpDiv, OpMod, OpEq, OpNeq, OpLt, OpLe, OpGt, OpGe,
			OpAnd, OpOr, OpCons, OpAppend, OpRange, OpStoreRecordField:
			visit(pc+1, d-1)
		case OpNeg, OpNot, OpLoadTupleElem, OpLoadRecordField, OpLoadADTTag,
			OpLoadListIsEmpty, OpLoadListHead, OpLoadListTail,
			OpStoreLocalDirect, OpStoreLocalVar, OpStoreCaptureVar, OpStoreGlobalVar,
			OpAddLocalsToLocal, OpLoadADTPayloadToLocal:
			visit(pc+1, d)
		case OpLoadADTPayload:
			if ins.Flags != 0 {
				visit(int(ins.C), d)
				visit(pc+1, d-1)
			} else {
				visit(pc+1, d)
			}
		case OpSprintf:
			visit(pc+1, d+1-len(p.Formats[ins.B]))
		case OpAllocTuple, OpAllocArray, OpAllocList:
			visit(pc+1, d+1-int(ins.A))
		case OpAllocRecord:
			spec := &p.Records[ins.B]
			pop := len(spec.FieldIDs)
			if spec.HasBase {
				pop++
			}
			visit(pc+1, d+1-pop)
		case OpAllocADT:
			if ins.Flags != 0 {
				visit(pc+1, d)
			} else {
				visit(pc+1, d+1)
			}
		case OpStoreArrayElem:
			visit(pc+1, d-2)
		case OpPushTry, OpPushFinally:
			visit(int(ins.B), d)
			visit(pc+1, d)
		case OpEnterFinallyNormal:
			visit(pc+1, d-1)
		case OpEndFinally, OpPopTry, OpPushDispose, OpPopDispose:
			visit(pc+1, d)
		default:
			visit(pc+1, d+1)
		}
	}
	return uint16(maxD + 8)
}

// DisassembleBytecode formats a compiled BCProgram into human-readable assembly.
func DisassembleBytecode(bc *BCProgram) string {
	if bc == nil {
		return "<nil bytecode>"
	}
	var sb strings.Builder
	for i, p := range bc.Protos {
		fmt.Fprintf(&sb, "proto #%d (locals=%d, captures=%d, code=%d, fastArity=%d):\n",
			i, p.MaxLocals, len(p.Captures), len(p.Code), p.FastArity)
		for pc, ins := range p.Code {
			fmt.Fprintf(&sb, "  %04d  op=%02d flags=%d a=%d b=%d c=%d\n", pc, ins.Op, ins.Flags, ins.A, ins.B, ins.C)
		}
	}
	return sb.String()
}
