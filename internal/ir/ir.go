// Package ir defines the flat OCaml Lambda-style intermediate representation,
// AST lowering pass, pattern-matching decision tree compiler, and closure
// converter for FML.
// Lowering removes syntax sugar, turns pattern matching into decision trees,
// and reduces the language to 10 instruction opcodes.
package ir

import "fml/internal/token"

// InstrID is a 0-based index into Program.Instrs (NoInstr = ^uint32(0)).
type InstrID uint32

// NoInstr is the sentinel index representing an absent instruction operand.
const NoInstr InstrID = ^InstrID(0)

// IRKind enumerates the 10 core instruction opcodes of the FML IR.
type IRKind uint8

const (
	IRConst  IRKind = iota // 0: Constant literal (Int, Float, Bool, String, Unit)
	IRVar                  // 1: Variable reference by StringID
	IRLet                  // 2: Value binding (let x = Arg0 [in Arg1])
	IRFn                   // 3: Function abstraction (param = Data, body = Arg0)
	IRApp                  // 4: Function application (fn = Arg0, arg = Arg1)
	IRSwitch               // 5: Decision-tree tag/value switch & conditional branch
	IRPrim                 // 6: Primitive arithmetic/logic/sequence/control operation
	IRAlloc                // 7: Structured allocation (ADT, Tuple, Record, List, Array, Ref)
	IRLoad                 // 8: Structured field/index/payload/ref load
	IRStore                // 9: Mutable variable/ref/array store

	irKindCount // Must remain <= 10
)

// Compile-time assertion that the IR has at most 10 instruction types.
const _ = uint(10 - int(irKindCount))

// Instruction flags stored in IRInstr.Flags.
const (
	IRFlagTailCall uint8 = 1 << iota
	IRFlagRec
	IRFlagMutable
	IRFlagDispose // Automatic `use` disposal scope
	IRFlagClosed  // Free-variable analysis completed on IRFn
	IRFlagIntOp   // IRPrim operands statically proven to be int
)

// Sub-opcodes for IRConst.
const (
	ConstUnit uint16 = iota
	ConstBool
	ConstInt
	ConstFloat
	ConstString
)

// Sub-opcodes for IRPrim.
const (
	PrimSeqBlock uint16 = iota // Evaluates Extra[Arg0 : Arg0+Arg1] sequentially, returning last
	PrimAdd
	PrimSub
	PrimMul
	PrimDiv
	PrimMod
	PrimNeg
	PrimEq
	PrimNeq
	PrimLt
	PrimLe
	PrimGt
	PrimGe
	PrimAnd
	PrimOr
	PrimNot
	PrimCons
	PrimAppend
	PrimRange
	PrimWhile      // Loop while Arg0 is true evaluating Arg1
	PrimForIn      // Iterate var(Data) over Arg0 evaluating Arg1
	PrimForTo      // Iterate var(Data) over range Arg0 evaluating Arg1
	PrimTryWith    // Try Arg0, on error switch Arg1
	PrimTryFinally // Try Arg0, always run cleanup Arg1
	PrimRaise      // Raise error Arg0
	PrimSeqGen     // Wrap body Arg0 as lazy sequence generator
	PrimSprintf    // Format Extra[Arg0 : Arg0+Arg1] pairs (exprID, fmtSpecStringID) into string
)

// Sub-opcodes for IRAlloc.
const (
	AllocTuple uint16 = iota
	AllocList
	AllocArray
	AllocRecord
	AllocADT
	AllocRef
	AllocClosure
)

// Sub-opcodes for IRLoad.
const (
	LoadTupleElem uint16 = iota
	LoadRecordField
	LoadADTPayload
	LoadADTTag
	LoadListHead
	LoadListTail
	LoadListIsEmpty
	LoadRef
)

// Sub-opcodes for IRStore.
const (
	StoreVar uint16 = iota
	StoreRef
	StoreArrayElem
	StoreRecordField
)

// SwitchCase represents a single branch in an IRSwitch decision tree node,
// packed as two uint32 entries in Program.Extra (TagOrConst, TargetInstrID).
type SwitchCase struct {
	Tag    uint32  // Constructor StringID, integer constant, or 1/0 for bool
	Target InstrID // Target instruction evaluated when Tag matches
}

// IRInstr is a 24-byte flat instruction node stored contiguously in Program.Instrs.
// Instructions avoid interfaces, pointer trees, and heap-allocated operand slices.
type IRInstr struct {
	Kind  IRKind
	Flags uint8
	SubOp uint16
	Arg0  uint32 // Primary operand InstrID or start offset in Program.Extra
	Arg1  uint32 // Secondary operand InstrID or count in Program.Extra
	Aux   uint32 // Default branch InstrID for IRSwitch or captured env count
	Data  uint64 // Literal payload or symbol StringID
}

// Program holds the lowered flat instruction array, auxiliary operand indices,
// and shared StringTable.
type Program struct {
	Instrs        []IRInstr
	Extra         []uint32
	Root          InstrID
	Strings       *token.StringTable
	Warnings      []string
	mutatedFields map[token.StringID]bool
}

// NewProgram allocates a flat IR Program container.
func NewProgram(instrCap int, strings *token.StringTable) *Program {
	if instrCap < 128 {
		instrCap = 128
	}
	if strings == nil {
		strings = token.NewStringTable(4096, 512)
	}
	return &Program{
		Instrs:  make([]IRInstr, 0, instrCap),
		Extra:   make([]uint32, 0, instrCap),
		Root:    NoInstr,
		Strings: strings,
	}
}

// AppendProgram relocates all instructions and Extra entries from src onto dst
// (which must share the same StringTable) and returns the relocated root InstrID.
func AppendProgram(dst, src *Program) InstrID {
	if src == nil || src.Root == NoInstr {
		return NoInstr
	}
	baseInstr := uint32(len(dst.Instrs))
	baseExtra := uint32(len(dst.Extra))
	shift := func(id uint32) uint32 {
		if InstrID(id) == NoInstr {
			return id
		}
		return id + baseInstr
	}

	dst.Extra = append(dst.Extra, src.Extra...)
	dst.Instrs = append(dst.Instrs, src.Instrs...)

	for i := range src.Instrs {
		ins := &dst.Instrs[baseInstr+uint32(i)]
		switch ins.Kind {
		case IRConst, IRVar:
			// No InstrID or Extra references
		case IRLet, IRApp:
			ins.Arg0 = shift(ins.Arg0)
			ins.Arg1 = shift(ins.Arg1)
		case IRFn:
			ins.Arg0 = shift(ins.Arg0)
			if ins.Aux > 0 {
				ins.Arg1 += baseExtra
			}
		case IRSwitch:
			ins.Arg0 = shift(ins.Arg0)
			ins.Aux = shift(ins.Aux)
			count := uint32(ins.Data)
			if count > 0 {
				ins.Arg1 += baseExtra
				for c := uint32(0); c < count; c++ {
					dst.Extra[ins.Arg1+c*2+1] = shift(dst.Extra[ins.Arg1+c*2+1])
				}
			}
		case IRPrim:
			switch ins.SubOp {
			case PrimSeqBlock:
				ins.Arg0 += baseExtra
				for k := uint32(0); k < ins.Arg1; k++ {
					dst.Extra[ins.Arg0+k] = shift(dst.Extra[ins.Arg0+k])
				}
			case PrimSprintf:
				ins.Arg0 += baseExtra
				for k := uint32(0); k < ins.Arg1; k += 2 {
					dst.Extra[ins.Arg0+k] = shift(dst.Extra[ins.Arg0+k])
				}
			case PrimNeg, PrimNot, PrimRaise, PrimSeqGen:
				ins.Arg0 = shift(ins.Arg0)
			default:
				ins.Arg0 = shift(ins.Arg0)
				ins.Arg1 = shift(ins.Arg1)
			}
		case IRAlloc:
			switch ins.SubOp {
			case AllocTuple, AllocArray, AllocList:
				ins.Arg0 += baseExtra
				for k := uint32(0); k < ins.Arg1; k++ {
					dst.Extra[ins.Arg0+k] = shift(dst.Extra[ins.Arg0+k])
				}
			case AllocRecord:
				ins.Arg0 += baseExtra
				for k := uint32(0); k+1 < ins.Arg1; k += 2 {
					dst.Extra[ins.Arg0+k+1] = shift(dst.Extra[ins.Arg0+k+1])
				}
				if ins.Flags != 0 {
					ins.Aux = shift(ins.Aux)
				}
			case AllocADT, AllocRef:
				ins.Arg0 = shift(ins.Arg0)
			}
		case IRLoad:
			ins.Arg0 = shift(ins.Arg0)
		case IRStore:
			switch ins.SubOp {
			case StoreVar:
				ins.Arg1 = shift(ins.Arg1)
			case StoreArrayElem:
				ins.Arg0 = shift(ins.Arg0)
				ins.Arg1 = shift(ins.Arg1)
				ins.Aux = shift(ins.Aux)
			default:
				ins.Arg0 = shift(ins.Arg0)
				ins.Arg1 = shift(ins.Arg1)
			}
		}
	}
	dst.mutatedFields = nil
	return InstrID(shift(uint32(src.Root)))
}

// ComputeMutatedFields returns the set of record field StringIDs targeted by
// any IRStore(StoreRecordField) instruction in p, or nil if none exist.
func (p *Program) ComputeMutatedFields() map[token.StringID]bool {
	if p == nil {
		return nil
	}
	var mutated map[token.StringID]bool
	for _, ins := range p.Instrs {
		if ins.Kind == IRStore && ins.SubOp == StoreRecordField && ins.Data != 0 {
			if mutated == nil {
				mutated = make(map[token.StringID]bool, 4)
			}
			mutated[token.StringID(ins.Data)] = true
		}
	}
	return mutated
}

// LetExportsBinding reports whether an IRLet (or a chained mutual-rec `and` IRLet
// sequence) terminates without an `in` body (Arg1 == NoInstr), meaning its bindings
// must remain visible to subsequent statements in the enclosing block.
func LetExportsBinding(prog *Program, ins IRInstr) bool {
	if ins.Kind != IRLet {
		return false
	}
	cur := ins
	for {
		nextID := InstrID(cur.Arg1)
		if nextID == NoInstr {
			return true
		}
		if cur.Flags&IRFlagRec == 0 || int(nextID) >= len(prog.Instrs) {
			return false
		}
		next := prog.Instrs[nextID]
		if next.Kind != IRLet || next.Flags&IRFlagRec == 0 {
			return false
		}
		cur = next
	}
}

// SeqBlockExportsLets reports whether a PrimSeqBlock ends with a statement-form
// IRLet (or mutual-rec IRLet chain terminating in Arg1 == NoInstr), as emitted for
// `open Module` or pattern-let statements whose bindings intentionally remain visible
// to subsequent statements in an enclosing PrimSeqBlock. Value-producing blocks
// (e.g. `(let (x, _) = ... in x)`) return false and must unwind their local bindings on exit.
func SeqBlockExportsLets(prog *Program, ins IRInstr) bool {
	if ins.Kind != IRPrim || ins.SubOp != PrimSeqBlock || ins.Arg1 == 0 {
		return false
	}
	idx := ins.Arg0 + ins.Arg1 - 1
	if int(idx) >= len(prog.Extra) {
		return false
	}
	lastID := InstrID(prog.Extra[idx])
	if lastID == NoInstr || int(lastID) >= len(prog.Instrs) {
		return false
	}
	last := prog.Instrs[lastID]
	if last.Kind == IRLet && LetExportsBinding(prog, last) {
		return true
	}
	if last.Kind == IRPrim && last.SubOp == PrimSeqBlock {
		return SeqBlockExportsLets(prog, last)
	}
	return false
}

// Emit appends an IRInstr to Program.Instrs and returns its InstrID.
func (p *Program) Emit(ins IRInstr) InstrID {
	id := InstrID(len(p.Instrs))
	p.Instrs = append(p.Instrs, ins)
	return id
}

// AddExtra appends a slice of InstrIDs to Program.Extra and returns (start, count).
func (p *Program) AddExtra(ids []InstrID) (start uint32, count uint32) {
	start = uint32(len(p.Extra))
	count = uint32(len(ids))
	for _, id := range ids {
		p.Extra = append(p.Extra, uint32(id))
	}
	return start, count
}

// AddSwitchCases packs a slice of SwitchCase pairs into Program.Extra.
func (p *Program) AddSwitchCases(cases []SwitchCase) (start uint32, count uint32) {
	start = uint32(len(p.Extra))
	count = uint32(len(cases))
	for _, c := range cases {
		p.Extra = append(p.Extra, c.Tag, uint32(c.Target))
	}
	return start, count
}
