// Package ir defines the flat OCaml Lambda-style intermediate representation,
// AST lowering pass, pattern-matching decision tree compiler, and closure
// converter for FML.
// Lowering removes syntax sugar, turns pattern matching into decision trees,
// and reduces the language to 10 instruction opcodes.
package ir

import (
	"errors"
	"fmt"

	"fml/internal/token"
)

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
	IRAlloc                // 7: Structured allocation (ADT, Tuple, Record, List, Array)
	IRLoad                 // 8: Structured field/index/payload load
	IRStore                // 9: Mutable variable/record/array store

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
)

// Sub-opcodes for IRStore.
const (
	StoreVar uint16 = iota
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
			case AllocADT:
				ins.Arg0 = shift(ins.Arg0)
			}
		case IRLoad:
			ins.Arg0 = shift(ins.Arg0)
			if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
				ins.Arg1 = shift(ins.Arg1)
			}
		case IRStore:
			switch ins.SubOp {
			case StoreVar:
				ins.Arg1 = shift(ins.Arg1)
			case StoreArrayElem:
				ins.Arg0 = shift(ins.Arg0)
				ins.Arg1 = shift(ins.Arg1)
				ins.Aux = shift(ins.Aux)
			case StoreRecordField:
				ins.Arg0 = shift(ins.Arg0)
				ins.Arg1 = shift(ins.Arg1)
			}
		}
	}
	dst.mutatedFields = nil
	return InstrID(shift(uint32(src.Root)))
}

// VisitChildren invokes fn for every child InstrID referenced by instruction id
// in canonical order. NoInstr operands are skipped.
func (p *Program) VisitChildren(id InstrID, fn func(InstrID)) {
	if p == nil || id == NoInstr || int(id) >= len(p.Instrs) {
		return
	}
	ins := p.Instrs[id]
	visit := func(cid InstrID) {
		if cid != NoInstr {
			fn(cid)
		}
	}
	switch ins.Kind {
	case IRConst, IRVar:
		return
	case IRLet, IRApp:
		visit(InstrID(ins.Arg0))
		visit(InstrID(ins.Arg1))
	case IRFn:
		visit(InstrID(ins.Arg0))
	case IRSwitch:
		visit(InstrID(ins.Arg0))
		visit(InstrID(ins.Aux))
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			idx := ins.Arg1 + i*2 + 1
			if int(idx) < len(p.Extra) {
				visit(InstrID(p.Extra[idx]))
			}
		}
	case IRPrim:
		switch ins.SubOp {
		case PrimSeqBlock:
			for i := uint32(0); i < ins.Arg1; i++ {
				idx := ins.Arg0 + i
				if int(idx) < len(p.Extra) {
					visit(InstrID(p.Extra[idx]))
				}
			}
		case PrimSprintf:
			for i := uint32(0); i < ins.Arg1; i += 2 {
				idx := ins.Arg0 + i
				if int(idx) < len(p.Extra) {
					visit(InstrID(p.Extra[idx]))
				}
			}
		case PrimNeg, PrimNot, PrimRaise, PrimSeqGen:
			visit(InstrID(ins.Arg0))
		default:
			visit(InstrID(ins.Arg0))
			visit(InstrID(ins.Arg1))
		}
	case IRAlloc:
		switch ins.SubOp {
		case AllocADT:
			visit(InstrID(ins.Arg0))
		case AllocRecord:
			if ins.Flags != 0 {
				visit(InstrID(ins.Aux))
			}
			for i := uint32(0); i+1 < ins.Arg1; i += 2 {
				idx := ins.Arg0 + i + 1
				if int(idx) < len(p.Extra) {
					visit(InstrID(p.Extra[idx]))
				}
			}
		case AllocTuple, AllocList, AllocArray:
			for i := uint32(0); i < ins.Arg1; i++ {
				idx := ins.Arg0 + i
				if int(idx) < len(p.Extra) {
					visit(InstrID(p.Extra[idx]))
				}
			}
		}
	case IRLoad:
		visit(InstrID(ins.Arg0))
		if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
			visit(InstrID(ins.Arg1))
		}
	case IRStore:
		switch ins.SubOp {
		case StoreVar:
			visit(InstrID(ins.Arg1))
		case StoreArrayElem:
			visit(InstrID(ins.Arg0))
			visit(InstrID(ins.Arg1))
			visit(InstrID(ins.Aux))
		case StoreRecordField:
			visit(InstrID(ins.Arg0))
			visit(InstrID(ins.Arg1))
		}
	}
}

// Verify checks structural invariants of prog: valid opcodes/sub-opcodes,
// in-bounds Extra slices, and in-bounds child InstrID references.
func Verify(prog *Program) error {
	if prog == nil {
		return errors.New("ir.Verify: nil program")
	}
	nInstr := uint32(len(prog.Instrs))
	nExtra := uint32(len(prog.Extra))
	if prog.Root != NoInstr && uint32(prog.Root) >= nInstr {
		return fmt.Errorf("ir.Verify: root %d out of bounds (len=%d)", prog.Root, nInstr)
	}
	checkChild := func(parent int, field string, cid InstrID, allowNoInstr bool) error {
		if cid == NoInstr {
			if allowNoInstr {
				return nil
			}
			return fmt.Errorf("ir.Verify: instr %d %s is NoInstr", parent, field)
		}
		if uint32(cid) >= nInstr {
			return fmt.Errorf("ir.Verify: instr %d %s=%d out of bounds (len=%d)", parent, field, cid, nInstr)
		}
		return nil
	}
	checkExtra := func(parent int, start, count uint32) error {
		if uint64(start)+uint64(count) > uint64(nExtra) {
			return fmt.Errorf("ir.Verify: instr %d extra range [%d:%d] out of bounds (len=%d)", parent, start, uint64(start)+uint64(count), nExtra)
		}
		return nil
	}

	for i, ins := range prog.Instrs {
		if ins.Kind >= irKindCount {
			return fmt.Errorf("ir.Verify: instr %d invalid kind %d", i, ins.Kind)
		}
		switch ins.Kind {
		case IRConst:
			if ins.SubOp > ConstString {
				return fmt.Errorf("ir.Verify: instr %d invalid IRConst sub-op %d", i, ins.SubOp)
			}
		case IRVar:
			// No child InstrIDs
		case IRLet:
			if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
				return err
			}
			if err := checkChild(i, "Arg1", InstrID(ins.Arg1), true); err != nil {
				return err
			}
		case IRFn:
			if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
				return err
			}
			if ins.Aux > 0 {
				if err := checkExtra(i, ins.Arg1, ins.Aux); err != nil {
					return err
				}
			}
		case IRApp:
			if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
				return err
			}
			if err := checkChild(i, "Arg1", InstrID(ins.Arg1), false); err != nil {
				return err
			}
		case IRSwitch:
			if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
				return err
			}
			if err := checkChild(i, "Aux", InstrID(ins.Aux), true); err != nil {
				return err
			}
			count := uint32(ins.Data)
			if count > 0 {
				if err := checkExtra(i, ins.Arg1, count*2); err != nil {
					return err
				}
				for c := uint32(0); c < count; c++ {
					if err := checkChild(i, "case.Target", InstrID(prog.Extra[ins.Arg1+c*2+1]), false); err != nil {
						return err
					}
				}
			}
		case IRPrim:
			if ins.SubOp > PrimSprintf {
				return fmt.Errorf("ir.Verify: instr %d invalid IRPrim sub-op %d", i, ins.SubOp)
			}
			switch ins.SubOp {
			case PrimSeqBlock:
				if err := checkExtra(i, ins.Arg0, ins.Arg1); err != nil {
					return err
				}
				for k := uint32(0); k < ins.Arg1; k++ {
					if err := checkChild(i, "seq.Elem", InstrID(prog.Extra[ins.Arg0+k]), false); err != nil {
						return err
					}
				}
			case PrimSprintf:
				if ins.Arg1%2 != 0 {
					return fmt.Errorf("ir.Verify: instr %d PrimSprintf odd extra count %d", i, ins.Arg1)
				}
				if err := checkExtra(i, ins.Arg0, ins.Arg1); err != nil {
					return err
				}
				for k := uint32(0); k < ins.Arg1; k += 2 {
					if err := checkChild(i, "sprintf.Expr", InstrID(prog.Extra[ins.Arg0+k]), false); err != nil {
						return err
					}
				}
			case PrimNeg, PrimNot, PrimRaise, PrimSeqGen:
				if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
					return err
				}
			default:
				if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
					return err
				}
				if err := checkChild(i, "Arg1", InstrID(ins.Arg1), false); err != nil {
					return err
				}
			}
		case IRAlloc:
			if ins.SubOp > AllocADT {
				return fmt.Errorf("ir.Verify: instr %d invalid IRAlloc sub-op %d", i, ins.SubOp)
			}
			switch ins.SubOp {
			case AllocADT:
				if err := checkChild(i, "Arg0", InstrID(ins.Arg0), true); err != nil {
					return err
				}
			case AllocRecord:
				if ins.Arg1%2 != 0 {
					return fmt.Errorf("ir.Verify: instr %d AllocRecord odd extra count %d", i, ins.Arg1)
				}
				if err := checkExtra(i, ins.Arg0, ins.Arg1); err != nil {
					return err
				}
				if ins.Flags != 0 {
					if err := checkChild(i, "Aux", InstrID(ins.Aux), false); err != nil {
						return err
					}
				}
				for k := uint32(0); k < ins.Arg1; k += 2 {
					if err := checkChild(i, "record.Val", InstrID(prog.Extra[ins.Arg0+k+1]), false); err != nil {
						return err
					}
				}
			case AllocTuple, AllocList, AllocArray:
				if err := checkExtra(i, ins.Arg0, ins.Arg1); err != nil {
					return err
				}
				for k := uint32(0); k < ins.Arg1; k++ {
					if err := checkChild(i, "alloc.Elem", InstrID(prog.Extra[ins.Arg0+k]), false); err != nil {
						return err
					}
				}
			}
		case IRLoad:
			if ins.SubOp > LoadListIsEmpty {
				return fmt.Errorf("ir.Verify: instr %d invalid IRLoad sub-op %d", i, ins.SubOp)
			}
			if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
				return err
			}
			if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
				if err := checkChild(i, "Arg1", InstrID(ins.Arg1), false); err != nil {
					return err
				}
			}
		case IRStore:
			if ins.SubOp > StoreRecordField {
				return fmt.Errorf("ir.Verify: instr %d invalid IRStore sub-op %d", i, ins.SubOp)
			}
			switch ins.SubOp {
			case StoreVar:
				if err := checkChild(i, "Arg1", InstrID(ins.Arg1), false); err != nil {
					return err
				}
			case StoreArrayElem:
				if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
					return err
				}
				if err := checkChild(i, "Arg1", InstrID(ins.Arg1), false); err != nil {
					return err
				}
				if err := checkChild(i, "Aux", InstrID(ins.Aux), false); err != nil {
					return err
				}
			case StoreRecordField:
				if err := checkChild(i, "Arg0", InstrID(ins.Arg0), false); err != nil {
					return err
				}
				if err := checkChild(i, "Arg1", InstrID(ins.Arg1), false); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// ComputeMutatedFields returns the set of record field StringIDs targeted by
// any IRStore(StoreRecordField) instruction in p, or nil if none exist.
// Scans all p.Instrs rather than walking only from p.Root because multi-turn
// REPL sessions use AppendProgram to update p.Root to the latest turn's delta
// while closures from earlier turns remain live in VM globals. For whole-program
// builds, ir.Optimize compacts unreachable instructions (including dead stores)
// out of p.Instrs before codegen or VM execution.
func (p *Program) ComputeMutatedFields() map[token.StringID]bool {
	if p == nil || len(p.Instrs) == 0 {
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
