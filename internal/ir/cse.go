package ir

import "fml/internal/token"

type cseKey struct {
	subOp  uint16
	flags  uint8
	lhsK   IRKind
	lhsSub uint16
	lhsDat uint64
	rhsK   IRKind
	rhsSub uint16
	rhsDat uint64
}

type cseUndoEntry struct {
	key     cseKey
	prev    token.StringID
	existed bool
}

type cseWalker struct {
	prog        *Program
	scopedCSE   map[cseKey]token.StringID
	trail       []cseUndoEntry
	dagVisited  []bool
	nonFlatSyms map[token.StringID]bool
	mutableSyms map[token.StringID]bool
}

func runCSE(prog *Program, nonFlatSyms, mutableSyms map[token.StringID]bool) bool {
	w := cseWalker{
		prog:        prog,
		scopedCSE:   make(map[cseKey]token.StringID, 16),
		trail:       make([]cseUndoEntry, 0, 32),
		dagVisited:  make([]bool, len(prog.Instrs)),
		nonFlatSyms: nonFlatSyms,
		mutableSyms: mutableSyms,
	}
	return w.walk(prog.Root)
}

func (w *cseWalker) pushCSE(k cseKey, sym token.StringID) {
	prev, existed := w.scopedCSE[k]
	w.trail = append(w.trail, cseUndoEntry{key: k, prev: prev, existed: existed})
	w.scopedCSE[k] = sym
}

func (w *cseWalker) unwindCSE(mark int) {
	for i := len(w.trail) - 1; i >= mark; i-- {
		u := w.trail[i]
		if u.existed {
			w.scopedCSE[u.key] = u.prev
		} else {
			delete(w.scopedCSE, u.key)
		}
	}
	w.trail = w.trail[:mark]
}

func isCSELeaf(ins IRInstr, mutableSyms map[token.StringID]bool) bool {
	if ins.Kind == IRConst {
		return true
	}
	if ins.Kind == IRVar {
		sym := token.StringID(ins.Data)
		return sym != token.NoString && !mutableSyms[sym]
	}
	return false
}

func buildCSEKey(prog *Program, ins IRInstr, mutableSyms map[token.StringID]bool) (cseKey, bool) {
	if ins.Kind != IRPrim || int(ins.Arg0) >= len(prog.Instrs) {
		return cseKey{}, false
	}
	lhs := prog.Instrs[ins.Arg0]
	if !isCSELeaf(lhs, mutableSyms) {
		return cseKey{}, false
	}
	if ins.SubOp == PrimNeg || ins.SubOp == PrimNot {
		return cseKey{
			subOp:  ins.SubOp,
			flags:  ins.Flags,
			lhsK:   lhs.Kind,
			lhsSub: lhs.SubOp,
			lhsDat: lhs.Data,
		}, true
	}

	switch ins.SubOp {
	case PrimAdd, PrimSub, PrimMul, PrimDiv, PrimMod,
		PrimEq, PrimNeq, PrimLt, PrimLe, PrimGt, PrimGe,
		PrimAnd, PrimOr:
	default:
		return cseKey{}, false
	}
	if ins.Arg1 == uint32(NoInstr) || int(ins.Arg1) >= len(prog.Instrs) {
		return cseKey{}, false
	}
	rhs := prog.Instrs[ins.Arg1]
	if !isCSELeaf(rhs, mutableSyms) {
		return cseKey{}, false
	}

	k := cseKey{
		subOp:  ins.SubOp,
		flags:  ins.Flags &^ IRFlagIntOp,
		lhsK:   lhs.Kind,
		lhsSub: lhs.SubOp,
		lhsDat: lhs.Data,
		rhsK:   rhs.Kind,
		rhsSub: rhs.SubOp,
		rhsDat: rhs.Data,
	}

	// Canonicalize commutative operators so equivalent expressions share a value number.
	// PrimAdd is overloaded for non-commutative string concatenation, so only commute it
	// when proven numeric (IRFlagIntOp or numeric constant operand).
	isNumericConst := func(op IRInstr) bool {
		return op.Kind == IRConst && (op.SubOp == ConstInt || op.SubOp == ConstFloat)
	}
	isCommutative := ins.SubOp == PrimMul || ins.SubOp == PrimEq ||
		ins.SubOp == PrimNeq || ins.SubOp == PrimAnd || ins.SubOp == PrimOr ||
		(ins.SubOp == PrimAdd && (ins.Flags&IRFlagIntOp != 0 || isNumericConst(lhs) || isNumericConst(rhs)))
	if isCommutative {
		if k.lhsK > k.rhsK || (k.lhsK == k.rhsK && (k.lhsSub > k.rhsSub || (k.lhsSub == k.rhsSub && k.lhsDat > k.rhsDat))) {
			k.lhsK, k.rhsK = k.rhsK, k.lhsK
			k.lhsSub, k.rhsSub = k.rhsSub, k.lhsSub
			k.lhsDat, k.rhsDat = k.rhsDat, k.lhsDat
		}
	}
	return k, true
}

func (w *cseWalker) walk(id InstrID) bool {
	if id == NoInstr || int(id) >= len(w.prog.Instrs) || w.dagVisited[id] {
		return false
	}
	w.dagVisited[id] = true
	changed := false
	ins := w.prog.Instrs[id]

	switch ins.Kind {
	case IRConst, IRVar:
		return false

	case IRLet:
		if w.walk(InstrID(ins.Arg0)) {
			changed = true
		}
		sym := token.StringID(ins.Data)
		mark := len(w.trail)
		if sym != token.NoString && ins.Flags == 0 && !w.nonFlatSyms[sym] && int(ins.Arg0) < len(w.prog.Instrs) {
			rhs := w.prog.Instrs[ins.Arg0]
			if key, ok := buildCSEKey(w.prog, rhs, w.mutableSyms); ok {
				if existingSym, found := w.scopedCSE[key]; found && existingSym != sym {
					w.prog.Instrs[ins.Arg0] = IRInstr{Kind: IRVar, Data: uint64(existingSym)}
					changed = true
				} else {
					w.pushCSE(key, sym)
				}
			}
		}
		if InstrID(ins.Arg1) != NoInstr {
			if w.walk(InstrID(ins.Arg1)) {
				changed = true
			}
			w.unwindCSE(mark)
		}
		return changed

	case IRFn:
		mark := len(w.trail)
		changed = w.walk(InstrID(ins.Arg0))
		w.unwindCSE(mark)
		return changed

	case IRApp:
		if w.walk(InstrID(ins.Arg0)) {
			changed = true
		}
		if w.walk(InstrID(ins.Arg1)) {
			changed = true
		}
		return changed

	case IRSwitch:
		if w.walk(InstrID(ins.Arg0)) {
			changed = true
		}
		// Visit Aux first so DAG-shared fallbacks see outer CSE scope first.
		auxMark := len(w.trail)
		if w.walk(InstrID(ins.Aux)) {
			changed = true
		}
		w.unwindCSE(auxMark)
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			idx := ins.Arg1 + i*2 + 1
			if int(idx) < len(w.prog.Extra) {
				caseMark := len(w.trail)
				if w.walk(InstrID(w.prog.Extra[idx])) {
					changed = true
				}
				w.unwindCSE(caseMark)
			}
		}
		return changed

	case IRPrim:
		if ins.SubOp == PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				idx := ins.Arg0 + i
				if int(idx) < len(w.prog.Extra) {
					if w.walk(InstrID(w.prog.Extra[idx])) {
						changed = true
					}
				}
			}
			return changed
		}
		if ins.SubOp == PrimSeqBlock {
			blockMark := len(w.trail)
			for i := uint32(0); i < ins.Arg1; i++ {
				idx := ins.Arg0 + i
				if int(idx) >= len(w.prog.Extra) {
					continue
				}
				chID := InstrID(w.prog.Extra[idx])
				if w.walk(chID) {
					changed = true
				}
				if int(chID) < len(w.prog.Instrs) {
					chIns := w.prog.Instrs[chID]
					if chIns.Kind == IRLet && chIns.Flags == 0 && InstrID(chIns.Arg1) == NoInstr && int(chIns.Arg0) < len(w.prog.Instrs) {
						sym := token.StringID(chIns.Data)
						if sym != token.NoString && !w.nonFlatSyms[sym] {
							if key, ok := buildCSEKey(w.prog, w.prog.Instrs[chIns.Arg0], w.mutableSyms); ok {
								if _, exists := w.scopedCSE[key]; !exists {
									w.pushCSE(key, sym)
								}
							}
						}
					}
				}
			}
			w.unwindCSE(blockMark)
			return changed
		}

		if w.walk(InstrID(ins.Arg0)) {
			changed = true
		}
		if InstrID(ins.Arg1) != NoInstr {
			if w.walk(InstrID(ins.Arg1)) {
				changed = true
			}
		}
		if key, ok := buildCSEKey(w.prog, w.prog.Instrs[id], w.mutableSyms); ok {
			if existingSym, found := w.scopedCSE[key]; found {
				w.prog.Instrs[id] = IRInstr{Kind: IRVar, Data: uint64(existingSym)}
				changed = true
			}
		}
		return changed
	}
	return false
}
