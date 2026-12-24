package ir

import "fml/internal/token"

type closureConverter struct {
	prog         *Program
	lexBound     []bool
	recSelfOwner []token.StringID
	boundCount   []uint32
	trail        []token.StringID
	trailBase    int
	freeStamp    []uint32
	visitedStamp []uint32
	fnComputed   []bool
	fnFree       [][]token.StringID
	epoch        uint32
}

// ConvertClosures analyzes free variables across all reachable IRFn instructions in prog
// in linear O(N) time with zero per-scope map clones. It writes the exact captured
// StringIDs into Program.Extra (IRFn.Arg1 = start, IRFn.Aux = count) while omitting
// non-lexical stdlib/global symbols, stdlib module receivers, and direct self-rec bindings.
func ConvertClosures(prog *Program) {
	n := len(prog.Instrs)
	if n == 0 {
		return
	}

	maxSym := 1
	if prog.Strings != nil {
		if sLen := prog.Strings.Len() + 1; sLen > maxSym {
			maxSym = sLen
		}
	}
	for i := 0; i < n; i++ {
		ins := prog.Instrs[i]
		switch ins.Kind {
		case IRVar, IRLet, IRFn:
			if s := int(token.StringID(ins.Data)); s >= maxSym {
				maxSym = s + 1
			}
		case IRPrim:
			if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo || ins.SubOp == PrimTryWith {
				if s := int(token.StringID(ins.Data)); s >= maxSym {
					maxSym = s + 1
				}
			}
		case IRStore:
			if ins.SubOp == StoreVar || ins.SubOp == StoreRef {
				if s := int(token.StringID(ins.Data)); s >= maxSym {
					maxSym = s + 1
				}
			}
		}
	}

	cc := closureConverter{
		prog:         prog,
		lexBound:     make([]bool, maxSym),
		recSelfOwner: make([]token.StringID, n),
		boundCount:   make([]uint32, maxSym),
		trail:        make([]token.StringID, 0, 64),
		freeStamp:    make([]uint32, maxSym),
		visitedStamp: make([]uint32, n),
		fnComputed:   make([]bool, n),
		fnFree:       make([][]token.StringID, n),
	}

	// Pre-pass: record every lexically bound symbol and direct self-recursive IRFn owners.
	for i := 0; i < n; i++ {
		ins := prog.Instrs[i]
		switch ins.Kind {
		case IRLet:
			sym := token.StringID(ins.Data)
			if sym != token.NoString {
				cc.lexBound[sym] = true
				if ins.Flags&IRFlagRec != 0 {
					rhsID := InstrID(ins.Arg0)
					if rhsID != NoInstr && int(rhsID) < n && prog.Instrs[rhsID].Kind == IRFn {
						cc.recSelfOwner[rhsID] = sym
					}
				}
			}
		case IRFn:
			if sym := token.StringID(ins.Data); sym != token.NoString {
				cc.lexBound[sym] = true
			}
		case IRPrim:
			if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo || ins.SubOp == PrimTryWith {
				if sym := token.StringID(ins.Data); sym != token.NoString {
					cc.lexBound[sym] = true
				}
			}
		}
	}

	if prog.Root != NoInstr && int(prog.Root) < n {
		topEpoch := cc.nextEpoch()
		cc.walkReachable(prog.Root, topEpoch)
	} else {
		for i := 0; i < n; i++ {
			if prog.Instrs[i].Kind == IRFn && !cc.fnComputed[i] {
				cc.computeFn(InstrID(i))
			}
		}
	}

	// Mark any unreachable dead IRFn instructions as closed with zero captures.
	for i := 0; i < n; i++ {
		if prog.Instrs[i].Kind == IRFn && !cc.fnComputed[i] {
			prog.Instrs[i].Flags |= IRFlagClosed
			prog.Instrs[i].Arg1 = 0
			prog.Instrs[i].Aux = 0
		}
	}
}

func (cc *closureConverter) nextEpoch() uint32 {
	cc.epoch++
	return cc.epoch
}

func (cc *closureConverter) pushBound(sym token.StringID) {
	if sym == token.NoString || int(sym) >= len(cc.boundCount) {
		return
	}
	cc.boundCount[sym]++
	cc.trail = append(cc.trail, sym)
}

func (cc *closureConverter) unwindBound(mark int) {
	for i := len(cc.trail) - 1; i >= mark; i-- {
		cc.boundCount[cc.trail[i]]--
	}
	cc.trail = cc.trail[:mark]
}

func (cc *closureConverter) isLexBound(sym token.StringID) bool {
	return sym != token.NoString && int(sym) < len(cc.lexBound) && cc.lexBound[sym]
}

func (cc *closureConverter) recordFree(sym token.StringID, epoch uint32, selfSym token.StringID, out *[]token.StringID) {
	if sym == token.NoString || int(sym) >= len(cc.lexBound) {
		return
	}
	if !cc.lexBound[sym] || sym == selfSym {
		return
	}
	if cc.boundCount[sym] > 0 || cc.freeStamp[sym] == epoch {
		return
	}
	cc.freeStamp[sym] = epoch
	*out = append(*out, sym)
}

func (cc *closureConverter) walkReachable(id InstrID, epoch uint32) {
	if id == NoInstr || int(id) >= len(cc.prog.Instrs) {
		return
	}
	if cc.visitedStamp[id] == epoch {
		return
	}
	cc.visitedStamp[id] = epoch

	ins := cc.prog.Instrs[id]
	switch ins.Kind {
	case IRConst, IRVar:
		return
	case IRLet:
		cc.walkReachable(InstrID(ins.Arg0), epoch)
		cc.walkReachable(InstrID(ins.Arg1), epoch)
	case IRFn:
		if !cc.fnComputed[id] {
			cc.computeFn(id)
		}
	case IRApp:
		cc.walkReachable(InstrID(ins.Arg0), epoch)
		cc.walkReachable(InstrID(ins.Arg1), epoch)
	case IRSwitch:
		cc.walkReachable(InstrID(ins.Arg0), epoch)
		cc.walkReachable(InstrID(ins.Aux), epoch)
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			cc.walkReachable(InstrID(cc.prog.Extra[ins.Arg1+i*2+1]), epoch)
		}
	case IRPrim:
		if ins.SubOp == PrimSeqBlock {
			for i := uint32(0); i < ins.Arg1; i++ {
				cc.walkReachable(InstrID(cc.prog.Extra[ins.Arg0+i]), epoch)
			}
			return
		}
		if ins.SubOp == PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				cc.walkReachable(InstrID(cc.prog.Extra[ins.Arg0+i]), epoch)
			}
			return
		}
		cc.walkReachable(InstrID(ins.Arg0), epoch)
		cc.walkReachable(InstrID(ins.Arg1), epoch)
	case IRAlloc:
		if ins.SubOp == AllocADT {
			cc.walkReachable(InstrID(ins.Arg0), epoch)
			return
		}
		if ins.SubOp == AllocRecord {
			if ins.Flags != 0 {
				cc.walkReachable(InstrID(ins.Aux), epoch)
			}
			for i := uint32(0); i < ins.Arg1; i += 2 {
				cc.walkReachable(InstrID(cc.prog.Extra[ins.Arg0+i+1]), epoch)
			}
			return
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			cc.walkReachable(InstrID(cc.prog.Extra[ins.Arg0+i]), epoch)
		}
	case IRLoad:
		cc.walkReachable(InstrID(ins.Arg0), epoch)
	case IRStore:
		cc.walkReachable(InstrID(ins.Arg0), epoch)
		cc.walkReachable(InstrID(ins.Arg1), epoch)
		if ins.SubOp == StoreArrayElem {
			cc.walkReachable(InstrID(ins.Aux), epoch)
		}
	}
}

func (cc *closureConverter) computeFn(fnID InstrID) {
	if cc.fnComputed[fnID] {
		return
	}
	cc.fnComputed[fnID] = true

	ins := cc.prog.Instrs[fnID]
	paramSym := token.StringID(ins.Data)
	bodyID := InstrID(ins.Arg0)
	selfSym := cc.recSelfOwner[fnID]

	// Temporarily hide enclosing function's active bindings so nested computeFn
	// runs with a clean boundCount state (only touching [prevBase:prevLen]).
	prevBase := cc.trailBase
	prevLen := len(cc.trail)
	for i := prevBase; i < prevLen; i++ {
		cc.boundCount[cc.trail[i]]--
	}
	cc.trailBase = prevLen

	epoch := cc.nextEpoch()
	cc.pushBound(paramSym)

	var freeSyms []token.StringID
	cc.collectFree(bodyID, epoch, selfSym, &freeSyms)
	cc.unwindBound(prevLen)

	// Restore enclosing function's active bound counts.
	cc.trailBase = prevBase
	for i := prevBase; i < prevLen; i++ {
		cc.boundCount[cc.trail[i]]++
	}

	cc.fnFree[fnID] = freeSyms
	cc.prog.Instrs[fnID].Flags |= IRFlagClosed
	if len(freeSyms) > 0 {
		start := uint32(len(cc.prog.Extra))
		for _, sym := range freeSyms {
			cc.prog.Extra = append(cc.prog.Extra, uint32(sym))
		}
		cc.prog.Instrs[fnID].Arg1 = start
		cc.prog.Instrs[fnID].Aux = uint32(len(freeSyms))
	} else {
		cc.prog.Instrs[fnID].Arg1 = 0
		cc.prog.Instrs[fnID].Aux = 0
	}
}

func (cc *closureConverter) collectFree(id InstrID, epoch uint32, selfSym token.StringID, out *[]token.StringID) {
	if id == NoInstr || int(id) >= len(cc.prog.Instrs) {
		return
	}
	if cc.visitedStamp[id] == epoch {
		return
	}
	cc.visitedStamp[id] = epoch

	ins := cc.prog.Instrs[id]
	switch ins.Kind {
	case IRConst:
		return
	case IRVar:
		cc.recordFree(token.StringID(ins.Data), epoch, selfSym, out)
	case IRLet:
		sym := token.StringID(ins.Data)
		hasBody := InstrID(ins.Arg1) != NoInstr
		scoped := hasBody && !LetExportsBinding(cc.prog, ins)
		var mark int
		if scoped {
			mark = len(cc.trail)
		}
		if ins.Flags&IRFlagRec != 0 {
			cc.pushBound(sym)
			arg0Mark := len(cc.trail)
			cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
			cc.unwindBound(arg0Mark)
		} else {
			arg0Mark := len(cc.trail)
			cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
			cc.unwindBound(arg0Mark)
			cc.pushBound(sym)
		}
		if hasBody {
			cc.collectFree(InstrID(ins.Arg1), epoch, selfSym, out)
			if scoped {
				cc.unwindBound(mark)
			}
		}
	case IRFn:
		if !cc.fnComputed[id] {
			cc.computeFn(id)
		}
		for _, sym := range cc.fnFree[id] {
			cc.recordFree(sym, epoch, selfSym, out)
		}
		if innerSelf := cc.recSelfOwner[id]; innerSelf != token.NoString {
			cc.recordFree(innerSelf, epoch, selfSym, out)
		}
	case IRApp:
		cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
		cc.collectFree(InstrID(ins.Arg1), epoch, selfSym, out)
	case IRSwitch:
		cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
		// Visit Aux (fallback) first so DAG-shared fallbacks are visited at the
		// shallowest lexical scope before any arm-local bindings.
		auxMark := len(cc.trail)
		cc.collectFree(InstrID(ins.Aux), epoch, selfSym, out)
		cc.unwindBound(auxMark)
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			caseMark := len(cc.trail)
			target := InstrID(cc.prog.Extra[ins.Arg1+i*2+1])
			cc.collectFree(target, epoch, selfSym, out)
			cc.unwindBound(caseMark)
		}
	case IRPrim:
		if ins.SubOp == PrimSeqBlock {
			mark := len(cc.trail)
			for i := uint32(0); i < ins.Arg1; i++ {
				ch := InstrID(cc.prog.Extra[ins.Arg0+i])
				cc.collectFree(ch, epoch, selfSym, out)
			}
			if !SeqBlockExportsLets(cc.prog, ins) {
				cc.unwindBound(mark)
			}
			return
		}
		if ins.SubOp == PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				ch := InstrID(cc.prog.Extra[ins.Arg0+i])
				cc.collectFree(ch, epoch, selfSym, out)
			}
			return
		}
		if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo {
			cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
			mark := len(cc.trail)
			cc.pushBound(token.StringID(ins.Data))
			cc.collectFree(InstrID(ins.Arg1), epoch, selfSym, out)
			cc.unwindBound(mark)
			return
		}
		if ins.SubOp == PrimTryWith {
			cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
			mark := len(cc.trail)
			cc.pushBound(token.StringID(ins.Data))
			cc.collectFree(InstrID(ins.Arg1), epoch, selfSym, out)
			cc.unwindBound(mark)
			return
		}
		cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
		cc.collectFree(InstrID(ins.Arg1), epoch, selfSym, out)
	case IRAlloc:
		if ins.SubOp == AllocADT {
			cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
			return
		}
		if ins.SubOp == AllocRecord {
			if ins.Flags != 0 {
				cc.collectFree(InstrID(ins.Aux), epoch, selfSym, out)
			}
			for i := uint32(0); i < ins.Arg1; i += 2 {
				valID := InstrID(cc.prog.Extra[ins.Arg0+i+1])
				cc.collectFree(valID, epoch, selfSym, out)
			}
			return
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := InstrID(cc.prog.Extra[ins.Arg0+i])
			cc.collectFree(ch, epoch, selfSym, out)
		}
	case IRLoad:
		if ins.SubOp == LoadRecordField && ins.Aux != 0 {
			arg0 := InstrID(ins.Arg0)
			if arg0 != NoInstr && int(arg0) < len(cc.prog.Instrs) {
				recv := cc.prog.Instrs[arg0]
				if recv.Kind == IRVar && !cc.isLexBound(token.StringID(recv.Data)) {
					return
				}
			}
		}
		cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
	case IRStore:
		if ins.SubOp == StoreVar || ins.SubOp == StoreRef {
			cc.recordFree(token.StringID(ins.Data), epoch, selfSym, out)
		}
		cc.collectFree(InstrID(ins.Arg0), epoch, selfSym, out)
		cc.collectFree(InstrID(ins.Arg1), epoch, selfSym, out)
		if ins.SubOp == StoreArrayElem {
			cc.collectFree(InstrID(ins.Aux), epoch, selfSym, out)
		}
	}
}
