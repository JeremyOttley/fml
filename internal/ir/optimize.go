package ir

import (
	"fml/internal/token"
	"strconv"
)

// Optimize runs an in-place multi-pass optimization pipeline over prog:
//  1. Constant and copy propagation across immutable single-assignment IRLet bindings.
//  2. Beta-reduction and inlining of small non-recursive IRFn lambdas applied to constants.
//  3. Constant folding on arithmetic, comparison, boolean, and string IRPrim instructions.
//  4. Dead-branch elimination on IRSwitch instructions with a known IRConst scrutinee.
//  5. Dead-code elimination (DCE) of unused pure IRLet bindings and PrimSeqBlock statements.
//
// Because IRInstr is a 24-byte value in a bottom-up contiguous slice, all
// passes run as linear index sweeps without pointer graphs.
func Optimize(prog *Program) {
	if prog == nil || len(prog.Instrs) == 0 || prog.Root == NoInstr {
		return
	}

	freeSyms := collectFreeVarSyms(prog)
	alphaRenameLocalsWithFree(prog, freeSyms)
	mutableSyms, nonFlatSyms := collectSymbolSafetyWithFree(prog, freeSyms)

	constEnv := make(map[token.StringID]IRInstr)
	copyEnv := make(map[token.StringID]token.StringID)
	fnEnv := make(map[token.StringID]IRInstr)
	allocEnv := make(map[token.StringID]IRInstr)
	appEnv := make(map[token.StringID]uint32)
	userSyms := make(map[token.StringID]bool)
	liveUses := make(map[token.StringID]int)
	var reachable []bool
	var inlState optInlineState
	hasAnyRecordStore := true

	for pass := 0; pass < 8; pass++ {
		changed := false
		if pass > 0 {
			clear(constEnv)
			clear(copyEnv)
			clear(fnEnv)
			clear(allocEnv)
			clear(appEnv)
			clear(userSyms)
		}
		liveUses, reachable = computeLiveSymbolUsesAndReachableReuse(prog, liveUses, reachable)
		if hasAnyRecordStore {
			prog.mutatedFields = collectMutatedFieldsReachable(prog, reachable)
			hasAnyRecordStore = len(prog.mutatedFields) > 0
		} else {
			prog.mutatedFields = nil
		}

		// Pre-collect all user-bound symbols so purity checks know every shadowed module name.
		origLen := len(prog.Instrs)
		for i := 0; i < origLen; i++ {
			if !reachable[i] {
				continue
			}
			ins := prog.Instrs[i]
			switch ins.Kind {
			case IRFn, IRLet:
				if ins.Data != 0 {
					userSyms[token.StringID(ins.Data)] = true
				}
			case IRPrim:
				if (ins.SubOp == PrimForIn || ins.SubOp == PrimForTo || ins.SubOp == PrimTryWith) && ins.Data != 0 {
					userSyms[token.StringID(ins.Data)] = true
				}
			}
		}

		// Collect single-assignment immutable IRLet bindings across reachable nodes first
		// so scoped `let ... in body` bindings propagate in a single pass.
		for i := 0; i < origLen; i++ {
			if !reachable[i] {
				continue
			}
			ins := prog.Instrs[i]
			if ins.Kind != IRLet {
				continue
			}
			sym := token.StringID(ins.Data)
			if sym != token.NoString && ins.Flags == 0 && !nonFlatSyms[sym] && int(ins.Arg0) < len(prog.Instrs) {
				rhs := prog.Instrs[ins.Arg0]
				switch rhs.Kind {
				case IRConst:
					constEnv[sym] = rhs
				case IRVar:
					srcSym := token.StringID(rhs.Data)
					if srcSym != token.NoString && !nonFlatSyms[srcSym] {
						if cIns, ok := constEnv[srcSym]; ok {
							constEnv[sym] = cIns
						} else {
							copyEnv[sym] = srcSym
						}
						if aIns, ok := allocEnv[srcSym]; ok {
							allocEnv[sym] = aIns
						}
					}
				case IRFn:
					fnEnv[sym] = rhs
				case IRAlloc:
					if isPureExpr(prog, rhs, fnEnv, userSyms, mutableSyms) {
						allocEnv[sym] = rhs
					}
				case IRApp:
					if liveUses[sym] == 1 {
						appEnv[sym] = ins.Arg0
					}
				}
			}
		}

		for i := 0; i < origLen; i++ {
			if !reachable[i] {
				continue
			}
			ins := prog.Instrs[i]
			switch ins.Kind {
			case IRVar:
				sym := token.StringID(ins.Data)
				if cIns, ok := constEnv[sym]; ok {
					prog.Instrs[i] = cIns
					changed = true
				} else if targetSym, ok := copyEnv[sym]; ok && targetSym != sym {
					prog.Instrs[i].Data = uint64(targetSym)
					changed = true
				}

			case IRApp:
				if inlined, ok := tryInlineApp(prog, ins, true, fnEnv, allocEnv, appEnv, userSyms, nonFlatSyms, mutableSyms, &inlState); ok {
					prog.Instrs[i] = inlined
					changed = true
				}

			case IRPrim:
				if folded, ok := tryFoldPrim(prog, ins, userSyms, mutableSyms); ok {
					prog.Instrs[i] = folded
					changed = true
				}

			case IRLoad:
				if folded, ok := tryFoldLoad(prog, ins, fnEnv, allocEnv, userSyms, nonFlatSyms, mutableSyms); ok {
					prog.Instrs[i] = folded
					changed = true
				}

			case IRSwitch:
				if folded, ok := tryFoldSwitchInstr(prog, ins, fnEnv, allocEnv, userSyms, nonFlatSyms, mutableSyms); ok {
					prog.Instrs[i] = folded
					changed = true
				}
			}
		}

		if runCSE(prog, nonFlatSyms, mutableSyms) {
			changed = true
		}
		if eliminateDeadBindings(prog, fnEnv, userSyms, nonFlatSyms, mutableSyms) {
			changed = true
		}
		if !changed {
			break
		}
	}

	compactReachable(prog)
	ConvertClosures(prog)
}

func collectSymbolSafety(prog *Program) (mutableSyms map[token.StringID]bool, nonFlatSyms map[token.StringID]bool) {
	return collectSymbolSafetyWithFree(prog, collectFreeVarSyms(prog))
}

func collectSymbolSafetyWithFree(prog *Program, freeSyms map[token.StringID]bool) (mutableSyms map[token.StringID]bool, nonFlatSyms map[token.StringID]bool) {
	letBindCounts := make(map[token.StringID]int)
	fnParamCounts := make(map[token.StringID]int)
	mutableSyms = make(map[token.StringID]bool)
	nonFlatSyms = make(map[token.StringID]bool)

	for _, ins := range prog.Instrs {
		switch ins.Kind {
		case IRLet:
			sym := token.StringID(ins.Data)
			if sym != token.NoString {
				letBindCounts[sym]++
				if ins.Flags&IRFlagMutable != 0 {
					mutableSyms[sym] = true
					nonFlatSyms[sym] = true
				}
				if ins.Flags&(IRFlagRec|IRFlagDispose) != 0 {
					nonFlatSyms[sym] = true
				}
			}
		case IRFn:
			param := token.StringID(ins.Data)
			if param != token.NoString {
				fnParamCounts[param]++
			}
		case IRPrim:
			if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo {
				sym := token.StringID(ins.Data)
				if sym != token.NoString {
					mutableSyms[sym] = true
					nonFlatSyms[sym] = true
				}
			} else if ins.SubOp == PrimTryWith {
				sym := token.StringID(ins.Data)
				if sym != token.NoString {
					nonFlatSyms[sym] = true
				}
			}
		case IRStore:
			if ins.SubOp == StoreVar {
				sym := token.StringID(ins.Data)
				if sym != token.NoString {
					mutableSyms[sym] = true
					nonFlatSyms[sym] = true
				}
			}
		}
	}

	for sym, count := range letBindCounts {
		if count+fnParamCounts[sym] > 1 {
			nonFlatSyms[sym] = true
		}
	}
	for sym := range freeSyms {
		if letBindCounts[sym] > 0 {
			nonFlatSyms[sym] = true
		}
	}
	return mutableSyms, nonFlatSyms
}

// collectFreeVarSyms returns symbols referenced by IRVar (or StoreVar) outside
// any enclosing lexical binding in prog (e.g., stdlib modules/builtins).
func collectFreeVarSyms(prog *Program) map[token.StringID]bool {
	free := make(map[token.StringID]bool)
	if prog == nil || len(prog.Instrs) == 0 || prog.Root == NoInstr {
		return free
	}
	bound := make(map[token.StringID]int, 32)
	visited := make([]bool, len(prog.Instrs))
	var trail []token.StringID
	push := func(sym token.StringID) {
		if sym != token.NoString {
			bound[sym]++
			trail = append(trail, sym)
		}
	}
	unwind := func(mark int) {
		for i := len(trail) - 1; i >= mark; i-- {
			sym := trail[i]
			if bound[sym] <= 1 {
				delete(bound, sym)
			} else {
				bound[sym]--
			}
		}
		trail = trail[:mark]
	}
	var walk func(id InstrID)
	walk = func(id InstrID) {
		if id == NoInstr || int(id) >= len(prog.Instrs) || visited[id] {
			return
		}
		visited[id] = true
		ins := prog.Instrs[id]
		switch ins.Kind {
		case IRConst:
			return
		case IRVar:
			sym := token.StringID(ins.Data)
			if sym != token.NoString && bound[sym] == 0 {
				free[sym] = true
			}
		case IRLet:
			sym := token.StringID(ins.Data)
			hasBody := InstrID(ins.Arg1) != NoInstr
			scoped := hasBody && !LetExportsBinding(prog, ins)
			mark := len(trail)
			if ins.Flags&IRFlagRec != 0 {
				var chain []InstrID
				cur := id
				for cur != NoInstr && int(cur) < len(prog.Instrs) {
					cIns := prog.Instrs[cur]
					if cIns.Kind != IRLet || cIns.Flags&IRFlagRec == 0 {
						break
					}
					visited[cur] = true
					chain = append(chain, cur)
					push(token.StringID(cIns.Data))
					nextID := InstrID(cIns.Arg1)
					if nextID == NoInstr || int(nextID) >= len(prog.Instrs) ||
						prog.Instrs[nextID].Kind != IRLet || prog.Instrs[nextID].Flags&IRFlagRec == 0 {
						break
					}
					cur = nextID
				}
				for _, cid := range chain {
					arg0Mark := len(trail)
					walk(InstrID(prog.Instrs[cid].Arg0))
					unwind(arg0Mark)
				}
				lastBody := InstrID(prog.Instrs[chain[len(chain)-1]].Arg1)
				if lastBody != NoInstr {
					walk(lastBody)
					if scoped {
						unwind(mark)
					}
				}
				return
			} else {
				arg0Mark := len(trail)
				walk(InstrID(ins.Arg0))
				unwind(arg0Mark)
				push(sym)
			}
			if hasBody {
				walk(InstrID(ins.Arg1))
				if scoped {
					unwind(mark)
				}
			}
		case IRFn:
			mark := len(trail)
			push(token.StringID(ins.Data))
			walk(InstrID(ins.Arg0))
			unwind(mark)
		case IRApp:
			walk(InstrID(ins.Arg0))
			walk(InstrID(ins.Arg1))
		case IRSwitch:
			walk(InstrID(ins.Arg0))
			auxMark := len(trail)
			walk(InstrID(ins.Aux))
			unwind(auxMark)
			count := uint32(ins.Data)
			for i := uint32(0); i < count; i++ {
				idx := ins.Arg1 + i*2 + 1
				if int(idx) < len(prog.Extra) {
					caseMark := len(trail)
					walk(InstrID(prog.Extra[idx]))
					unwind(caseMark)
				}
			}
		case IRPrim:
			if ins.SubOp == PrimSeqBlock {
				blockMark := len(trail)
				nCh := ins.Arg1
				preBound := make(map[InstrID]bool)
				for i := uint32(0); i < nCh; i++ {
					idx := ins.Arg0 + i
					if int(idx) >= len(prog.Extra) {
						continue
					}
					chID := InstrID(prog.Extra[idx])
					if int(chID) < len(prog.Instrs) {
						ch := prog.Instrs[chID]
						if ch.Kind == IRLet && ch.Flags&IRFlagRec != 0 && InstrID(ch.Arg1) == NoInstr {
							push(token.StringID(ch.Data))
							preBound[chID] = true
						}
					}
				}
				for i := uint32(0); i < nCh; i++ {
					idx := ins.Arg0 + i
					if int(idx) >= len(prog.Extra) {
						continue
					}
					chID := InstrID(prog.Extra[idx])
					if preBound[chID] {
						if !visited[chID] {
							visited[chID] = true
							arg0Mark := len(trail)
							walk(InstrID(prog.Instrs[chID].Arg0))
							unwind(arg0Mark)
						}
						continue
					}
					walk(chID)
				}
				if !SeqBlockExportsLets(prog, ins) {
					unwind(blockMark)
				}
				return
			}
			if ins.SubOp == PrimSprintf {
				for i := uint32(0); i < ins.Arg1; i += 2 {
					idx := ins.Arg0 + i
					if int(idx) < len(prog.Extra) {
						walk(InstrID(prog.Extra[idx]))
					}
				}
				return
			}
			if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo || ins.SubOp == PrimTryWith {
				walk(InstrID(ins.Arg0))
				mark := len(trail)
				push(token.StringID(ins.Data))
				walk(InstrID(ins.Arg1))
				unwind(mark)
				return
			}
			walk(InstrID(ins.Arg0))
			walk(InstrID(ins.Arg1))
		case IRAlloc:
			if ins.SubOp == AllocADT {
				walk(InstrID(ins.Arg0))
				return
			}
			if ins.SubOp == AllocRecord {
				if ins.Flags != 0 {
					walk(InstrID(ins.Aux))
				}
				for i := uint32(0); i+1 < ins.Arg1; i += 2 {
					idx := ins.Arg0 + i + 1
					if int(idx) < len(prog.Extra) {
						walk(InstrID(prog.Extra[idx]))
					}
				}
				return
			}
			for i := uint32(0); i < ins.Arg1; i++ {
				idx := ins.Arg0 + i
				if int(idx) < len(prog.Extra) {
					walk(InstrID(prog.Extra[idx]))
				}
			}
		case IRLoad:
			walk(InstrID(ins.Arg0))
			if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
				walk(InstrID(ins.Arg1))
			}
		case IRStore:
			if ins.SubOp == StoreVar {
				sym := token.StringID(ins.Data)
				if sym != token.NoString && bound[sym] == 0 {
					free[sym] = true
				}
				walk(InstrID(ins.Arg1))
				return
			}
			walk(InstrID(ins.Arg0))
			walk(InstrID(ins.Arg1))
			if ins.SubOp == StoreArrayElem {
				walk(InstrID(ins.Aux))
			}
		}
	}
	walk(prog.Root)
	return free
}

func collectMutatedFieldsReachable(prog *Program, reachable []bool) map[token.StringID]bool {
	var mutated map[token.StringID]bool
	for i, ins := range prog.Instrs {
		if i < len(reachable) && !reachable[i] {
			continue
		}
		if ins.Kind == IRStore && ins.SubOp == StoreRecordField && ins.Data != 0 {
			if mutated == nil {
				mutated = make(map[token.StringID]bool, 4)
			}
			mutated[token.StringID(ins.Data)] = true
		}
	}
	return mutated
}

// compactReachable removes unreachable IRInstr entries and unreferenced Extra
// slices left behind by Optimize, remapping all InstrIDs and Extra offsets in O(N).
func compactReachable(prog *Program) {
	if prog == nil || len(prog.Instrs) == 0 || prog.Root == NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return
	}
	n := len(prog.Instrs)
	reachable := make([]bool, n)
	var mark func(id InstrID)
	mark = func(id InstrID) {
		if id == NoInstr || int(id) >= n || reachable[id] {
			return
		}
		reachable[id] = true
		prog.VisitChildren(id, mark)
	}
	mark(prog.Root)
	if prog.Strings != nil {
		for i, ins := range prog.Instrs {
			if ins.Kind == IRLet && ins.Data != 0 {
				b := prog.Strings.Bytes(token.StringID(ins.Data))
				if (len(b) >= 6 && string(b[:6]) == "bench_") || (len(b) >= 5 && string(b[:5]) == "test_") {
					mark(InstrID(i))
				}
			}
		}
	}

	liveCount := 0
	liveExtra := 0
	firstLive := NoInstr
	for i := 0; i < n; i++ {
		if !reachable[i] {
			continue
		}
		if firstLive == NoInstr {
			firstLive = InstrID(i)
		}
		liveCount++
		ins := prog.Instrs[i]
		switch ins.Kind {
		case IRFn:
			liveExtra += int(ins.Aux)
		case IRSwitch:
			liveExtra += int(ins.Data) * 2
		case IRPrim:
			if ins.SubOp == PrimSeqBlock || ins.SubOp == PrimSprintf {
				liveExtra += int(ins.Arg1)
			}
		case IRAlloc:
			if ins.SubOp != AllocADT {
				liveExtra += int(ins.Arg1)
			}
		}
	}
	if liveCount == n && liveExtra == len(prog.Extra) {
		return
	}

	// Preserve LoadADTPayload's non-zero Arg1 fallback sentinel: if any reachable
	// LoadADTPayload uses firstLive as its fallback, reserve slot 0 so no fallback
	// ever remaps to InstrID(0).
	reserveZero := false
	if firstLive != NoInstr {
		for i := 0; i < n; i++ {
			if !reachable[i] {
				continue
			}
			ins := prog.Instrs[i]
			if ins.Kind == IRLoad && ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) == firstLive {
				reserveZero = true
				break
			}
		}
	}

	remap := make([]InstrID, n)
	for i := range remap {
		remap[i] = NoInstr
	}
	nextID := InstrID(0)
	if reserveZero {
		nextID = 1
	}
	for i := 0; i < n; i++ {
		if reachable[i] {
			remap[i] = nextID
			nextID++
		}
	}

	mapID := func(raw uint32) uint32 {
		if InstrID(raw) == NoInstr || int(raw) >= n {
			return raw
		}
		return uint32(remap[raw])
	}

	newInstrs := make([]IRInstr, 0, int(nextID))
	if reserveZero {
		newInstrs = append(newInstrs, IRInstr{Kind: IRConst, SubOp: ConstUnit})
	}
	newExtra := make([]uint32, 0, liveExtra)

	for i := 0; i < n; i++ {
		if !reachable[i] {
			continue
		}
		ins := prog.Instrs[i]
		switch ins.Kind {
		case IRConst, IRVar:
		case IRLet, IRApp:
			ins.Arg0 = mapID(ins.Arg0)
			ins.Arg1 = mapID(ins.Arg1)
		case IRFn:
			ins.Arg0 = mapID(ins.Arg0)
			if ins.Aux > 0 && int(ins.Arg1+ins.Aux) <= len(prog.Extra) {
				start := uint32(len(newExtra))
				newExtra = append(newExtra, prog.Extra[ins.Arg1:ins.Arg1+ins.Aux]...)
				ins.Arg1 = start
			}
		case IRSwitch:
			ins.Arg0 = mapID(ins.Arg0)
			ins.Aux = mapID(ins.Aux)
			count := uint32(ins.Data)
			if count > 0 && int(ins.Arg1+count*2) <= len(prog.Extra) {
				start := uint32(len(newExtra))
				for c := uint32(0); c < count; c++ {
					newExtra = append(newExtra, prog.Extra[ins.Arg1+c*2], mapID(prog.Extra[ins.Arg1+c*2+1]))
				}
				ins.Arg1 = start
			}
		case IRPrim:
			switch ins.SubOp {
			case PrimSeqBlock:
				if ins.Arg1 > 0 && int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
					start := uint32(len(newExtra))
					for k := uint32(0); k < ins.Arg1; k++ {
						newExtra = append(newExtra, mapID(prog.Extra[ins.Arg0+k]))
					}
					ins.Arg0 = start
				}
			case PrimSprintf:
				if ins.Arg1 > 0 && int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
					start := uint32(len(newExtra))
					for k := uint32(0); k < ins.Arg1; k++ {
						v := prog.Extra[ins.Arg0+k]
						if k%2 == 0 {
							v = mapID(v)
						}
						newExtra = append(newExtra, v)
					}
					ins.Arg0 = start
				}
			case PrimNeg, PrimNot, PrimRaise, PrimSeqGen:
				ins.Arg0 = mapID(ins.Arg0)
			default:
				ins.Arg0 = mapID(ins.Arg0)
				ins.Arg1 = mapID(ins.Arg1)
			}
		case IRAlloc:
			switch ins.SubOp {
			case AllocTuple, AllocArray, AllocList:
				if ins.Arg1 > 0 && int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
					start := uint32(len(newExtra))
					for k := uint32(0); k < ins.Arg1; k++ {
						newExtra = append(newExtra, mapID(prog.Extra[ins.Arg0+k]))
					}
					ins.Arg0 = start
				}
			case AllocRecord:
				if ins.Flags != 0 {
					ins.Aux = mapID(ins.Aux)
				}
				if ins.Arg1 > 0 && int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
					start := uint32(len(newExtra))
					for k := uint32(0); k < ins.Arg1; k++ {
						v := prog.Extra[ins.Arg0+k]
						if k%2 == 1 {
							v = mapID(v)
						}
						newExtra = append(newExtra, v)
					}
					ins.Arg0 = start
				}
			case AllocADT:
				ins.Arg0 = mapID(ins.Arg0)
			}
		case IRLoad:
			ins.Arg0 = mapID(ins.Arg0)
			if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
				ins.Arg1 = mapID(ins.Arg1)
			}
		case IRStore:
			switch ins.SubOp {
			case StoreVar:
				ins.Arg1 = mapID(ins.Arg1)
			case StoreArrayElem:
				ins.Arg0 = mapID(ins.Arg0)
				ins.Arg1 = mapID(ins.Arg1)
				ins.Aux = mapID(ins.Aux)
			case StoreRecordField:
				ins.Arg0 = mapID(ins.Arg0)
				ins.Arg1 = mapID(ins.Arg1)
			}
		}
		newInstrs = append(newInstrs, ins)
	}

	prog.Instrs = newInstrs
	prog.Extra = newExtra
	prog.Root = remap[prog.Root]
}

func resolveKnownAlloc(prog *Program, id InstrID, fnEnv, allocEnv map[token.StringID]IRInstr, userSyms, nonFlatSyms, mutableSyms map[token.StringID]bool) (IRInstr, bool) {
	if id == NoInstr || int(id) >= len(prog.Instrs) {
		return IRInstr{}, false
	}
	ins := prog.Instrs[id]
	if ins.Kind == IRVar {
		sym := token.StringID(ins.Data)
		if !nonFlatSyms[sym] {
			if lookedUp, ok := allocEnv[sym]; ok {
				ins = lookedUp
			}
		}
	}
	if ins.Kind == IRAlloc && isPureExpr(prog, ins, fnEnv, userSyms, mutableSyms) {
		return ins, true
	}
	return IRInstr{}, false
}

func resolveStdlibQualName(prog *Program, ins IRInstr, userSyms, nonFlatSyms map[token.StringID]bool) string {
	if prog == nil || prog.Strings == nil {
		return ""
	}
	var qSym token.StringID
	if ins.Kind == IRLoad && ins.SubOp == LoadRecordField && ins.Aux != 0 {
		if int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == IRVar {
			recvSym := token.StringID(prog.Instrs[ins.Arg0].Data)
			if recvSym != token.NoString && (userSyms[recvSym] || nonFlatSyms[recvSym]) {
				return ""
			}
		}
		qSym = token.StringID(ins.Aux)
	} else if ins.Kind == IRVar && ins.Data != 0 {
		qSym = token.StringID(ins.Data)
	}
	if qSym != token.NoString && !userSyms[qSym] && !nonFlatSyms[qSym] {
		return prog.Strings.String(qSym)
	}
	return ""
}

func freshOptSym(prog *Program, base token.StringID, state *optInlineState) token.StringID {
	var stackBuf [64]byte
	var buf []byte
	if prog.Strings != nil && base != token.NoString {
		buf = append(stackBuf[:0], prog.Strings.Bytes(base)...)
	} else {
		buf = append(stackBuf[:0], "__inl"...)
	}
	buf = append(buf, '$', 'i')
	baseLen := len(buf)

	if state != nil {
		if state.usedSyms == nil {
			used := make(map[token.StringID]bool, 32)
			for i := range prog.Instrs {
				ins := prog.Instrs[i]
				switch ins.Kind {
				case IRVar, IRLet, IRFn:
					if sym := token.StringID(ins.Data); sym != token.NoString {
						used[sym] = true
					}
				case IRPrim:
					if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo || ins.SubOp == PrimTryWith {
						if sym := token.StringID(ins.Data); sym != token.NoString {
							used[sym] = true
						}
					}
				case IRStore:
					if ins.SubOp == StoreVar {
						if sym := token.StringID(ins.Data); sym != token.NoString {
							used[sym] = true
						}
					}
				}
			}
			state.usedSyms = used
		}
		for {
			state.freshCounter++
			cand := strconv.AppendInt(buf[:baseLen], int64(state.freshCounter), 10)
			sym := prog.Strings.Intern(cand)
			if !state.usedSyms[sym] {
				state.usedSyms[sym] = true
				return sym
			}
		}
	}

	// Fallback without state: decimal suffix probe (never unary padding).
	for n := int64(len(prog.Instrs)); ; n++ {
		cand := strconv.AppendInt(buf[:baseLen], n, 10)
		if _, exists := prog.Strings.Lookup(cand); !exists {
			return prog.Strings.Intern(cand)
		}
	}
}

func isPureExpr(prog *Program, ins IRInstr, fnEnv map[token.StringID]IRInstr, userSyms, mutableSyms map[token.StringID]bool) bool {
	return isPureExprDepth(prog, ins, fnEnv, userSyms, mutableSyms, 0)
}

func isPureExprDepth(prog *Program, ins IRInstr, fnEnv map[token.StringID]IRInstr, userSyms, mutableSyms map[token.StringID]bool, depth int) bool {
	if depth > 8 {
		return false
	}
	switch ins.Kind {
	case IRConst, IRFn:
		return true
	case IRVar:
		return !mutableSyms[token.StringID(ins.Data)]
	case IRLet:
		if ins.Flags != 0 || int(ins.Arg0) >= len(prog.Instrs) || !isPureExprDepth(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms, depth+1) {
			return false
		}
		if InstrID(ins.Arg1) != NoInstr {
			return int(ins.Arg1) < len(prog.Instrs) && isPureExprDepth(prog, prog.Instrs[ins.Arg1], fnEnv, userSyms, mutableSyms, depth+1)
		}
		return true
	case IRSwitch:
		if int(ins.Arg0) >= len(prog.Instrs) || !isPureExprDepth(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms, depth+1) {
			return false
		}
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			idx := ins.Arg1 + i*2 + 1
			if int(idx) >= len(prog.Extra) || int(prog.Extra[idx]) >= len(prog.Instrs) ||
				!isPureExprDepth(prog, prog.Instrs[prog.Extra[idx]], fnEnv, userSyms, mutableSyms, depth+1) {
				return false
			}
		}
		if InstrID(ins.Aux) != NoInstr {
			return int(ins.Aux) < len(prog.Instrs) && isPureExprDepth(prog, prog.Instrs[ins.Aux], fnEnv, userSyms, mutableSyms, depth+1)
		}
		return true
	case IRPrim:
		switch ins.SubOp {
		case PrimSeqBlock:
			for i := uint32(0); i < ins.Arg1; i++ {
				idx := ins.Arg0 + i
				if int(idx) >= len(prog.Extra) || int(prog.Extra[idx]) >= len(prog.Instrs) ||
					!isPureExprDepth(prog, prog.Instrs[prog.Extra[idx]], fnEnv, userSyms, mutableSyms, depth+1) {
					return false
				}
			}
			return true
		case PrimSprintf:
			for i := uint32(0); i < ins.Arg1; i += 2 {
				idx := ins.Arg0 + i
				if int(idx) >= len(prog.Extra) || int(prog.Extra[idx]) >= len(prog.Instrs) ||
					!isPureExprDepth(prog, prog.Instrs[prog.Extra[idx]], fnEnv, userSyms, mutableSyms, depth+1) {
					return false
				}
			}
			return true
		case PrimNeg, PrimNot:
			return int(ins.Arg0) < len(prog.Instrs) && isPureExprDepth(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms, depth+1)
		case PrimAdd, PrimSub, PrimMul, PrimEq, PrimNeq, PrimLt, PrimLe, PrimGt, PrimGe, PrimAnd, PrimOr, PrimCons:
			return int(ins.Arg0) < len(prog.Instrs) && int(ins.Arg1) < len(prog.Instrs) &&
				isPureExprDepth(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms, depth+1) &&
				isPureExprDepth(prog, prog.Instrs[ins.Arg1], fnEnv, userSyms, mutableSyms, depth+1)
		}
	case IRAlloc:
		switch ins.SubOp {
		case AllocADT:
			if InstrID(ins.Arg0) == NoInstr {
				return true
			}
			return int(ins.Arg0) < len(prog.Instrs) && isPureExprDepth(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms, depth+1)
		case AllocTuple, AllocList:
			for i := uint32(0); i < ins.Arg1; i++ {
				idx := ins.Arg0 + i
				if int(idx) >= len(prog.Extra) || int(prog.Extra[idx]) >= len(prog.Instrs) ||
					!isPureExprDepth(prog, prog.Instrs[prog.Extra[idx]], fnEnv, userSyms, mutableSyms, depth+1) {
					return false
				}
			}
			return true
		case AllocRecord:
			if ins.Flags != 0 {
				if int(ins.Aux) >= len(prog.Instrs) || !isPureExprDepth(prog, prog.Instrs[ins.Aux], fnEnv, userSyms, mutableSyms, depth+1) {
					return false
				}
			}
			for i := uint32(0); i+1 < ins.Arg1; i += 2 {
				valIdx := ins.Arg0 + i + 1
				if int(valIdx) >= len(prog.Extra) || int(prog.Extra[valIdx]) >= len(prog.Instrs) ||
					!isPureExprDepth(prog, prog.Instrs[prog.Extra[valIdx]], fnEnv, userSyms, mutableSyms, depth+1) {
					return false
				}
			}
			return true
		}
	case IRLoad:
		switch ins.SubOp {
		case LoadRecordField:
			if prog.mutatedFields[token.StringID(ins.Data)] {
				return false
			}
			return int(ins.Arg0) < len(prog.Instrs) && isPureExprDepth(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms, depth+1)
		case LoadADTPayload:
			if int(ins.Arg0) >= len(prog.Instrs) || !isPureExprDepth(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms, depth+1) {
				return false
			}
			if ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
				return int(ins.Arg1) < len(prog.Instrs) && isPureExprDepth(prog, prog.Instrs[ins.Arg1], fnEnv, userSyms, mutableSyms, depth+1)
			}
			return true
		case LoadTupleElem, LoadADTTag, LoadListHead, LoadListTail, LoadListIsEmpty:
			return int(ins.Arg0) < len(prog.Instrs) && isPureExprDepth(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms, depth+1)
		}
	case IRApp:
		var revBuf [8]InstrID
		if qualName, _, revArgs, ok := unwindStdlibAppBuf(prog, ins, userSyms, mutableSyms, &revBuf); ok {
			switch len(revArgs) {
			case 1:
				switch qualName {
				case "Option.isSome", "Option.isNone", "Result.isOk", "Result.isError",
					"List.isEmpty", "List.length", "List.rev":
					return int(revArgs[0]) < len(prog.Instrs) && isPureExprDepth(prog, prog.Instrs[revArgs[0]], fnEnv, userSyms, mutableSyms, depth+1)
				}
			case 2:
				switch qualName {
				case "List.map", "Option.map", "Result.map", "List.filter":
					return int(revArgs[0]) < len(prog.Instrs) && int(revArgs[1]) < len(prog.Instrs) &&
						isPureExprDepth(prog, prog.Instrs[revArgs[0]], fnEnv, userSyms, mutableSyms, depth+1) &&
						isPureCurriedCallbackDepth(prog, revArgs[1], 1, fnEnv, userSyms, mutableSyms, depth+1)
				}
			}
		}
	}
	return false
}
