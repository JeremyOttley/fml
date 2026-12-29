package ir

import (
	"bytes"
	"fml/internal/token"
)

const multiScopeID = ^uint32(0)

type liveScopeInfo struct {
	nodeScope    []uint32 // 0 = unreachable, multiScopeID = reached in >=2 distinct scopes
	enterTime    []uint32 // DFS entry timestamp on first visit
	exitTime     []uint32 // DFS exit timestamp on first visit
	uses         []uint32 // dense live-use count indexed by token.StringID (for ID < len(uses))
	soleVarPlus1 []uint32 // dense sole IRVar InstrID+1 indexed by token.StringID (0 = none/multiple)
	usesOverflow map[token.StringID]uint32
	soleOverflow map[token.StringID]InstrID
}

func (info *liveScopeInfo) addUse(sym token.StringID, varID InstrID) {
	if sym == token.NoString {
		return
	}
	if int(sym) < len(info.uses) {
		info.uses[sym]++
		if info.uses[sym] == 1 && varID != NoInstr {
			info.soleVarPlus1[sym] = uint32(varID) + 1
		} else {
			info.soleVarPlus1[sym] = 0
		}
		return
	}
	if info.usesOverflow == nil {
		info.usesOverflow = make(map[token.StringID]uint32)
	}
	info.usesOverflow[sym]++
	if info.usesOverflow[sym] == 1 && varID != NoInstr {
		if info.soleOverflow == nil {
			info.soleOverflow = make(map[token.StringID]InstrID)
		}
		info.soleOverflow[sym] = varID
	} else if info.soleOverflow != nil {
		delete(info.soleOverflow, sym)
	}
}

func (info *liveScopeInfo) useCount(sym token.StringID) uint32 {
	if int(sym) < len(info.uses) {
		return info.uses[sym]
	}
	return info.usesOverflow[sym]
}

func (info *liveScopeInfo) clearUses(sym token.StringID) {
	if int(sym) < len(info.uses) {
		info.uses[sym] = 0
		info.soleVarPlus1[sym] = 0
		return
	}
	if info.usesOverflow != nil {
		info.usesOverflow[sym] = 0
	}
	if info.soleOverflow != nil {
		delete(info.soleOverflow, sym)
	}
}

func (info *liveScopeInfo) soleVarID(sym token.StringID) (InstrID, bool) {
	if int(sym) < len(info.soleVarPlus1) {
		v := info.soleVarPlus1[sym]
		if v == 0 {
			return NoInstr, false
		}
		return InstrID(v - 1), true
	}
	if info.soleOverflow == nil {
		return NoInstr, false
	}
	id, ok := info.soleOverflow[sym]
	return id, ok
}

// analyzeLiveAndSameScopeUses computes reachability, total live symbol uses,
// substitution scope IDs (partitioned at IRFn, loop, and IRStore boundaries),
// DFS enter/exit timestamps, and each single-use symbol's sole IRVar InstrID
// in a single O(N) pass.
func analyzeLiveAndSameScopeUses(prog *Program) liveScopeInfo {
	n := len(prog.Instrs)
	maxSym := 0
	for i := 0; i < n; i++ {
		ins := prog.Instrs[i]
		var s int
		switch ins.Kind {
		case IRVar, IRLet, IRFn:
			s = int(token.StringID(ins.Data))
		case IRStore:
			if ins.SubOp == StoreVar {
				s = int(token.StringID(ins.Data))
			}
		case IRPrim:
			if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo || ins.SubOp == PrimTryWith {
				s = int(token.StringID(ins.Data))
			}
		}
		if s > maxSym {
			maxSym = s
		}
	}
	symCap := 0
	if maxSym > 0 {
		symCap = maxSym + 1
		if symCap > 4096 {
			symCap = 4096
		}
	}
	slab := make([]uint32, n*3+symCap*2)
	info := liveScopeInfo{
		nodeScope:    slab[0:n],
		enterTime:    slab[n : n*2],
		exitTime:     slab[n*2 : n*3],
		uses:         slab[n*3 : n*3+symCap],
		soleVarPlus1: slab[n*3+symCap : n*3+symCap*2],
	}

	var nextScope uint32 = 2
	var tick uint32
	var walk func(id InstrID, curScope uint32)
	walk = func(id InstrID, curScope uint32) {
		if id == NoInstr || int(id) >= len(prog.Instrs) {
			return
		}
		prevScope := info.nodeScope[id]
		firstVisit := prevScope == 0
		if !firstVisit {
			if prevScope == curScope || prevScope == multiScopeID {
				return
			}
			curScope = multiScopeID
		}
		info.nodeScope[id] = curScope
		if firstVisit {
			tick++
			info.enterTime[id] = tick
		}

		ins := prog.Instrs[id]
		switch ins.Kind {
		case IRConst:
		case IRVar:
			if firstVisit {
				info.addUse(token.StringID(ins.Data), id)
			}
		case IRLet, IRApp:
			walk(InstrID(ins.Arg0), curScope)
			walk(InstrID(ins.Arg1), curScope)
		case IRFn:
			if firstVisit {
				childScope := nextScope
				nextScope++
				walk(InstrID(ins.Arg0), childScope)
			}
		case IRSwitch:
			walk(InstrID(ins.Arg0), curScope)
			walk(InstrID(ins.Aux), curScope)
			count := uint32(ins.Data)
			for i := uint32(0); i < count; i++ {
				idx := ins.Arg1 + i*2 + 1
				if int(idx) < len(prog.Extra) {
					walk(InstrID(prog.Extra[idx]), curScope)
				}
			}
		case IRPrim:
			switch ins.SubOp {
			case PrimWhile, PrimForIn, PrimForTo:
				if firstVisit {
					s0 := nextScope
					nextScope++
					walk(InstrID(ins.Arg0), s0)
					s1 := nextScope
					nextScope++
					walk(InstrID(ins.Arg1), s1)
				}
			case PrimSeqBlock:
				for i := uint32(0); i < ins.Arg1; i++ {
					if int(ins.Arg0+i) < len(prog.Extra) {
						walk(InstrID(prog.Extra[ins.Arg0+i]), curScope)
					}
				}
			case PrimSprintf:
				for i := uint32(0); i < ins.Arg1; i += 2 {
					if int(ins.Arg0+i) < len(prog.Extra) {
						walk(InstrID(prog.Extra[ins.Arg0+i]), curScope)
					}
				}
			case PrimNeg, PrimNot, PrimRaise, PrimSeqGen:
				walk(InstrID(ins.Arg0), curScope)
			default:
				walk(InstrID(ins.Arg0), curScope)
				walk(InstrID(ins.Arg1), curScope)
			}
		case IRAlloc:
			switch ins.SubOp {
			case AllocADT:
				walk(InstrID(ins.Arg0), curScope)
			case AllocRecord:
				if ins.Flags != 0 {
					walk(InstrID(ins.Aux), curScope)
				}
				for i := uint32(0); i+1 < ins.Arg1; i += 2 {
					if int(ins.Arg0+i+1) < len(prog.Extra) {
						walk(InstrID(prog.Extra[ins.Arg0+i+1]), curScope)
					}
				}
			case AllocTuple, AllocList, AllocArray:
				for i := uint32(0); i < ins.Arg1; i++ {
					if int(ins.Arg0+i) < len(prog.Extra) {
						walk(InstrID(prog.Extra[ins.Arg0+i]), curScope)
					}
				}
			}
		case IRLoad:
			if firstVisit && ins.SubOp == LoadRecordField && ins.Aux != 0 {
				info.addUse(token.StringID(ins.Aux), NoInstr)
			}
			walk(InstrID(ins.Arg0), curScope)
			if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
				walk(InstrID(ins.Arg1), curScope)
			}
		case IRStore:
			if firstVisit {
				if ins.SubOp == StoreVar && ins.Data != 0 {
					info.addUse(token.StringID(ins.Data), NoInstr)
				}
				s := nextScope
				nextScope++
				switch ins.SubOp {
				case StoreVar:
					walk(InstrID(ins.Arg1), s)
				case StoreArrayElem:
					walk(InstrID(ins.Arg0), s)
					walk(InstrID(ins.Arg1), s)
					walk(InstrID(ins.Aux), s)
				case StoreRecordField:
					walk(InstrID(ins.Arg0), s)
					walk(InstrID(ins.Arg1), s)
				}
			}
		}

		if firstVisit {
			info.exitTime[id] = tick
		}
	}

	walk(prog.Root, 1)
	if prog.Strings != nil {
		for _, ins := range prog.Instrs {
			if ins.Kind == IRLet && ins.Data != 0 {
				sym := token.StringID(ins.Data)
				b := prog.Strings.Bytes(sym)
				if (len(b) >= 6 && string(b[:6]) == "bench_") || (len(b) >= 5 && string(b[:5]) == "test_") {
					info.addUse(sym, NoInstr)
					s := nextScope
					nextScope++
					walk(InstrID(ins.Arg0), s)
				}
			}
		}
	}
	return info
}

func eliminateDeadBindings(prog *Program, fnEnv map[token.StringID]IRInstr, userSyms, nonFlatSyms, mutableSyms map[token.StringID]bool) bool {
	changed := false
	info := analyzeLiveAndSameScopeUses(prog)

	var elimTargetPlus1 []uint32
	setElim := func(id, target InstrID) {
		if elimTargetPlus1 == nil {
			elimTargetPlus1 = make([]uint32, len(prog.Instrs))
		}
		elimTargetPlus1[id] = uint32(target) + 1
	}

	// 1a. Substitute single-use same-scope pure primitives in scoped IRLet bindings
	// before any in-place IRLet collapse can copy an IRVar into a new InstrID slot.
	for i := 0; i < len(prog.Instrs); i++ {
		if i < len(info.nodeScope) && info.nodeScope[i] == 0 {
			continue
		}
		ins := prog.Instrs[i]
		if ins.Kind != IRLet || ins.Flags != 0 || InstrID(ins.Arg1) == NoInstr ||
			int(ins.Arg0) >= len(prog.Instrs) || int(ins.Arg1) >= len(prog.Instrs) {
			continue
		}
		sym := token.StringID(ins.Data)
		if nonFlatSyms[sym] || info.useCount(sym) != 1 {
			continue
		}
		varID, ok := info.soleVarID(sym)
		if !ok || int(varID) >= len(prog.Instrs) || prog.Instrs[varID].Kind != IRVar {
			continue
		}
		letScope := info.nodeScope[i]
		if letScope == 0 || letScope == multiScopeID || info.nodeScope[varID] != letScope {
			continue
		}
		if info.enterTime[varID] < info.enterTime[ins.Arg1] || info.enterTime[varID] > info.exitTime[ins.Arg1] {
			continue
		}
		rhs := prog.Instrs[ins.Arg0]
		if !isInlinablePurePrim(prog, rhs, fnEnv, userSyms, mutableSyms) {
			continue
		}
		prog.Instrs[varID] = rhs
		info.clearUses(sym)
		setElim(InstrID(i), InstrID(ins.Arg1))
		changed = true
	}

	// 1b. Eliminate scoped `let x = rhs in x`, unused pure `let`, and substituted `let`s.
	for i := 0; i < len(prog.Instrs); i++ {
		if i < len(info.nodeScope) && info.nodeScope[i] == 0 {
			continue
		}
		if elimTargetPlus1 != nil && elimTargetPlus1[i] != 0 {
			continue
		}
		ins := prog.Instrs[i]
		if ins.Kind != IRLet || ins.Flags != 0 || InstrID(ins.Arg1) == NoInstr ||
			int(ins.Arg0) >= len(prog.Instrs) || int(ins.Arg1) >= len(prog.Instrs) {
			continue
		}
		sym := token.StringID(ins.Data)
		if nonFlatSyms[sym] {
			continue
		}
		bodyIns := prog.Instrs[ins.Arg1]
		if bodyIns.Kind == IRVar && token.StringID(bodyIns.Data) == sym {
			setElim(InstrID(i), InstrID(ins.Arg0))
			changed = true
			continue
		}
		if info.useCount(sym) == 0 && isPureExpr(prog, prog.Instrs[ins.Arg0], fnEnv, userSyms, mutableSyms) {
			setElim(InstrID(i), InstrID(ins.Arg1))
			changed = true
		}
	}

	if elimTargetPlus1 != nil {
		for i := 0; i < len(elimTargetPlus1); i++ {
			if elimTargetPlus1[i] == 0 {
				continue
			}
			target := InstrID(elimTargetPlus1[i] - 1)
			steps := 0
			for int(target) < len(elimTargetPlus1) && elimTargetPlus1[target] != 0 {
				next := InstrID(elimTargetPlus1[target] - 1)
				if next == target || steps >= len(elimTargetPlus1) {
					break
				}
				target = next
				steps++
			}
			cur := InstrID(i)
			for cur != target && int(cur) < len(elimTargetPlus1) && elimTargetPlus1[cur] != 0 {
				next := InstrID(elimTargetPlus1[cur] - 1)
				elimTargetPlus1[cur] = uint32(target) + 1
				if next == cur {
					break
				}
				cur = next
			}
			if int(target) < len(prog.Instrs) && target != InstrID(i) {
				prog.Instrs[i] = prog.Instrs[target]
			}
		}
	}

	// 2. Recompute reachable variable uses and scope info from Root if step 1 modified bindings
	if changed {
		info = analyzeLiveAndSameScopeUses(prog)
	}

	// 3a. Fuse single-use pure primitives inside PrimSeqBlock instructions before any
	// PrimSeqBlock collapse can copy an IRVar into a new InstrID slot.
	var substitutedLet []bool
	for i := 0; i < len(prog.Instrs); i++ {
		if i < len(info.nodeScope) && info.nodeScope[i] == 0 {
			continue
		}
		ins := prog.Instrs[i]
		if ins.Kind != IRPrim || ins.SubOp != PrimSeqBlock || ins.Arg1 < 2 || int(ins.Arg0+ins.Arg1) > len(prog.Extra) {
			continue
		}
		blockExit := info.exitTime[i]
		for j := uint32(0); j < ins.Arg1-1; j++ {
			chID := InstrID(prog.Extra[ins.Arg0+j])
			if int(chID) >= len(prog.Instrs) {
				continue
			}
			chIns := prog.Instrs[chID]
			if chIns.Kind != IRLet || chIns.Flags != 0 || InstrID(chIns.Arg1) != NoInstr ||
				int(chIns.Arg0) >= len(prog.Instrs) {
				continue
			}
			sym := token.StringID(chIns.Data)
			if nonFlatSyms[sym] || info.useCount(sym) != 1 {
				continue
			}
			varID, ok := info.soleVarID(sym)
			if !ok || int(varID) >= len(prog.Instrs) || prog.Instrs[varID].Kind != IRVar {
				continue
			}
			letScope := info.nodeScope[chID]
			if letScope == 0 || letScope == multiScopeID || info.nodeScope[varID] != letScope {
				continue
			}
			if info.enterTime[varID] <= info.exitTime[chID] || info.enterTime[varID] > blockExit {
				continue
			}
			rhs := prog.Instrs[chIns.Arg0]
			if !isInlinablePurePrim(prog, rhs, fnEnv, userSyms, mutableSyms) {
				continue
			}
			prog.Instrs[varID] = rhs
			info.clearUses(sym)
			if substitutedLet == nil {
				substitutedLet = make([]bool, len(prog.Instrs))
			}
			substitutedLet[chID] = true
			changed = true
		}
	}

	// 3b. Prune dead pure non-final elements and collapse single-element/trailing bindings in PrimSeqBlock instructions
	for i := 0; i < len(prog.Instrs); i++ {
		if i < len(info.nodeScope) && info.nodeScope[i] == 0 {
			continue
		}
		ins := prog.Instrs[i]
		if ins.Kind != IRPrim || ins.SubOp != PrimSeqBlock || ins.Arg1 == 0 {
			continue
		}
		if ins.Arg1 == 1 {
			chID := InstrID(prog.Extra[ins.Arg0])
			if int(chID) < len(prog.Instrs) {
				prog.Instrs[i] = prog.Instrs[chID]
				changed = true
			}
			continue
		}
		kept := make([]InstrID, 0, ins.Arg1)
		for j := uint32(0); j < ins.Arg1; j++ {
			chID := InstrID(prog.Extra[ins.Arg0+j])
			isLast := j == ins.Arg1-1
			if !isLast && int(chID) < len(prog.Instrs) {
				if substitutedLet != nil && substitutedLet[chID] {
					continue
				}
				chIns := prog.Instrs[chID]
				if chIns.Kind == IRConst || chIns.Kind == IRVar {
					changed = true
					continue
				}
				if chIns.Kind == IRLet && chIns.Flags == 0 && InstrID(chIns.Arg1) == NoInstr &&
					int(chIns.Arg0) < len(prog.Instrs) {
					sym := token.StringID(chIns.Data)
					rhs := prog.Instrs[chIns.Arg0]
					if !nonFlatSyms[sym] && info.useCount(sym) == 0 && isPureExpr(prog, rhs, fnEnv, userSyms, mutableSyms) {
						changed = true
						continue
					}
				}
			}
			// If the final child of a PrimSeqBlock is itself a PrimSeqBlock, splice its children flat
			if isLast && int(chID) < len(prog.Instrs) {
				chIns := prog.Instrs[chID]
				if chIns.Kind == IRPrim && chIns.SubOp == PrimSeqBlock && chIns.Arg1 > 0 && int(chIns.Arg0+chIns.Arg1) <= len(prog.Extra) {
					for k := uint32(0); k < chIns.Arg1; k++ {
						kept = append(kept, InstrID(prog.Extra[chIns.Arg0+k]))
					}
					changed = true
					continue
				}
			}
			kept = append(kept, chID)
		}
		// Collapse trailing `[..., IRLet(x, rhs), IRVar(x)]` into `[..., rhs]` when x has 1 use
		if len(kept) >= 2 {
			prevID := kept[len(kept)-2]
			lastID := kept[len(kept)-1]
			if int(prevID) < len(prog.Instrs) && int(lastID) < len(prog.Instrs) {
				prevIns := prog.Instrs[prevID]
				lastIns := prog.Instrs[lastID]
				if prevIns.Kind == IRLet && prevIns.Flags == 0 && InstrID(prevIns.Arg1) == NoInstr &&
					lastIns.Kind == IRVar && lastIns.Data == prevIns.Data && prevIns.Data != 0 {
					sym := token.StringID(prevIns.Data)
					if !nonFlatSyms[sym] && info.useCount(sym) == 1 {
						kept[len(kept)-2] = InstrID(prevIns.Arg0)
						kept = kept[:len(kept)-1]
						info.clearUses(sym)
						changed = true
					}
				}
			}
		}
		if len(kept) == 1 && int(kept[0]) < len(prog.Instrs) {
			prog.Instrs[i] = prog.Instrs[kept[0]]
			changed = true
		} else if uint32(len(kept)) != ins.Arg1 {
			start, count := prog.AddExtra(kept)
			prog.Instrs[i].Arg0 = start
			prog.Instrs[i].Arg1 = count
			changed = true
		}
	}

	return changed
}

func isInlinablePurePrim(prog *Program, ins IRInstr, fnEnv map[token.StringID]IRInstr, userSyms, mutableSyms map[token.StringID]bool) bool {
	if ins.Kind != IRPrim {
		return false
	}
	switch ins.SubOp {
	case PrimNeg, PrimNot, PrimAdd, PrimSub, PrimMul, PrimEq, PrimNeq, PrimLt, PrimLe, PrimGt, PrimGe, PrimAnd, PrimOr:
		return isPureExpr(prog, ins, fnEnv, userSyms, mutableSyms)
	}
	return false
}

func computeLiveSymbolUses(prog *Program) map[token.StringID]int {
	uses, _ := computeLiveSymbolUsesAndReachable(prog)
	return uses
}

func computeLiveSymbolUsesAndReachable(prog *Program) (map[token.StringID]int, []bool) {
	return computeLiveSymbolUsesAndReachableReuse(prog, make(map[token.StringID]int), nil)
}

func computeLiveSymbolUsesAndReachableReuse(prog *Program, uses map[token.StringID]int, visited []bool) (map[token.StringID]int, []bool) {
	if uses == nil {
		uses = make(map[token.StringID]int)
	} else {
		clear(uses)
	}
	n := len(prog.Instrs)
	if cap(visited) < n {
		visited = make([]bool, n)
	} else {
		visited = visited[:n]
		clear(visited)
	}
	markReachableUses(prog, prog.Root, uses, visited)
	if prog.Strings != nil {
		benchPrefix := []byte("bench_")
		testPrefix := []byte("test_")
		for _, ins := range prog.Instrs {
			if ins.Kind == IRLet && ins.Data != 0 {
				sym := token.StringID(ins.Data)
				nameBytes := prog.Strings.Bytes(sym)
				if bytes.HasPrefix(nameBytes, benchPrefix) || bytes.HasPrefix(nameBytes, testPrefix) {
					uses[sym]++
					markReachableUses(prog, InstrID(ins.Arg0), uses, visited)
				}
			}
		}
	}
	return uses, visited
}

func markReachableUses(prog *Program, root InstrID, uses map[token.StringID]int, visited []bool) {
	nInstr := len(prog.Instrs)
	if root == NoInstr || int(root) >= nInstr || visited[root] {
		return
	}
	var stackBuf [64]InstrID
	stack := append(stackBuf[:0], root)
	push := func(cid InstrID) {
		if cid != NoInstr && int(cid) < nInstr && !visited[cid] {
			stack = append(stack, cid)
		}
	}
	for len(stack) > 0 {
		id := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if visited[id] {
			continue
		}
		visited[id] = true
		ins := prog.Instrs[id]

		switch ins.Kind {
		case IRConst:
			// Leaf
		case IRVar:
			sym := token.StringID(ins.Data)
			if sym != token.NoString {
				uses[sym]++
			}
		case IRLet, IRApp:
			push(InstrID(ins.Arg1))
			push(InstrID(ins.Arg0))
		case IRFn:
			push(InstrID(ins.Arg0))
		case IRSwitch:
			count := uint32(ins.Data)
			for i := count; i > 0; i-- {
				idx := ins.Arg1 + (i-1)*2 + 1
				if int(idx) < len(prog.Extra) {
					push(InstrID(prog.Extra[idx]))
				}
			}
			push(InstrID(ins.Aux))
			push(InstrID(ins.Arg0))
		case IRPrim:
			switch ins.SubOp {
			case PrimSeqBlock:
				for i := ins.Arg1; i > 0; i-- {
					idx := ins.Arg0 + i - 1
					if int(idx) < len(prog.Extra) {
						push(InstrID(prog.Extra[idx]))
					}
				}
			case PrimSprintf:
				for i := uint32(0); i < ins.Arg1; i += 2 {
					idx := ins.Arg0 + i
					if int(idx) < len(prog.Extra) {
						push(InstrID(prog.Extra[idx]))
					}
				}
			case PrimNeg, PrimNot, PrimRaise, PrimSeqGen:
				push(InstrID(ins.Arg0))
			default:
				push(InstrID(ins.Arg1))
				push(InstrID(ins.Arg0))
			}
		case IRAlloc:
			switch ins.SubOp {
			case AllocADT:
				push(InstrID(ins.Arg0))
			case AllocRecord:
				for i := uint32(0); i+1 < ins.Arg1; i += 2 {
					idx := ins.Arg0 + i + 1
					if int(idx) < len(prog.Extra) {
						push(InstrID(prog.Extra[idx]))
					}
				}
				if ins.Flags != 0 {
					push(InstrID(ins.Aux))
				}
			case AllocTuple, AllocList, AllocArray:
				for i := ins.Arg1; i > 0; i-- {
					idx := ins.Arg0 + i - 1
					if int(idx) < len(prog.Extra) {
						push(InstrID(prog.Extra[idx]))
					}
				}
			}
		case IRLoad:
			if ins.SubOp == LoadRecordField && ins.Aux != 0 {
				uses[token.StringID(ins.Aux)]++
			}
			if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
				push(InstrID(ins.Arg1))
			}
			push(InstrID(ins.Arg0))
		case IRStore:
			switch ins.SubOp {
			case StoreVar:
				sym := token.StringID(ins.Data)
				if sym != token.NoString {
					uses[sym]++
				}
				push(InstrID(ins.Arg1))
			case StoreArrayElem:
				push(InstrID(ins.Aux))
				push(InstrID(ins.Arg1))
				push(InstrID(ins.Arg0))
			case StoreRecordField:
				push(InstrID(ins.Arg1))
				push(InstrID(ins.Arg0))
			}
		}
	}
}
