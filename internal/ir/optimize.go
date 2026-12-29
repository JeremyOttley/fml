package ir

import (
	"bytes"
	"math"
	"strconv"
	"strings"

	"fml/internal/token"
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

type alphaRenameUndo struct {
	orig token.StringID
	prev token.StringID
}

type alphaRenamer struct {
	prog        *Program
	bindCounts  map[token.StringID]int
	topLevelLet map[InstrID]bool
	renameMap   map[token.StringID]token.StringID
	trail       []alphaRenameUndo
	visited     []bool
	counter     int
}

// alphaRenameLocals assigns unique StringIDs (`name$k`) to duplicate-bound inner
// lexical variables while preserving top-level sequential IRLet names for Globals/REPL/tests.
func alphaRenameLocals(prog *Program) {
	if prog == nil || prog.Strings == nil || len(prog.Instrs) == 0 || prog.Root == NoInstr {
		return
	}
	alphaRenameLocalsWithFree(prog, collectFreeVarSyms(prog))
}

func alphaRenameLocalsWithFree(prog *Program, freeSyms map[token.StringID]bool) {
	if prog == nil || prog.Strings == nil || len(prog.Instrs) == 0 || prog.Root == NoInstr {
		return
	}

	bindCounts := make(map[token.StringID]int, 32)
	hasDup := false
	for _, ins := range prog.Instrs {
		var sym token.StringID
		switch ins.Kind {
		case IRLet, IRFn:
			sym = token.StringID(ins.Data)
		case IRPrim:
			if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo || ins.SubOp == PrimTryWith {
				sym = token.StringID(ins.Data)
			}
		}
		if sym != token.NoString {
			bindCounts[sym]++
			if bindCounts[sym] > 1 {
				hasDup = true
			}
		}
	}
	for sym := range freeSyms {
		if bindCounts[sym] > 0 {
			bindCounts[sym]++
			hasDup = true
		}
	}
	if !hasDup {
		return
	}

	// Protect top-level sequential IRLet names (including inside top-level nested PrimSeqBlocks
	// such as `open Module` imports) so Globals, REPL, bench_*, test_* stay intact.
	topLevelLet := make(map[InstrID]bool, 16)
	var markTopLevel func(id InstrID)
	markTopLevel = func(id InstrID) {
		if id == NoInstr || int(id) >= len(prog.Instrs) {
			return
		}
		ins := prog.Instrs[id]
		if ins.Kind == IRLet && (InstrID(ins.Arg1) == NoInstr || LetExportsBinding(prog, ins)) {
			cur := id
			for cur != NoInstr && int(cur) < len(prog.Instrs) {
				cIns := prog.Instrs[cur]
				if cIns.Kind != IRLet {
					break
				}
				topLevelLet[cur] = true
				if InstrID(cIns.Arg1) == NoInstr {
					break
				}
				cur = InstrID(cIns.Arg1)
			}
			return
		}
		if ins.Kind == IRPrim && ins.SubOp == PrimSeqBlock {
			for i := uint32(0); i < ins.Arg1; i++ {
				idx := ins.Arg0 + i
				if int(idx) < len(prog.Extra) {
					markTopLevel(InstrID(prog.Extra[idx]))
				}
			}
		}
	}
	markTopLevel(prog.Root)

	ar := &alphaRenamer{
		prog:        prog,
		bindCounts:  bindCounts,
		topLevelLet: topLevelLet,
		renameMap:   make(map[token.StringID]token.StringID, 32),
		trail:       make([]alphaRenameUndo, 0, 64),
		visited:     make([]bool, len(prog.Instrs)),
	}
	ar.walk(prog.Root)
}

func (ar *alphaRenamer) pushRename(orig token.StringID) token.StringID {
	if orig == token.NoString || ar.bindCounts[orig] <= 1 {
		// Still record identity shadowing if an outer scope had renamed orig
		if prev, ok := ar.renameMap[orig]; ok && prev != orig {
			ar.trail = append(ar.trail, alphaRenameUndo{orig: orig, prev: prev})
			ar.renameMap[orig] = orig
		}
		return orig
	}
	ar.counter++
	base := ar.prog.Strings.Bytes(orig)
	var stackBuf [64]byte
	buf := append(stackBuf[:0], base...)
	buf = append(buf, '$')
	buf = strconv.AppendInt(buf, int64(ar.counter), 10)
	fresh := ar.prog.Strings.Intern(buf)
	prev := ar.renameMap[orig]
	ar.trail = append(ar.trail, alphaRenameUndo{orig: orig, prev: prev})
	ar.renameMap[orig] = fresh
	return fresh
}

func (ar *alphaRenamer) pushIdentity(orig token.StringID) {
	if orig == token.NoString {
		return
	}
	if prev, ok := ar.renameMap[orig]; ok && prev != orig {
		ar.trail = append(ar.trail, alphaRenameUndo{orig: orig, prev: prev})
		ar.renameMap[orig] = orig
	}
}

func (ar *alphaRenamer) unwind(mark int) {
	for i := len(ar.trail) - 1; i >= mark; i-- {
		u := ar.trail[i]
		if u.prev == token.NoString {
			delete(ar.renameMap, u.orig)
		} else {
			ar.renameMap[u.orig] = u.prev
		}
	}
	ar.trail = ar.trail[:mark]
}

func (ar *alphaRenamer) walk(id InstrID) {
	if id == NoInstr || int(id) >= len(ar.prog.Instrs) || ar.visited[id] {
		return
	}
	ar.visited[id] = true

	ins := ar.prog.Instrs[id]
	switch ins.Kind {
	case IRConst:
		return

	case IRVar:
		sym := token.StringID(ins.Data)
		if mapped, ok := ar.renameMap[sym]; ok && mapped != token.NoString {
			ar.prog.Instrs[id].Data = uint64(mapped)
		}

	case IRLet:
		sym := token.StringID(ins.Data)
		isTop := ar.topLevelLet[id]
		hasBody := InstrID(ins.Arg1) != NoInstr
		scoped := hasBody && !LetExportsBinding(ar.prog, ins)
		var mark int
		if scoped {
			mark = len(ar.trail)
		}
		if ins.Flags&IRFlagRec != 0 {
			// Pre-register all consecutive Arg1-linked mutual `let rec ... and ...` bindings
			// before walking any RHS so forward references resolve to the renamed siblings.
			var chain []InstrID
			cur := id
			for cur != NoInstr && int(cur) < len(ar.prog.Instrs) {
				cIns := ar.prog.Instrs[cur]
				if cIns.Kind != IRLet || cIns.Flags&IRFlagRec == 0 {
					break
				}
				ar.visited[cur] = true
				chain = append(chain, cur)
				cSym := token.StringID(cIns.Data)
				if ar.topLevelLet[cur] {
					ar.pushIdentity(cSym)
				} else {
					newSym := ar.pushRename(cSym)
					ar.prog.Instrs[cur].Data = uint64(newSym)
				}
				nextID := InstrID(cIns.Arg1)
				if nextID == NoInstr || int(nextID) >= len(ar.prog.Instrs) ||
					ar.prog.Instrs[nextID].Kind != IRLet || ar.prog.Instrs[nextID].Flags&IRFlagRec == 0 {
					break
				}
				cur = nextID
			}
			for _, cid := range chain {
				arg0Mark := len(ar.trail)
				ar.walk(InstrID(ar.prog.Instrs[cid].Arg0))
				ar.unwind(arg0Mark)
			}
			lastBody := InstrID(ar.prog.Instrs[chain[len(chain)-1]].Arg1)
			if lastBody != NoInstr {
				ar.walk(lastBody)
				if scoped {
					ar.unwind(mark)
				}
			}
			return
		} else {
			arg0Mark := len(ar.trail)
			ar.walk(InstrID(ins.Arg0))
			ar.unwind(arg0Mark)
			if isTop {
				ar.pushIdentity(sym)
			} else {
				newSym := ar.pushRename(sym)
				ar.prog.Instrs[id].Data = uint64(newSym)
			}
		}
		if hasBody {
			ar.walk(InstrID(ins.Arg1))
			if scoped {
				ar.unwind(mark)
			}
		}

	case IRFn:
		mark := len(ar.trail)
		sym := token.StringID(ins.Data)
		if sym != token.NoString {
			newSym := ar.pushRename(sym)
			ar.prog.Instrs[id].Data = uint64(newSym)
		}
		ar.walk(InstrID(ins.Arg0))
		ar.unwind(mark)

	case IRApp:
		ar.walk(InstrID(ins.Arg0))
		ar.walk(InstrID(ins.Arg1))

	case IRSwitch:
		ar.walk(InstrID(ins.Arg0))
		// Visit Aux (fallback) first so DAG-shared fallbacks see outer scope first.
		auxMark := len(ar.trail)
		ar.walk(InstrID(ins.Aux))
		ar.unwind(auxMark)
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			idx := ins.Arg1 + i*2 + 1
			if int(idx) < len(ar.prog.Extra) {
				caseMark := len(ar.trail)
				ar.walk(InstrID(ar.prog.Extra[idx]))
				ar.unwind(caseMark)
			}
		}

	case IRPrim:
		if ins.SubOp == PrimSeqBlock {
			// Exporting PrimSeqBlocks (e.g. `open Module` or pattern-let statements)
			// execute in the enclosing lexical scope; value-producing blocks unwind on exit.
			blockMark := len(ar.trail)
			nCh := ins.Arg1
			preRenamed := make(map[InstrID]token.StringID)
			for i := uint32(0); i < nCh; i++ {
				idx := ins.Arg0 + i
				if int(idx) >= len(ar.prog.Extra) {
					continue
				}
				chID := InstrID(ar.prog.Extra[idx])
				if int(chID) < len(ar.prog.Instrs) {
					ch := ar.prog.Instrs[chID]
					if ch.Kind == IRLet && ch.Flags&IRFlagRec != 0 && InstrID(ch.Arg1) == NoInstr && !ar.topLevelLet[chID] {
						sym := token.StringID(ch.Data)
						if sym != token.NoString {
							newSym := ar.pushRename(sym)
							ar.prog.Instrs[chID].Data = uint64(newSym)
							preRenamed[chID] = newSym
						}
					}
				}
			}
			for i := uint32(0); i < nCh; i++ {
				idx := ins.Arg0 + i
				if int(idx) >= len(ar.prog.Extra) {
					continue
				}
				chID := InstrID(ar.prog.Extra[idx])
				if _, already := preRenamed[chID]; already {
					if !ar.visited[chID] {
						ar.visited[chID] = true
						arg0Mark := len(ar.trail)
						ar.walk(InstrID(ar.prog.Instrs[chID].Arg0))
						ar.unwind(arg0Mark)
					}
					continue
				}
				ar.walk(chID)
			}
			if !SeqBlockExportsLets(ar.prog, ins) {
				ar.unwind(blockMark)
			}
			return
		}
		if ins.SubOp == PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				idx := ins.Arg0 + i
				if int(idx) < len(ar.prog.Extra) {
					ar.walk(InstrID(ar.prog.Extra[idx]))
				}
			}
			return
		}
		if ins.SubOp == PrimForIn || ins.SubOp == PrimForTo || ins.SubOp == PrimTryWith {
			ar.walk(InstrID(ins.Arg0))
			mark := len(ar.trail)
			sym := token.StringID(ins.Data)
			if sym != token.NoString {
				newSym := ar.pushRename(sym)
				ar.prog.Instrs[id].Data = uint64(newSym)
			}
			ar.walk(InstrID(ins.Arg1))
			ar.unwind(mark)
			return
		}
		ar.walk(InstrID(ins.Arg0))
		ar.walk(InstrID(ins.Arg1))

	case IRAlloc:
		if ins.SubOp == AllocADT {
			ar.walk(InstrID(ins.Arg0))
			return
		}
		if ins.SubOp == AllocRecord {
			if ins.Flags != 0 {
				ar.walk(InstrID(ins.Aux))
			}
			for i := uint32(0); i+1 < ins.Arg1; i += 2 {
				idx := ins.Arg0 + i + 1
				if int(idx) < len(ar.prog.Extra) {
					ar.walk(InstrID(ar.prog.Extra[idx]))
				}
			}
			return
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			idx := ins.Arg0 + i
			if int(idx) < len(ar.prog.Extra) {
				ar.walk(InstrID(ar.prog.Extra[idx]))
			}
		}

	case IRLoad:
		var recvOrigSym token.StringID
		if ins.SubOp == LoadRecordField && ins.Aux != 0 && int(ins.Arg0) < len(ar.prog.Instrs) {
			if recv := ar.prog.Instrs[ins.Arg0]; recv.Kind == IRVar {
				recvOrigSym = token.StringID(recv.Data)
			}
		}
		ar.walk(InstrID(ins.Arg0))
		if recvOrigSym != token.NoString {
			if mapped, ok := ar.renameMap[recvOrigSym]; ok && mapped != token.NoString && mapped != recvOrigSym {
				ar.prog.Instrs[id].Aux = 0
			}
		}
		if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
			ar.walk(InstrID(ins.Arg1))
		}

	case IRStore:
		if ins.SubOp == StoreVar {
			sym := token.StringID(ins.Data)
			if mapped, ok := ar.renameMap[sym]; ok && mapped != token.NoString {
				ar.prog.Instrs[id].Data = uint64(mapped)
			}
			ar.walk(InstrID(ins.Arg1))
			return
		}
		ar.walk(InstrID(ins.Arg0))
		ar.walk(InstrID(ins.Arg1))
		if ins.SubOp == StoreArrayElem {
			ar.walk(InstrID(ins.Aux))
		}
	}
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

type renameUndoEntry struct {
	sym     token.StringID
	prev    token.StringID
	existed bool
}

type optInlineState struct {
	visited        []uint32
	visitStamp     uint32
	paramToArg     map[token.StringID]InstrID
	paramUses      map[token.StringID]int
	paramInClosure map[token.StringID]bool
	subst          map[token.StringID]InstrID
	localRenames   map[token.StringID]token.StringID
	renameTrail    []renameUndoEntry
	memo           map[InstrID]InstrID
	freshCounter   int
	usedSyms       map[token.StringID]bool
}

func (s *optInlineState) nextStamp(n int) uint32 {
	if cap(s.visited) < n {
		newCap := n + n/2 + 64
		s.visited = make([]uint32, n, newCap)
		s.visitStamp = 0
	} else if len(s.visited) < n {
		oldLen := len(s.visited)
		s.visited = s.visited[:n]
		clear(s.visited[oldLen:])
	}
	s.visitStamp++
	if s.visitStamp == 0 {
		clear(s.visited)
		s.visitStamp = 1
	}
	return s.visitStamp
}

func (s *optInlineState) pushRename(sym, newSym token.StringID) {
	if s.localRenames == nil {
		s.localRenames = make(map[token.StringID]token.StringID, 8)
	}
	prev, existed := s.localRenames[sym]
	s.renameTrail = append(s.renameTrail, renameUndoEntry{
		sym:     sym,
		prev:    prev,
		existed: existed,
	})
	s.localRenames[sym] = newSym
}

func (s *optInlineState) unwindRenames(mark int) {
	for i := len(s.renameTrail) - 1; i >= mark; i-- {
		u := s.renameTrail[i]
		if u.existed {
			s.localRenames[u.sym] = u.prev
		} else {
			delete(s.localRenames, u.sym)
		}
	}
	s.renameTrail = s.renameTrail[:mark]
}

func unwindStdlibApp(prog *Program, appIns IRInstr, userSyms, nonFlatSyms map[token.StringID]bool) (qualName string, headID InstrID, revArgs []InstrID, ok bool) {
	var revBuf [8]InstrID
	qualName, headID, revArgs, ok = unwindStdlibAppBuf(prog, appIns, userSyms, nonFlatSyms, &revBuf)
	if !ok {
		return "", NoInstr, nil, false
	}
	out := make([]InstrID, len(revArgs))
	copy(out, revArgs)
	return qualName, headID, out, true
}

func unwindStdlibAppBuf(prog *Program, appIns IRInstr, userSyms, nonFlatSyms map[token.StringID]bool, revBuf *[8]InstrID) (qualName string, headID InstrID, revArgs []InstrID, ok bool) {
	if appIns.Kind != IRApp || prog.Strings == nil {
		return "", NoInstr, nil, false
	}
	revArgs = revBuf[:0]
	currApp := appIns
	for len(revArgs) < 8 {
		if int(currApp.Arg0) >= len(prog.Instrs) || int(currApp.Arg1) >= len(prog.Instrs) {
			return "", NoInstr, nil, false
		}
		revArgs = append(revArgs, InstrID(currApp.Arg1))
		nextID := InstrID(currApp.Arg0)
		nextIns := prog.Instrs[nextID]
		if nextIns.Kind == IRApp {
			currApp = nextIns
			continue
		}
		headID = nextID
		qualName = resolveStdlibQualName(prog, nextIns, userSyms, nonFlatSyms)
		break
	}
	if qualName == "" || len(revArgs) == 0 {
		return "", NoInstr, nil, false
	}
	return qualName, headID, revArgs, true
}

func resolveStdlibApp(prog *Program, id InstrID, allowAppEnv bool, appEnv map[token.StringID]uint32, userSyms, nonFlatSyms map[token.StringID]bool, revBuf *[8]InstrID) (qualName string, headID InstrID, revArgs []InstrID, consumedSym token.StringID, ok bool) {
	if id == NoInstr || int(id) >= len(prog.Instrs) {
		return "", NoInstr, nil, token.NoString, false
	}
	ins := prog.Instrs[id]
	if ins.Kind == IRVar && allowAppEnv && appEnv != nil {
		sym := token.StringID(ins.Data)
		if !nonFlatSyms[sym] {
			if rhsIdx, found := appEnv[sym]; found && int(rhsIdx) < len(prog.Instrs) {
				ins = prog.Instrs[rhsIdx]
				consumedSym = sym
			}
		}
	}
	qualName, headID, revArgs, ok = unwindStdlibAppBuf(prog, ins, userSyms, nonFlatSyms, revBuf)
	if !ok {
		return "", NoInstr, nil, token.NoString, false
	}
	return qualName, headID, revArgs, consumedSym, true
}

func isPureCallback(prog *Program, fnID InstrID, fnEnv map[token.StringID]IRInstr, userSyms, mutableSyms map[token.StringID]bool) bool {
	return isPureCurriedCallbackDepth(prog, fnID, 1, fnEnv, userSyms, mutableSyms, 0)
}

func isPureCurriedCallback(prog *Program, fnID InstrID, arity int, fnEnv map[token.StringID]IRInstr, userSyms, mutableSyms map[token.StringID]bool) bool {
	return isPureCurriedCallbackDepth(prog, fnID, arity, fnEnv, userSyms, mutableSyms, 0)
}

func isPureCurriedCallbackDepth(prog *Program, fnID InstrID, arity int, fnEnv map[token.StringID]IRInstr, userSyms, mutableSyms map[token.StringID]bool, depth int) bool {
	if depth > 8 || fnID == NoInstr || int(fnID) >= len(prog.Instrs) {
		return false
	}
	fnIns := prog.Instrs[fnID]
	if fnIns.Kind == IRVar {
		sym := token.StringID(fnIns.Data)
		if !mutableSyms[sym] && fnEnv != nil {
			if lookedUp, ok := fnEnv[sym]; ok {
				fnIns = lookedUp
			}
		}
	}
	for i := 0; i < arity; i++ {
		if fnIns.Kind != IRFn || int(fnIns.Arg0) >= len(prog.Instrs) {
			return false
		}
		param := token.StringID(fnIns.Data)
		if param != token.NoString && mutableSyms[param] {
			return false
		}
		fnIns = prog.Instrs[fnIns.Arg0]
	}
	return isPureExprDepth(prog, fnIns, fnEnv, userSyms, mutableSyms, depth+1)
}

const inlineNodeBudget = 24

func tryInlineApp(prog *Program, appIns IRInstr, isReachable bool, fnEnv, allocEnv map[token.StringID]IRInstr, appEnv map[token.StringID]uint32, userSyms, nonFlatSyms, mutableSyms map[token.StringID]bool, state *optInlineState) (IRInstr, bool) {
	if int(appIns.Arg0) >= len(prog.Instrs) || int(appIns.Arg1) >= len(prog.Instrs) {
		return IRInstr{}, false
	}
	fnIns := prog.Instrs[appIns.Arg0]
	if fnIns.Kind == IRVar {
		fnSym := token.StringID(fnIns.Data)
		if !userSyms[fnSym] && !nonFlatSyms[fnSym] && prog.Strings != nil {
			switch string(prog.Strings.Bytes(fnSym)) {
			case "id":
				return prog.Instrs[appIns.Arg1], true
			case "fst":
				return IRInstr{Kind: IRLoad, SubOp: LoadTupleElem, Arg0: appIns.Arg1, Arg1: 0}, true
			case "snd":
				return IRInstr{Kind: IRLoad, SubOp: LoadTupleElem, Arg0: appIns.Arg1, Arg1: 1}, true
			}
		}
	}

	// Unwind curried application spine `f arg0 arg1 ...` (including desugared `|>` pipelines).
	var revBuf [8]InstrID
	revArgs := revBuf[:0]
	currApp := appIns
	var headID InstrID
	var headIns IRInstr
	for len(revArgs) < 8 {
		if int(currApp.Arg0) >= len(prog.Instrs) || int(currApp.Arg1) >= len(prog.Instrs) {
			return IRInstr{}, false
		}
		revArgs = append(revArgs, InstrID(currApp.Arg1))
		nextID := InstrID(currApp.Arg0)
		nextIns := prog.Instrs[nextID]
		if nextIns.Kind == IRApp {
			currApp = nextIns
			continue
		}
		headID = nextID
		headIns = nextIns
		break
	}
	if len(revArgs) == 0 {
		return IRInstr{}, false
	}

	// Option / Result / List / Array stdlib intrinsic & combinator chain fusion
	if qualName := resolveStdlibQualName(prog, headIns, userSyms, nonFlatSyms); qualName != "" {
		if fused, ok := tryFuseStdlibCombinator(prog, qualName, headID, revArgs, isReachable, fnEnv, allocEnv, appEnv, userSyms, nonFlatSyms, mutableSyms, state); ok {
			return fused, true
		}
	}

	isDirectLambda := headIns.Kind == IRFn
	if headIns.Kind == IRVar {
		lookedUp, ok := fnEnv[token.StringID(headIns.Data)]
		if !ok {
			return IRInstr{}, false
		}
		headIns = lookedUp
	}
	if headIns.Kind != IRFn {
		return IRInstr{}, false
	}

	if state == nil {
		state = &optInlineState{}
	}

	var argBuf [8]InstrID
	argIDs := argBuf[:len(revArgs)]
	for i := range revArgs {
		argIDs[i] = revArgs[len(revArgs)-1-i]
	}

	var paramBuf [8]token.StringID
	params := paramBuf[:0]
	if state.paramToArg == nil {
		state.paramToArg = make(map[token.StringID]InstrID, 8)
	} else {
		clear(state.paramToArg)
	}
	paramToArg := state.paramToArg
	currFn := headIns
	var bodyID InstrID
	for idx, argID := range argIDs {
		if currFn.Kind != IRFn {
			return IRInstr{}, false
		}
		param := token.StringID(currFn.Data)
		if param == token.NoString || int(currFn.Arg0) >= len(prog.Instrs) {
			return IRInstr{}, false
		}
		if _, dup := paramToArg[param]; dup {
			return IRInstr{}, false
		}
		if !isPureExpr(prog, prog.Instrs[argID], fnEnv, userSyms, mutableSyms) {
			// Direct single-arg beta-reduction `(fn x -> body) impureArg` -> `let x = impureArg in body`
			// is CBV-exact when the body fits within budget and tail-call flags are sanitized.
			if !(isDirectLambda && len(argIDs) == 1) {
				return IRInstr{}, false
			}
		}
		params = append(params, param)
		paramToArg[param] = argID
		bodyID = InstrID(currFn.Arg0)
		if idx+1 < len(argIDs) {
			currFn = prog.Instrs[bodyID]
		}
	}

	bodyIns := prog.Instrs[bodyID]
	if bodyIns.Kind == IRFn {
		// Partial application of a pure curried lambda (`fn a -> fn b -> body`) with
		// pure leaf arguments (e.g. `add 5`) safely specializes into `fn b -> body[5/a]`
		// without moving any work inside the returned closure.
		allPureLeaf := true
		for _, argID := range argIDs {
			a := prog.Instrs[argID]
			if !(a.Kind == IRConst || (a.Kind == IRVar && !mutableSyms[token.StringID(a.Data)])) {
				allPureLeaf = false
				break
			}
		}
		if !allPureLeaf {
			return IRInstr{}, false
		}
	}

	// Count nodes & check inlinability within budget (24 nodes).
	if !isBodyInlinable(prog, bodyID, inlineNodeBudget, mutableSyms, state) {
		return IRInstr{}, false
	}

	// Count uses of each parameter (and detect uses inside nested IRFn closures).
	if state.paramUses == nil {
		state.paramUses = make(map[token.StringID]int, 8)
	} else {
		clear(state.paramUses)
	}
	if state.paramInClosure == nil {
		state.paramInClosure = make(map[token.StringID]bool, 8)
	} else {
		clear(state.paramInClosure)
	}
	paramUses := state.paramUses
	paramInClosure := state.paramInClosure
	useStamp := state.nextStamp(len(prog.Instrs))
	countParamUses(prog, bodyID, paramToArg, paramUses, paramInClosure, false, state.visited, useStamp)

	// Determine which arguments need a strict CBV `IRLet` binding vs direct substitution.
	type letBind struct {
		sym   token.StringID
		argID InstrID
	}
	var letBindBuf [8]letBind
	letBinds := letBindBuf[:0]
	if state.subst == nil {
		state.subst = make(map[token.StringID]InstrID, 8)
	} else {
		clear(state.subst)
	}
	subst := state.subst
	for _, param := range params {
		argID := paramToArg[param]
		argIns := prog.Instrs[argID]
		uses := paramUses[param]
		isPureLeaf := argIns.Kind == IRConst || (argIns.Kind == IRVar && !mutableSyms[token.StringID(argIns.Data)])
		isPure := isPureExpr(prog, argIns, fnEnv, userSyms, mutableSyms)

		if isPureLeaf {
			subst[param] = argID
			continue
		}
		if uses == 0 && isPure {
			subst[param] = argID
			continue
		}
		if uses == 1 && isPure && !paramInClosure[param] {
			subst[param] = argID
			continue
		}
		// Non-leaf multi-use, closure-captured, or impure arg: bind once via fresh IRLet (strict CBV).
		freshSym := freshOptSym(prog, param, state)
		letBinds = append(letBinds, letBind{sym: freshSym, argID: argID})
		varID := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(freshSym)})
		subst[param] = varID
	}

	if state.localRenames == nil {
		state.localRenames = make(map[token.StringID]token.StringID, 8)
	} else {
		clear(state.localRenames)
	}
	state.renameTrail = state.renameTrail[:0]
	if state.memo == nil {
		state.memo = make(map[InstrID]InstrID, 24)
	} else {
		clear(state.memo)
	}
	allowTail := appIns.Flags&IRFlagTailCall != 0
	clonedID, ok := cloneAndSubstituteState(prog, bodyID, subst, allowTail, state)
	if !ok || int(clonedID) >= len(prog.Instrs) {
		return IRInstr{}, false
	}

	// Wrap with any CBV IRLet bindings in reverse order (arg0 evaluated first, then arg1, ...).
	for i := len(letBinds) - 1; i >= 0; i-- {
		lb := letBinds[i]
		clonedID = prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(lb.argID),
			Arg1: uint32(clonedID),
			Data: uint64(lb.sym),
		})
	}
	res := prog.Instrs[clonedID]
	if res.Kind == IRPrim {
		if folded, ok := tryFoldPrim(prog, res, userSyms, mutableSyms); ok {
			return folded, true
		}
	}
	return res, true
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

func isBodyInlinable(prog *Program, rootID InstrID, budget int, mutableSyms map[token.StringID]bool, state *optInlineState) bool {
	stamp := state.nextStamp(len(prog.Instrs))
	visited := state.visited
	count := 0
	var walk func(id InstrID) bool
	walk = func(id InstrID) bool {
		if id == NoInstr || int(id) >= len(prog.Instrs) {
			return true
		}
		if visited[id] == stamp {
			return true
		}
		visited[id] = stamp
		count++
		if count > budget {
			return false
		}
		ins := prog.Instrs[id]
		switch ins.Kind {
		case IRConst:
			return true
		case IRVar:
			return !mutableSyms[token.StringID(ins.Data)]
		case IRLet:
			if ins.Flags != 0 {
				return false
			}
			return walk(InstrID(ins.Arg0)) && walk(InstrID(ins.Arg1))
		case IRFn:
			return walk(InstrID(ins.Arg0))
		case IRApp:
			return walk(InstrID(ins.Arg0)) && walk(InstrID(ins.Arg1))
		case IRSwitch:
			if !walk(InstrID(ins.Arg0)) || !walk(InstrID(ins.Aux)) {
				return false
			}
			nCases := uint32(ins.Data)
			for i := uint32(0); i < nCases; i++ {
				idx := ins.Arg1 + i*2 + 1
				if int(idx) >= len(prog.Extra) || !walk(InstrID(prog.Extra[idx])) {
					return false
				}
			}
			return true
		case IRPrim:
			switch ins.SubOp {
			case PrimWhile, PrimForIn, PrimForTo, PrimTryWith, PrimTryFinally, PrimSeqGen:
				return false
			case PrimSeqBlock:
				for i := uint32(0); i < ins.Arg1; i++ {
					idx := ins.Arg0 + i
					if int(idx) >= len(prog.Extra) || !walk(InstrID(prog.Extra[idx])) {
						return false
					}
				}
				return true
			case PrimSprintf:
				for i := uint32(0); i < ins.Arg1; i += 2 {
					idx := ins.Arg0 + i
					if int(idx) >= len(prog.Extra) || !walk(InstrID(prog.Extra[idx])) {
						return false
					}
				}
				return true
			default:
				return walk(InstrID(ins.Arg0)) && walk(InstrID(ins.Arg1))
			}
		case IRAlloc:
			switch ins.SubOp {
			case AllocADT:
				return walk(InstrID(ins.Arg0))
			case AllocRecord:
				if ins.Flags != 0 && !walk(InstrID(ins.Aux)) {
					return false
				}
				for i := uint32(0); i+1 < ins.Arg1; i += 2 {
					idx := ins.Arg0 + i + 1
					if int(idx) >= len(prog.Extra) || !walk(InstrID(prog.Extra[idx])) {
						return false
					}
				}
				return true
			default:
				for i := uint32(0); i < ins.Arg1; i++ {
					idx := ins.Arg0 + i
					if int(idx) >= len(prog.Extra) || !walk(InstrID(prog.Extra[idx])) {
						return false
					}
				}
				return true
			}
		case IRLoad:
			if !walk(InstrID(ins.Arg0)) {
				return false
			}
			if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
				return walk(InstrID(ins.Arg1))
			}
			return true
		case IRStore:
			return false
		}
		return false
	}
	return walk(rootID)
}

func countParamUses(prog *Program, id InstrID, params map[token.StringID]InstrID, uses map[token.StringID]int, inClosure map[token.StringID]bool, insideFn bool, visited []uint32, stamp uint32) {
	if id == NoInstr || int(id) >= len(prog.Instrs) || visited[id] == stamp {
		return
	}
	visited[id] = stamp
	ins := prog.Instrs[id]
	switch ins.Kind {
	case IRVar:
		sym := token.StringID(ins.Data)
		if _, ok := params[sym]; ok {
			uses[sym]++
			if insideFn {
				inClosure[sym] = true
			}
		}
	case IRLet:
		countParamUses(prog, InstrID(ins.Arg0), params, uses, inClosure, insideFn, visited, stamp)
		countParamUses(prog, InstrID(ins.Arg1), params, uses, inClosure, insideFn, visited, stamp)
	case IRFn:
		countParamUses(prog, InstrID(ins.Arg0), params, uses, inClosure, true, visited, stamp)
	case IRApp:
		countParamUses(prog, InstrID(ins.Arg0), params, uses, inClosure, insideFn, visited, stamp)
		countParamUses(prog, InstrID(ins.Arg1), params, uses, inClosure, insideFn, visited, stamp)
	case IRSwitch:
		countParamUses(prog, InstrID(ins.Arg0), params, uses, inClosure, insideFn, visited, stamp)
		countParamUses(prog, InstrID(ins.Aux), params, uses, inClosure, insideFn, visited, stamp)
		nCases := uint32(ins.Data)
		for i := uint32(0); i < nCases; i++ {
			idx := ins.Arg1 + i*2 + 1
			if int(idx) < len(prog.Extra) {
				countParamUses(prog, InstrID(prog.Extra[idx]), params, uses, inClosure, insideFn, visited, stamp)
			}
		}
	case IRPrim:
		if ins.SubOp == PrimSeqBlock {
			for i := uint32(0); i < ins.Arg1; i++ {
				if int(ins.Arg0+i) < len(prog.Extra) {
					countParamUses(prog, InstrID(prog.Extra[ins.Arg0+i]), params, uses, inClosure, insideFn, visited, stamp)
				}
			}
			return
		}
		if ins.SubOp == PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				if int(ins.Arg0+i) < len(prog.Extra) {
					countParamUses(prog, InstrID(prog.Extra[ins.Arg0+i]), params, uses, inClosure, insideFn, visited, stamp)
				}
			}
			return
		}
		countParamUses(prog, InstrID(ins.Arg0), params, uses, inClosure, insideFn, visited, stamp)
		countParamUses(prog, InstrID(ins.Arg1), params, uses, inClosure, insideFn, visited, stamp)
	case IRAlloc:
		if ins.SubOp == AllocADT {
			countParamUses(prog, InstrID(ins.Arg0), params, uses, inClosure, insideFn, visited, stamp)
			return
		}
		if ins.SubOp == AllocRecord {
			if ins.Flags != 0 {
				countParamUses(prog, InstrID(ins.Aux), params, uses, inClosure, insideFn, visited, stamp)
			}
			for i := uint32(0); i+1 < ins.Arg1; i += 2 {
				if int(ins.Arg0+i+1) < len(prog.Extra) {
					countParamUses(prog, InstrID(prog.Extra[ins.Arg0+i+1]), params, uses, inClosure, insideFn, visited, stamp)
				}
			}
			return
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			if int(ins.Arg0+i) < len(prog.Extra) {
				countParamUses(prog, InstrID(prog.Extra[ins.Arg0+i]), params, uses, inClosure, insideFn, visited, stamp)
			}
		}
	case IRLoad:
		countParamUses(prog, InstrID(ins.Arg0), params, uses, inClosure, insideFn, visited, stamp)
		if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
			countParamUses(prog, InstrID(ins.Arg1), params, uses, inClosure, insideFn, visited, stamp)
		}
	}
}

func cloneAndSubstitute(prog *Program, id InstrID, paramToArg map[token.StringID]InstrID, localRenames map[token.StringID]token.StringID, allowTail bool, memo map[InstrID]InstrID) (InstrID, bool) {
	st := &optInlineState{
		localRenames: localRenames,
		memo:         memo,
	}
	if st.localRenames == nil {
		st.localRenames = make(map[token.StringID]token.StringID, 8)
	}
	if st.memo == nil {
		st.memo = make(map[InstrID]InstrID, 16)
	}
	return cloneAndSubstituteState(prog, id, paramToArg, allowTail, st)
}

func cloneAndSubstituteState(prog *Program, id InstrID, paramToArg map[token.StringID]InstrID, allowTail bool, state *optInlineState) (InstrID, bool) {
	if id == NoInstr {
		return NoInstr, true
	}
	if int(id) >= len(prog.Instrs) {
		return NoInstr, false
	}
	memo := state.memo
	if prev, ok := memo[id]; ok {
		return prev, true
	}
	ins := prog.Instrs[id]
	switch ins.Kind {
	case IRConst:
		return id, true
	case IRVar:
		sym := token.StringID(ins.Data)
		if renamed, ok := state.localRenames[sym]; ok {
			res := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(renamed)})
			return res, true
		}
		if mapped, ok := paramToArg[sym]; ok {
			return mapped, true
		}
		return id, true
	case IRLet:
		rhs, ok := cloneAndSubstituteState(prog, InstrID(ins.Arg0), paramToArg, false, state)
		if !ok {
			return NoInstr, false
		}
		sym := token.StringID(ins.Data)
		newSym := sym
		mark := len(state.renameTrail)
		if sym != token.NoString {
			newSym = freshOptSym(prog, sym, state)
			state.pushRename(sym, newSym)
		}
		var body InstrID = NoInstr
		if InstrID(ins.Arg1) != NoInstr {
			body, ok = cloneAndSubstituteState(prog, InstrID(ins.Arg1), paramToArg, allowTail, state)
			state.unwindRenames(mark)
			if !ok {
				return NoInstr, false
			}
		}
		res := prog.Emit(IRInstr{
			Kind:  IRLet,
			Flags: ins.Flags,
			SubOp: ins.SubOp,
			Arg0:  uint32(rhs),
			Arg1:  uint32(body),
			Aux:   ins.Aux,
			Data:  uint64(newSym),
		})
		memo[id] = res
		return res, true
	case IRFn:
		mark := len(state.renameTrail)
		sym := token.StringID(ins.Data)
		newSym := sym
		if sym != token.NoString {
			newSym = freshOptSym(prog, sym, state)
			state.pushRename(sym, newSym)
		}
		body, ok := cloneAndSubstituteState(prog, InstrID(ins.Arg0), paramToArg, true, state)
		state.unwindRenames(mark)
		if !ok {
			return NoInstr, false
		}
		res := prog.Emit(IRInstr{
			Kind:  IRFn,
			Flags: ins.Flags &^ IRFlagClosed,
			Arg0:  uint32(body),
			Arg1:  uint32(NoInstr),
			Data:  uint64(newSym),
		})
		memo[id] = res
		return res, true
	case IRApp:
		fn, ok1 := cloneAndSubstituteState(prog, InstrID(ins.Arg0), paramToArg, false, state)
		arg, ok2 := cloneAndSubstituteState(prog, InstrID(ins.Arg1), paramToArg, false, state)
		if !ok1 || !ok2 {
			return NoInstr, false
		}
		flags := ins.Flags
		if !allowTail {
			flags &^= IRFlagTailCall
		}
		res := prog.Emit(IRInstr{
			Kind:  IRApp,
			Flags: flags,
			SubOp: ins.SubOp,
			Arg0:  uint32(fn),
			Arg1:  uint32(arg),
			Aux:   ins.Aux,
			Data:  ins.Data,
		})
		memo[id] = res
		return res, true
	case IRSwitch:
		scrut, ok := cloneAndSubstituteState(prog, InstrID(ins.Arg0), paramToArg, false, state)
		if !ok {
			return NoInstr, false
		}
		mark := len(state.renameTrail)
		aux, ok := cloneAndSubstituteState(prog, InstrID(ins.Aux), paramToArg, allowTail, state)
		state.unwindRenames(mark)
		if !ok {
			return NoInstr, false
		}
		nCases := uint32(ins.Data)
		var casesBuf [8]SwitchCase
		var cases []SwitchCase
		if nCases <= uint32(len(casesBuf)) {
			cases = casesBuf[:nCases]
		} else {
			cases = make([]SwitchCase, nCases)
		}
		for i := uint32(0); i < nCases; i++ {
			tag := prog.Extra[ins.Arg1+i*2]
			origT := InstrID(prog.Extra[ins.Arg1+i*2+1])
			clonedT, ok := cloneAndSubstituteState(prog, origT, paramToArg, allowTail, state)
			state.unwindRenames(mark)
			if !ok {
				return NoInstr, false
			}
			cases[i] = SwitchCase{Tag: tag, Target: clonedT}
		}
		start, count := prog.AddSwitchCases(cases)
		res := prog.Emit(IRInstr{
			Kind:  IRSwitch,
			Flags: ins.Flags,
			SubOp: ins.SubOp,
			Arg0:  uint32(scrut),
			Arg1:  start,
			Aux:   uint32(aux),
			Data:  uint64(count),
		})
		memo[id] = res
		return res, true
	case IRPrim:
		if ins.SubOp == PrimSeqBlock {
			// Exporting PrimSeqBlocks (e.g. `open Module` or pattern-let statements)
			// execute in the enclosing lexical scope; value-producing blocks unwind on exit.
			mark := len(state.renameTrail)
			var childrenBuf [8]InstrID
			var children []InstrID
			if ins.Arg1 <= uint32(len(childrenBuf)) {
				children = childrenBuf[:ins.Arg1]
			} else {
				children = make([]InstrID, ins.Arg1)
			}
			for i := uint32(0); i < ins.Arg1; i++ {
				chAllowTail := allowTail && (i == ins.Arg1-1)
				ch, ok := cloneAndSubstituteState(prog, InstrID(prog.Extra[ins.Arg0+i]), paramToArg, chAllowTail, state)
				if !ok {
					state.unwindRenames(mark)
					return NoInstr, false
				}
				children[i] = ch
			}
			if !SeqBlockExportsLets(prog, ins) {
				state.unwindRenames(mark)
			}
			start, count := prog.AddExtra(children)
			res := prog.Emit(IRInstr{
				Kind:  IRPrim,
				Flags: ins.Flags,
				SubOp: PrimSeqBlock,
				Arg0:  start,
				Arg1:  count,
			})
			memo[id] = res
			return res, true
		}
		if ins.SubOp == PrimSprintf {
			pairs := make([]uint32, ins.Arg1)
			for i := uint32(0); i < ins.Arg1; i += 2 {
				ch, ok := cloneAndSubstituteState(prog, InstrID(prog.Extra[ins.Arg0+i]), paramToArg, false, state)
				if !ok {
					return NoInstr, false
				}
				pairs[i] = uint32(ch)
				pairs[i+1] = prog.Extra[ins.Arg0+i+1]
			}
			start := uint32(len(prog.Extra))
			prog.Extra = append(prog.Extra, pairs...)
			res := prog.Emit(IRInstr{
				Kind:  IRPrim,
				Flags: ins.Flags,
				SubOp: PrimSprintf,
				Arg0:  start,
				Arg1:  uint32(len(pairs)),
			})
			memo[id] = res
			return res, true
		}
		a0, ok0 := cloneAndSubstituteState(prog, InstrID(ins.Arg0), paramToArg, false, state)
		a1, ok1 := cloneAndSubstituteState(prog, InstrID(ins.Arg1), paramToArg, false, state)
		if !ok0 || !ok1 {
			return NoInstr, false
		}
		res := prog.Emit(IRInstr{
			Kind:  IRPrim,
			Flags: ins.Flags,
			SubOp: ins.SubOp,
			Arg0:  uint32(a0),
			Arg1:  uint32(a1),
			Aux:   ins.Aux,
			Data:  ins.Data,
		})
		memo[id] = res
		return res, true
	case IRAlloc:
		if ins.SubOp == AllocADT {
			a0, ok := cloneAndSubstituteState(prog, InstrID(ins.Arg0), paramToArg, false, state)
			if !ok {
				return NoInstr, false
			}
			res := prog.Emit(IRInstr{
				Kind:  IRAlloc,
				Flags: ins.Flags,
				SubOp: AllocADT,
				Arg0:  uint32(a0),
				Arg1:  ins.Arg1,
				Aux:   ins.Aux,
				Data:  ins.Data,
			})
			memo[id] = res
			return res, true
		}
		if ins.SubOp == AllocRecord {
			var aux InstrID = InstrID(ins.Aux)
			if ins.Flags != 0 {
				var ok bool
				aux, ok = cloneAndSubstituteState(prog, InstrID(ins.Aux), paramToArg, false, state)
				if !ok {
					return NoInstr, false
				}
			}
			pairs := make([]uint32, ins.Arg1)
			for i := uint32(0); i+1 < ins.Arg1; i += 2 {
				pairs[i] = prog.Extra[ins.Arg0+i]
				v, ok := cloneAndSubstituteState(prog, InstrID(prog.Extra[ins.Arg0+i+1]), paramToArg, false, state)
				if !ok {
					return NoInstr, false
				}
				pairs[i+1] = uint32(v)
			}
			start := uint32(len(prog.Extra))
			prog.Extra = append(prog.Extra, pairs...)
			res := prog.Emit(IRInstr{
				Kind:  IRAlloc,
				Flags: ins.Flags,
				SubOp: AllocRecord,
				Arg0:  start,
				Arg1:  uint32(len(pairs)),
				Aux:   uint32(aux),
				Data:  ins.Data,
			})
			memo[id] = res
			return res, true
		}
		var elemsBuf [8]InstrID
		var elems []InstrID
		if ins.Arg1 <= uint32(len(elemsBuf)) {
			elems = elemsBuf[:ins.Arg1]
		} else {
			elems = make([]InstrID, ins.Arg1)
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			e, ok := cloneAndSubstituteState(prog, InstrID(prog.Extra[ins.Arg0+i]), paramToArg, false, state)
			if !ok {
				return NoInstr, false
			}
			elems[i] = e
		}
		start, count := prog.AddExtra(elems)
		res := prog.Emit(IRInstr{
			Kind:  IRAlloc,
			Flags: ins.Flags,
			SubOp: ins.SubOp,
			Arg0:  start,
			Arg1:  count,
			Aux:   ins.Aux,
			Data:  ins.Data,
		})
		memo[id] = res
		return res, true
	case IRLoad:
		a0, ok := cloneAndSubstituteState(prog, InstrID(ins.Arg0), paramToArg, false, state)
		if !ok {
			return NoInstr, false
		}
		a1 := ins.Arg1
		if ins.SubOp == LoadADTPayload && ins.Arg1 != 0 && InstrID(ins.Arg1) != NoInstr {
			clonedA1, ok1 := cloneAndSubstituteState(prog, InstrID(ins.Arg1), paramToArg, false, state)
			if !ok1 {
				return NoInstr, false
			}
			a1 = uint32(clonedA1)
		}
		res := prog.Emit(IRInstr{
			Kind:  IRLoad,
			Flags: ins.Flags,
			SubOp: ins.SubOp,
			Arg0:  uint32(a0),
			Arg1:  a1,
			Aux:   ins.Aux,
			Data:  ins.Data,
		})
		memo[id] = res
		return res, true
	}
	return NoInstr, false
}

func tryFuseStdlibCombinator(prog *Program, qualName string, headID InstrID, revArgs []InstrID, isReachable bool, fnEnv, allocEnv map[token.StringID]IRInstr, appEnv map[token.StringID]uint32, userSyms, nonFlatSyms, mutableSyms map[token.StringID]bool, state *optInlineState) (IRInstr, bool) {
	switch len(revArgs) {
	case 1:
		argID := revArgs[0]
		if int(argID) < len(prog.Instrs) {
			argIns := prog.Instrs[argID]
			if argIns.Kind == IRPrim && argIns.SubOp == PrimCons && int(argIns.Arg0) < len(prog.Instrs) && int(argIns.Arg1) < len(prog.Instrs) {
				switch qualName {
				case "List.isEmpty":
					if isPureExpr(prog, prog.Instrs[argIns.Arg0], fnEnv, userSyms, mutableSyms) && isPureExpr(prog, prog.Instrs[argIns.Arg1], fnEnv, userSyms, mutableSyms) {
						return boolConstInstr(false), true
					}
				case "List.head":
					if isPureExpr(prog, prog.Instrs[argIns.Arg1], fnEnv, userSyms, mutableSyms) {
						return prog.Instrs[argIns.Arg0], true
					}
				case "List.tail":
					if isPureExpr(prog, prog.Instrs[argIns.Arg0], fnEnv, userSyms, mutableSyms) {
						return prog.Instrs[argIns.Arg1], true
					}
				}
			}
		}
		if allocIns, ok := resolveKnownAlloc(prog, argID, fnEnv, allocEnv, userSyms, nonFlatSyms, mutableSyms); ok {
			switch qualName {
			case "Option.isSome":
				if allocIns.SubOp == AllocADT {
					tag := prog.Strings.String(token.StringID(allocIns.Data))
					return boolConstInstr(tag == "Some"), true
				}
			case "Option.isNone":
				if allocIns.SubOp == AllocADT {
					tag := prog.Strings.String(token.StringID(allocIns.Data))
					return boolConstInstr(tag == "None"), true
				}
			case "Result.isOk":
				if allocIns.SubOp == AllocADT {
					tag := prog.Strings.String(token.StringID(allocIns.Data))
					return boolConstInstr(tag == "Ok"), true
				}
			case "Result.isError":
				if allocIns.SubOp == AllocADT {
					tag := prog.Strings.String(token.StringID(allocIns.Data))
					return boolConstInstr(tag == "Error"), true
				}
			case "List.isEmpty":
				if allocIns.SubOp == AllocList {
					return boolConstInstr(allocIns.Arg1 == 0), true
				}
			case "List.length":
				if allocIns.SubOp == AllocList {
					return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(allocIns.Arg1)}, true
				}
			case "Array.length":
				if allocIns.SubOp == AllocArray {
					return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(allocIns.Arg1)}, true
				}
			case "List.head":
				if allocIns.SubOp == AllocList && allocIns.Arg1 > 0 && int(allocIns.Arg0) < len(prog.Extra) {
					elemID := prog.Extra[allocIns.Arg0]
					if int(elemID) < len(prog.Instrs) {
						return prog.Instrs[elemID], true
					}
				}
			case "List.tail":
				if allocIns.SubOp == AllocList && allocIns.Arg1 > 0 && int(allocIns.Arg0+allocIns.Arg1) <= len(prog.Extra) {
					return IRInstr{Kind: IRAlloc, SubOp: AllocList, Arg0: allocIns.Arg0 + 1, Arg1: allocIns.Arg1 - 1}, true
				}
			}
		}

		var innerRevBuf [8]InstrID
		if innerQual, _, innerRevArgs, consumedSym, ok := resolveStdlibApp(prog, argID, isReachable, appEnv, userSyms, nonFlatSyms, &innerRevBuf); ok {
			switch qualName {
			case "List.length", "List.isEmpty":
				if innerQual == "List.rev" && len(innerRevArgs) == 1 && headID != NoInstr {
					delete(appEnv, consumedSym)
					return IRInstr{Kind: IRApp, Arg0: uint32(headID), Arg1: uint32(innerRevArgs[0])}, true
				}
				if innerQual == "List.map" && len(innerRevArgs) == 2 && headID != NoInstr &&
					isPureCallback(prog, innerRevArgs[1], fnEnv, userSyms, mutableSyms) {
					delete(appEnv, consumedSym)
					return IRInstr{Kind: IRApp, Arg0: uint32(headID), Arg1: uint32(innerRevArgs[0])}, true
				}
			case "Array.length":
				if innerQual == "Array.rev" && len(innerRevArgs) == 1 && headID != NoInstr {
					delete(appEnv, consumedSym)
					return IRInstr{Kind: IRApp, Arg0: uint32(headID), Arg1: uint32(innerRevArgs[0])}, true
				}
				if innerQual == "Array.map" && len(innerRevArgs) == 2 && headID != NoInstr &&
					isPureCallback(prog, innerRevArgs[1], fnEnv, userSyms, mutableSyms) {
					delete(appEnv, consumedSym)
					return IRInstr{Kind: IRApp, Arg0: uint32(headID), Arg1: uint32(innerRevArgs[0])}, true
				}
			case "List.rev":
				if innerQual == "List.rev" && len(innerRevArgs) == 1 && int(innerRevArgs[0]) < len(prog.Instrs) {
					delete(appEnv, consumedSym)
					return prog.Instrs[innerRevArgs[0]], true
				}
			}
		}

	case 2:
		firstArg := revArgs[1]
		secondArg := revArgs[0]
		if int(firstArg) >= len(prog.Instrs) || int(secondArg) >= len(prog.Instrs) {
			return IRInstr{}, false
		}
		firstIns := prog.Instrs[firstArg]

		switch qualName {
		case "List.map", "Array.map", "Option.map", "Result.map":
			var innerRevBuf [8]InstrID
			if innerQual, _, innerRevArgs, consumedSym, ok := resolveStdlibApp(prog, secondArg, isReachable, appEnv, userSyms, nonFlatSyms, &innerRevBuf); ok &&
				innerQual == qualName && len(innerRevArgs) == 2 && headID != NoInstr {
				innerFn := innerRevArgs[1]
				innerSrc := innerRevArgs[0]
				if isPureCallback(prog, firstArg, fnEnv, userSyms, mutableSyms) && isPureCallback(prog, innerFn, fnEnv, userSyms, mutableSyms) {
					delete(appEnv, consumedSym)
					paramSym := freshOptSym(prog, prog.Strings.InternString("__fuse"), state)
					varRef := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(paramSym)})
					innerAppIns := IRInstr{Kind: IRApp, Arg0: uint32(innerFn), Arg1: uint32(varRef)}
					if inlined, okIn := tryInlineApp(prog, innerAppIns, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okIn {
						innerAppIns = inlined
					}
					innerAppID := prog.Emit(innerAppIns)
					outerAppIns := IRInstr{Kind: IRApp, Flags: IRFlagTailCall, Arg0: uint32(firstArg), Arg1: uint32(innerAppID)}
					if inlined, okOut := tryInlineApp(prog, outerAppIns, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okOut {
						outerAppIns = inlined
					}
					outerAppID := prog.Emit(outerAppIns)
					composedFnID := prog.Emit(IRInstr{
						Kind: IRFn,
						Arg0: uint32(outerAppID),
						Arg1: uint32(NoInstr),
						Data: uint64(paramSym),
					})
					partAppID := prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(headID), Arg1: uint32(composedFnID)})
					return IRInstr{Kind: IRApp, Arg0: uint32(partAppID), Arg1: uint32(innerSrc)}, true
				}
			}

		case "List.filter", "Array.filter":
			var innerRevBuf [8]InstrID
			if innerQual, _, innerRevArgs, consumedSym, ok := resolveStdlibApp(prog, secondArg, isReachable, appEnv, userSyms, nonFlatSyms, &innerRevBuf); ok &&
				innerQual == qualName && len(innerRevArgs) == 2 && headID != NoInstr {
				innerPred := innerRevArgs[1]
				innerSrc := innerRevArgs[0]
				if isPureCallback(prog, firstArg, fnEnv, userSyms, mutableSyms) && isPureCallback(prog, innerPred, fnEnv, userSyms, mutableSyms) {
					delete(appEnv, consumedSym)
					paramSym := freshOptSym(prog, prog.Strings.InternString("__flt"), state)
					varRef := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(paramSym)})
					p1App := IRInstr{Kind: IRApp, Arg0: uint32(innerPred), Arg1: uint32(varRef)}
					if inlined, okIn := tryInlineApp(prog, p1App, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okIn {
						p1App = inlined
					}
					p1ID := prog.Emit(p1App)
					p2App := IRInstr{Kind: IRApp, Flags: IRFlagTailCall, Arg0: uint32(firstArg), Arg1: uint32(varRef)}
					if inlined, okOut := tryInlineApp(prog, p2App, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okOut {
						p2App = inlined
					}
					p2ID := prog.Emit(p2App)
					falseID := prog.Emit(boolConstInstr(false))
					// Short-circuiting IRSwitch (never eager PrimAnd) to preserve guard preconditions.
					swStart, swCount := prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: p2ID}})
					swID := prog.Emit(IRInstr{
						Kind: IRSwitch,
						Arg0: uint32(p1ID),
						Arg1: swStart,
						Aux:  uint32(falseID),
						Data: uint64(swCount),
					})
					fusedFnID := prog.Emit(IRInstr{
						Kind: IRFn,
						Arg0: uint32(swID),
						Arg1: uint32(NoInstr),
						Data: uint64(paramSym),
					})
					partAppID := prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(headID), Arg1: uint32(fusedFnID)})
					return IRInstr{Kind: IRApp, Arg0: uint32(partAppID), Arg1: uint32(innerSrc)}, true
				}
			}

		case "List.exists", "List.forall", "Array.exists", "Array.forall":
			wantMap := "List.map"
			if strings.HasPrefix(qualName, "Array.") {
				wantMap = "Array.map"
			}
			var innerRevBuf [8]InstrID
			if innerQual, _, innerRevArgs, consumedSym, ok := resolveStdlibApp(prog, secondArg, isReachable, appEnv, userSyms, nonFlatSyms, &innerRevBuf); ok &&
				innerQual == wantMap && len(innerRevArgs) == 2 && headID != NoInstr {
				mapFn := innerRevArgs[1]
				innerSrc := innerRevArgs[0]
				if isPureCallback(prog, firstArg, fnEnv, userSyms, mutableSyms) && isPureCallback(prog, mapFn, fnEnv, userSyms, mutableSyms) {
					delete(appEnv, consumedSym)
					paramSym := freshOptSym(prog, prog.Strings.InternString("__pred"), state)
					varRef := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(paramSym)})
					innerApp := IRInstr{Kind: IRApp, Arg0: uint32(mapFn), Arg1: uint32(varRef)}
					if inlined, okIn := tryInlineApp(prog, innerApp, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okIn {
						innerApp = inlined
					}
					innerAppID := prog.Emit(innerApp)
					outerApp := IRInstr{Kind: IRApp, Flags: IRFlagTailCall, Arg0: uint32(firstArg), Arg1: uint32(innerAppID)}
					if inlined, okOut := tryInlineApp(prog, outerApp, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okOut {
						outerApp = inlined
					}
					outerAppID := prog.Emit(outerApp)
					composedFnID := prog.Emit(IRInstr{
						Kind: IRFn,
						Arg0: uint32(outerAppID),
						Arg1: uint32(NoInstr),
						Data: uint64(paramSym),
					})
					partAppID := prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(headID), Arg1: uint32(composedFnID)})
					return IRInstr{Kind: IRApp, Arg0: uint32(partAppID), Arg1: uint32(innerSrc)}, true
				}
			}
		}

		allocIns, ok := resolveKnownAlloc(prog, secondArg, fnEnv, allocEnv, userSyms, nonFlatSyms, mutableSyms)
		if !ok {
			return IRInstr{}, false
		}
		if qualName == "List.map" && allocIns.SubOp == AllocList && allocIns.Arg1 == 0 && isPureCallback(prog, firstArg, fnEnv, userSyms, mutableSyms) {
			return allocIns, true
		}
		if allocIns.SubOp != AllocADT {
			return IRInstr{}, false
		}
		adtIns := allocIns
		tag := prog.Strings.String(token.StringID(adtIns.Data))
		switch qualName {
		case "Option.defaultValue":
			if tag == "Some" && InstrID(adtIns.Arg0) != NoInstr && int(adtIns.Arg0) < len(prog.Instrs) && isPureExpr(prog, firstIns, fnEnv, userSyms, mutableSyms) {
				return prog.Instrs[adtIns.Arg0], true
			}
			if tag == "None" {
				return firstIns, true
			}
		case "Result.defaultValue":
			if tag == "Ok" && InstrID(adtIns.Arg0) != NoInstr && int(adtIns.Arg0) < len(prog.Instrs) && isPureExpr(prog, firstIns, fnEnv, userSyms, mutableSyms) {
				return prog.Instrs[adtIns.Arg0], true
			}
			if tag == "Error" {
				return firstIns, true
			}
		case "Option.orElse":
			if tag == "Some" && isPureExpr(prog, firstIns, fnEnv, userSyms, mutableSyms) {
				return adtIns, true
			}
			if tag == "None" {
				return firstIns, true
			}
		case "Result.orElse":
			if tag == "Ok" && isPureExpr(prog, firstIns, fnEnv, userSyms, mutableSyms) {
				return adtIns, true
			}
			if tag == "Error" {
				return firstIns, true
			}
		case "Option.bind":
			if tag == "Some" && InstrID(adtIns.Arg0) != NoInstr {
				app := IRInstr{Kind: IRApp, Arg0: uint32(firstArg), Arg1: adtIns.Arg0}
				if inlined, okIn := tryInlineApp(prog, app, isReachable, fnEnv, allocEnv, appEnv, userSyms, nonFlatSyms, mutableSyms, state); okIn {
					return inlined, true
				}
				return app, true
			}
			if tag == "None" && isPureExpr(prog, firstIns, fnEnv, userSyms, mutableSyms) {
				return adtIns, true
			}
		case "Result.bind":
			if tag == "Ok" && InstrID(adtIns.Arg0) != NoInstr {
				app := IRInstr{Kind: IRApp, Arg0: uint32(firstArg), Arg1: adtIns.Arg0}
				if inlined, okIn := tryInlineApp(prog, app, isReachable, fnEnv, allocEnv, appEnv, userSyms, nonFlatSyms, mutableSyms, state); okIn {
					return inlined, true
				}
				return app, true
			}
			if tag == "Error" && isPureExpr(prog, firstIns, fnEnv, userSyms, mutableSyms) {
				return adtIns, true
			}
		case "Option.map":
			if tag == "None" && isPureExpr(prog, firstIns, fnEnv, userSyms, mutableSyms) {
				return adtIns, true
			}
			if tag == "Some" && InstrID(adtIns.Arg0) != NoInstr {
				app := IRInstr{Kind: IRApp, Arg0: uint32(firstArg), Arg1: adtIns.Arg0}
				if inlined, okIn := tryInlineApp(prog, app, isReachable, fnEnv, allocEnv, appEnv, userSyms, nonFlatSyms, mutableSyms, state); okIn {
					valID := prog.Emit(inlined)
					return IRInstr{Kind: IRAlloc, SubOp: AllocADT, Arg0: uint32(valID), Data: adtIns.Data}, true
				}
			}
		case "Result.map":
			if tag == "Error" && isPureExpr(prog, firstIns, fnEnv, userSyms, mutableSyms) {
				return adtIns, true
			}
			if tag == "Ok" && InstrID(adtIns.Arg0) != NoInstr {
				app := IRInstr{Kind: IRApp, Arg0: uint32(firstArg), Arg1: adtIns.Arg0}
				if inlined, okIn := tryInlineApp(prog, app, isReachable, fnEnv, allocEnv, appEnv, userSyms, nonFlatSyms, mutableSyms, state); okIn {
					valID := prog.Emit(inlined)
					return IRInstr{Kind: IRAlloc, SubOp: AllocADT, Arg0: uint32(valID), Data: adtIns.Data}, true
				}
			}
		}

	case 3:
		// List.fold / Array.fold over map or filter:
		// revArgs = [xs, acc, f]
		if qualName != "List.fold" && qualName != "Array.fold" {
			return IRInstr{}, false
		}
		foldFn := revArgs[2]
		accArg := revArgs[1]
		srcArg := revArgs[0]
		if headID == NoInstr || int(foldFn) >= len(prog.Instrs) || int(accArg) >= len(prog.Instrs) || int(srcArg) >= len(prog.Instrs) {
			return IRInstr{}, false
		}
		wantMap := "List.map"
		wantFilter := "List.filter"
		if qualName == "Array.fold" {
			wantMap = "Array.map"
			wantFilter = "Array.filter"
		}
		var innerRevBuf [8]InstrID
		innerQual, _, innerRevArgs, consumedSym, ok := resolveStdlibApp(prog, srcArg, isReachable, appEnv, userSyms, nonFlatSyms, &innerRevBuf)
		if !ok || len(innerRevArgs) != 2 {
			return IRInstr{}, false
		}
		if innerQual != wantMap && innerQual != wantFilter {
			return IRInstr{}, false
		}
		innerCb := innerRevArgs[1]
		innerSrc := innerRevArgs[0]
		if !isPureCallback(prog, innerCb, fnEnv, userSyms, mutableSyms) || !isPureCurriedCallback(prog, foldFn, 2, fnEnv, userSyms, mutableSyms) {
			return IRInstr{}, false
		}
		delete(appEnv, consumedSym)
		accSym := freshOptSym(prog, prog.Strings.InternString("__a"), state)
		elemSym := freshOptSym(prog, prog.Strings.InternString("__x"), state)
		accRef := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(accSym)})
		elemRef := prog.Emit(IRInstr{Kind: IRVar, Data: uint64(elemSym)})

		var bodyID InstrID
		if innerQual == wantMap {
			// fn __a -> fn __x -> f __a (g __x)
			gApp := IRInstr{Kind: IRApp, Arg0: uint32(innerCb), Arg1: uint32(elemRef)}
			if inlined, okIn := tryInlineApp(prog, gApp, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okIn {
				gApp = inlined
			}
			gID := prog.Emit(gApp)
			fPartID := prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(foldFn), Arg1: uint32(accRef)})
			fFull := IRInstr{Kind: IRApp, Flags: IRFlagTailCall, Arg0: uint32(fPartID), Arg1: uint32(gID)}
			if inlined, okOut := tryInlineApp(prog, fFull, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okOut {
				fFull = inlined
			}
			bodyID = prog.Emit(fFull)
		} else {
			// fn __a -> fn __x -> if p __x then f __a __x else __a
			pApp := IRInstr{Kind: IRApp, Arg0: uint32(innerCb), Arg1: uint32(elemRef)}
			if inlined, okIn := tryInlineApp(prog, pApp, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okIn {
				pApp = inlined
			}
			pID := prog.Emit(pApp)
			fPartID := prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(foldFn), Arg1: uint32(accRef)})
			fFull := IRInstr{Kind: IRApp, Flags: IRFlagTailCall, Arg0: uint32(fPartID), Arg1: uint32(elemRef)}
			if inlined, okOut := tryInlineApp(prog, fFull, false, fnEnv, allocEnv, nil, userSyms, nonFlatSyms, mutableSyms, state); okOut {
				fFull = inlined
			}
			fFullID := prog.Emit(fFull)
			swStart, swCount := prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: fFullID}})
			bodyID = prog.Emit(IRInstr{
				Kind: IRSwitch,
				Arg0: uint32(pID),
				Arg1: swStart,
				Aux:  uint32(accRef),
				Data: uint64(swCount),
			})
		}

		innerFnID := prog.Emit(IRInstr{Kind: IRFn, Arg0: uint32(bodyID), Arg1: uint32(NoInstr), Data: uint64(elemSym)})
		outerFnID := prog.Emit(IRInstr{Kind: IRFn, Arg0: uint32(innerFnID), Arg1: uint32(NoInstr), Data: uint64(accSym)})
		app1 := prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(headID), Arg1: uint32(outerFnID)})
		app2 := prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(app1), Arg1: uint32(accArg)})
		return IRInstr{Kind: IRApp, Arg0: uint32(app2), Arg1: uint32(innerSrc)}, true
	}
	return IRInstr{}, false
}

func evalInlineConstExpr(prog *Program, id InstrID, paramToArg map[token.StringID]InstrID, depth int) (IRInstr, bool) {
	if depth > 4 || id == NoInstr || int(id) >= len(prog.Instrs) {
		return IRInstr{}, false
	}
	ins := prog.Instrs[id]
	switch ins.Kind {
	case IRConst:
		return ins, true
	case IRVar:
		if argID, ok := paramToArg[token.StringID(ins.Data)]; ok && int(argID) < len(prog.Instrs) {
			argIns := prog.Instrs[argID]
			if argIns.Kind == IRConst {
				return argIns, true
			}
		}
		return IRInstr{}, false
	case IRPrim:
		if ins.SubOp == PrimSeqBlock || ins.SubOp == PrimSprintf || int(ins.Arg0) >= len(prog.Instrs) {
			return IRInstr{}, false
		}
		lhs, ok := evalInlineConstExpr(prog, InstrID(ins.Arg0), paramToArg, depth+1)
		if !ok {
			return IRInstr{}, false
		}
		if ins.SubOp == PrimNeg || ins.SubOp == PrimNot {
			return evalFoldedOperands(prog, ins.SubOp, lhs, IRInstr{}, false)
		}
		if ins.Arg1 == uint32(NoInstr) || int(ins.Arg1) >= len(prog.Instrs) {
			return IRInstr{}, false
		}
		rhs, ok := evalInlineConstExpr(prog, InstrID(ins.Arg1), paramToArg, depth+1)
		if !ok {
			return IRInstr{}, false
		}
		return evalFoldedOperands(prog, ins.SubOp, lhs, rhs, true)
	}
	return IRInstr{}, false
}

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

func tryFoldLoad(prog *Program, ins IRInstr, fnEnv, allocEnv map[token.StringID]IRInstr, userSyms, nonFlatSyms, mutableSyms map[token.StringID]bool) (IRInstr, bool) {
	if int(ins.Arg0) >= len(prog.Instrs) {
		return IRInstr{}, false
	}
	srcIns := prog.Instrs[ins.Arg0]
	if srcIns.Kind == IRVar {
		sym := token.StringID(srcIns.Data)
		if !nonFlatSyms[sym] {
			if lookedUp, ok := allocEnv[sym]; ok {
				srcIns = lookedUp
			}
		}
	}

	// List deforestation on PrimCons(h, t)
	if srcIns.Kind == IRPrim && srcIns.SubOp == PrimCons && int(srcIns.Arg0) < len(prog.Instrs) && int(srcIns.Arg1) < len(prog.Instrs) {
		switch ins.SubOp {
		case LoadListIsEmpty:
			if isPureExpr(prog, prog.Instrs[srcIns.Arg0], fnEnv, userSyms, mutableSyms) && isPureExpr(prog, prog.Instrs[srcIns.Arg1], fnEnv, userSyms, mutableSyms) {
				return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0}, true
			}
		case LoadListHead:
			if isPureExpr(prog, prog.Instrs[srcIns.Arg1], fnEnv, userSyms, mutableSyms) {
				return prog.Instrs[srcIns.Arg0], true
			}
		case LoadListTail:
			if isPureExpr(prog, prog.Instrs[srcIns.Arg0], fnEnv, userSyms, mutableSyms) {
				return prog.Instrs[srcIns.Arg1], true
			}
		}
	}

	if srcIns.Kind != IRAlloc || !isPureExpr(prog, srcIns, fnEnv, userSyms, mutableSyms) {
		return IRInstr{}, false
	}

	switch ins.SubOp {
	case LoadTupleElem:
		if srcIns.SubOp == AllocTuple && ins.Arg1 < srcIns.Arg1 && int(srcIns.Arg0+ins.Arg1) < len(prog.Extra) {
			elemID := prog.Extra[srcIns.Arg0+ins.Arg1]
			if int(elemID) < len(prog.Instrs) {
				return prog.Instrs[elemID], true
			}
		}
	case LoadRecordField:
		if prog.mutatedFields[token.StringID(ins.Data)] {
			return IRInstr{}, false
		}
		if srcIns.SubOp == AllocRecord {
			wantField := uint32(ins.Data)
			cur := srcIns
			for depth := 0; depth < 8 && cur.Kind == IRAlloc && cur.SubOp == AllocRecord; depth++ {
				for j := uint32(0); j+1 < cur.Arg1; j += 2 {
					if int(cur.Arg0+j+1) < len(prog.Extra) && prog.Extra[cur.Arg0+j] == wantField {
						valID := prog.Extra[cur.Arg0+j+1]
						if int(valID) < len(prog.Instrs) {
							return prog.Instrs[valID], true
						}
					}
				}
				if cur.Flags == 0 {
					break
				}
				baseIns, ok := resolveKnownAlloc(prog, InstrID(cur.Aux), fnEnv, allocEnv, userSyms, nonFlatSyms, mutableSyms)
				if !ok {
					// Forward un-overridden immutable field directly to unknown base record.
					if int(cur.Aux) < len(prog.Instrs) && isPureExpr(prog, cur, fnEnv, userSyms, mutableSyms) {
						return IRInstr{Kind: IRLoad, SubOp: LoadRecordField, Arg0: cur.Aux, Data: ins.Data}, true
					}
					break
				}
				cur = baseIns
			}
		}
	case LoadADTTag:
		if srcIns.SubOp == AllocADT {
			return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: srcIns.Data}, true
		}
	case LoadADTPayload:
		if srcIns.SubOp == AllocADT && (ins.Data == 0 || srcIns.Data == ins.Data) && InstrID(srcIns.Arg0) != NoInstr && int(srcIns.Arg0) < len(prog.Instrs) {
			return prog.Instrs[srcIns.Arg0], true
		}
	case LoadListIsEmpty:
		if srcIns.SubOp == AllocList {
			isEmpty := uint64(0)
			if srcIns.Arg1 == 0 {
				isEmpty = 1
			}
			return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: isEmpty}, true
		}
	case LoadListHead:
		if srcIns.SubOp == AllocList && srcIns.Arg1 > 0 && int(srcIns.Arg0) < len(prog.Extra) {
			headID := prog.Extra[srcIns.Arg0]
			if int(headID) < len(prog.Instrs) {
				return prog.Instrs[headID], true
			}
		}
	case LoadListTail:
		if srcIns.SubOp == AllocList && srcIns.Arg1 > 0 && int(srcIns.Arg0+srcIns.Arg1) <= len(prog.Extra) {
			return IRInstr{Kind: IRAlloc, SubOp: AllocList, Arg0: srcIns.Arg0 + 1, Arg1: srcIns.Arg1 - 1}, true
		}
	}
	return IRInstr{}, false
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

func isIntConstVal(ins IRInstr, val int64) bool {
	return ins.Kind == IRConst && ins.SubOp == ConstInt && int64(ins.Data) == val
}

func isFloatConstVal(ins IRInstr, val float64) bool {
	return ins.Kind == IRConst && ins.SubOp == ConstFloat && math.Float64frombits(ins.Data) == val
}

func isBoolConstVal(ins IRInstr, val bool) bool {
	return ins.Kind == IRConst && ins.SubOp == ConstBool && (ins.Data != 0) == val
}

func samePureOperand(lhs, rhs IRInstr, unsafeSyms map[token.StringID]bool) bool {
	if lhs.Kind != rhs.Kind || lhs.SubOp != rhs.SubOp || lhs.Data != rhs.Data {
		return false
	}
	if lhs.Kind == IRConst {
		return lhs.SubOp != ConstFloat // avoid NaN == NaN folding
	}
	if lhs.Kind == IRVar {
		sym := token.StringID(lhs.Data)
		return sym != token.NoString && !unsafeSyms[sym]
	}
	return false
}

func isKnownBoolExpr(ins IRInstr) bool {
	if ins.Kind == IRConst && ins.SubOp == ConstBool {
		return true
	}
	if ins.Kind == IRPrim {
		switch ins.SubOp {
		case PrimNot, PrimAnd, PrimOr, PrimEq, PrimNeq, PrimLt, PrimLe, PrimGt, PrimGe:
			return true
		}
	}
	return false
}

func samePureExpr(prog *Program, lhs, rhs IRInstr, unsafeSyms map[token.StringID]bool) bool {
	if samePureOperand(lhs, rhs, unsafeSyms) {
		return true
	}
	if lhs.Kind == IRPrim && rhs.Kind == IRPrim && lhs.SubOp == rhs.SubOp && (lhs.Flags&^IRFlagIntOp) == (rhs.Flags&^IRFlagIntOp) {
		switch lhs.SubOp {
		case PrimNeg, PrimNot:
			return int(lhs.Arg0) < len(prog.Instrs) && int(rhs.Arg0) < len(prog.Instrs) &&
				samePureOperand(prog.Instrs[lhs.Arg0], prog.Instrs[rhs.Arg0], unsafeSyms)
		case PrimAdd, PrimSub, PrimMul, PrimEq, PrimNeq, PrimLt, PrimLe, PrimGt, PrimGe, PrimAnd, PrimOr:
			return int(lhs.Arg0) < len(prog.Instrs) && int(rhs.Arg0) < len(prog.Instrs) &&
				int(lhs.Arg1) < len(prog.Instrs) && int(rhs.Arg1) < len(prog.Instrs) &&
				samePureOperand(prog.Instrs[lhs.Arg0], prog.Instrs[rhs.Arg0], unsafeSyms) &&
				samePureOperand(prog.Instrs[lhs.Arg1], prog.Instrs[rhs.Arg1], unsafeSyms)
		}
	}
	return false
}

func isNegationOf(prog *Program, cand, other IRInstr, unsafeSyms map[token.StringID]bool) bool {
	if cand.Kind != IRPrim || cand.SubOp != PrimNot || int(cand.Arg0) >= len(prog.Instrs) {
		return false
	}
	return samePureExpr(prog, prog.Instrs[cand.Arg0], other, unsafeSyms)
}

func tryFoldPrim(prog *Program, ins IRInstr, userSyms, unsafeSyms map[token.StringID]bool) (IRInstr, bool) {
	if ins.SubOp == PrimSeqBlock && ins.Arg1 == 1 {
		childID := prog.Extra[ins.Arg0]
		if int(childID) < len(prog.Instrs) {
			return prog.Instrs[childID], true
		}
	}

	if int(ins.Arg0) >= len(prog.Instrs) {
		return IRInstr{}, false
	}
	lhs := prog.Instrs[ins.Arg0]
	if ins.SubOp == PrimNeg || ins.SubOp == PrimNot {
		if folded, ok := evalFoldedOperands(prog, ins.SubOp, lhs, IRInstr{}, false); ok {
			return folded, true
		}
		// Double negation elimination: -(-x) -> x, not (not x) -> x
		if lhs.Kind == IRPrim && lhs.SubOp == ins.SubOp && int(lhs.Arg0) < len(prog.Instrs) {
			return prog.Instrs[lhs.Arg0], true
		}
		// Negated equality inversion: not (a == b) -> a != b, not (a != b) -> a == b
		if ins.SubOp == PrimNot && lhs.Kind == IRPrim {
			switch lhs.SubOp {
			case PrimEq:
				return IRInstr{Kind: IRPrim, SubOp: PrimNeq, Flags: lhs.Flags, Arg0: lhs.Arg0, Arg1: lhs.Arg1}, true
			case PrimNeq:
				return IRInstr{Kind: IRPrim, SubOp: PrimEq, Flags: lhs.Flags, Arg0: lhs.Arg0, Arg1: lhs.Arg1}, true
			}
		}
		return IRInstr{}, false
	}
	if ins.Arg1 == uint32(NoInstr) || int(ins.Arg1) >= len(prog.Instrs) {
		return IRInstr{}, false
	}
	rhs := prog.Instrs[ins.Arg1]
	if folded, ok := evalFoldedOperands(prog, ins.SubOp, lhs, rhs, true); ok {
		return folded, true
	}
	return tryAlgebraicSimplify(prog, ins, lhs, rhs, userSyms, unsafeSyms)
}

func isProvenIntInstr(ins IRInstr) bool {
	if ins.Kind == IRConst && ins.SubOp == ConstInt {
		return true
	}
	if ins.Kind == IRPrim && ins.Flags&IRFlagIntOp != 0 {
		switch ins.SubOp {
		case PrimAdd, PrimSub, PrimMul, PrimDiv, PrimMod, PrimNeg:
			return true
		}
	}
	return false
}

func isProvenIntOp(ins, lhs, rhs IRInstr) bool {
	return ins.Flags&IRFlagIntOp != 0 || isProvenIntInstr(lhs) || isProvenIntInstr(rhs)
}

func tryAlgebraicSimplify(prog *Program, ins IRInstr, lhs, rhs IRInstr, userSyms, unsafeSyms map[token.StringID]bool) (IRInstr, bool) {
	provenInt := isProvenIntOp(ins, lhs, rhs)
	switch ins.SubOp {
	case PrimAdd:
		if isIntConstVal(rhs, 0) || isFloatConstVal(rhs, 0) {
			return lhs, true
		}
		if isIntConstVal(lhs, 0) || isFloatConstVal(lhs, 0) {
			return rhs, true
		}
		// (x - y) + y -> x (proven integers only; unsound for float Inf/NaN/rounding)
		if provenInt && lhs.Kind == IRPrim && lhs.SubOp == PrimSub && (lhs.Flags&^IRFlagIntOp) == 0 &&
			int(lhs.Arg0) < len(prog.Instrs) && int(lhs.Arg1) < len(prog.Instrs) &&
			samePureOperand(prog.Instrs[lhs.Arg1], rhs, unsafeSyms) &&
			isPureExpr(prog, prog.Instrs[lhs.Arg0], nil, userSyms, unsafeSyms) {
			return prog.Instrs[lhs.Arg0], true
		}
		// (x + c1) + c2 -> x + (c1 + c2) when c1, c2 are int constants
		if lhs.Kind == IRPrim && (lhs.SubOp == PrimAdd || lhs.SubOp == PrimSub) && (lhs.Flags&^IRFlagIntOp) == 0 &&
			int(lhs.Arg0) < len(prog.Instrs) && int(lhs.Arg1) < len(prog.Instrs) &&
			rhs.Kind == IRConst && rhs.SubOp == ConstInt {
			l1 := prog.Instrs[lhs.Arg1]
			if l1.Kind == IRConst && l1.SubOp == ConstInt {
				c1 := int64(l1.Data)
				if lhs.SubOp == PrimSub {
					c1 = -c1
				}
				cSum := c1 + int64(rhs.Data)
				if cSum == 0 {
					return prog.Instrs[lhs.Arg0], true
				}
				cID := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(cSum)})
				return IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: lhs.Arg0, Arg1: uint32(cID)}, true
			}
		}

	case PrimSub:
		if isIntConstVal(rhs, 0) || isFloatConstVal(rhs, 0) {
			return lhs, true
		}
		// x - x -> 0 (proven integers only; float Inf - Inf is NaN and must return float)
		if provenInt && (ins.Flags&^IRFlagIntOp) == 0 && samePureOperand(lhs, rhs, unsafeSyms) {
			return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0}, true
		}
		// (x + y) - y -> x, (y + x) - y -> x (proven integers only)
		if provenInt && lhs.Kind == IRPrim && lhs.SubOp == PrimAdd && (lhs.Flags&^IRFlagIntOp) == 0 &&
			int(lhs.Arg0) < len(prog.Instrs) && int(lhs.Arg1) < len(prog.Instrs) {
			l0 := prog.Instrs[lhs.Arg0]
			l1 := prog.Instrs[lhs.Arg1]
			if samePureOperand(l1, rhs, unsafeSyms) && isPureExpr(prog, l0, nil, userSyms, unsafeSyms) {
				return l0, true
			}
			if samePureOperand(l0, rhs, unsafeSyms) && isPureExpr(prog, l1, nil, userSyms, unsafeSyms) {
				return l1, true
			}
		}
		// (x + c1) - c2 -> x + (c1 - c2) when c1, c2 are int constants
		if lhs.Kind == IRPrim && (lhs.SubOp == PrimAdd || lhs.SubOp == PrimSub) && (lhs.Flags&^IRFlagIntOp) == 0 &&
			int(lhs.Arg0) < len(prog.Instrs) && int(lhs.Arg1) < len(prog.Instrs) &&
			rhs.Kind == IRConst && rhs.SubOp == ConstInt {
			l1 := prog.Instrs[lhs.Arg1]
			if l1.Kind == IRConst && l1.SubOp == ConstInt {
				c1 := int64(l1.Data)
				if lhs.SubOp == PrimSub {
					c1 = -c1
				}
				cDiff := c1 - int64(rhs.Data)
				if cDiff == 0 {
					return prog.Instrs[lhs.Arg0], true
				}
				cID := prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(cDiff)})
				return IRInstr{Kind: IRPrim, SubOp: PrimAdd, Flags: IRFlagIntOp, Arg0: lhs.Arg0, Arg1: uint32(cID)}, true
			}
		}

	case PrimMul:
		if isIntConstVal(rhs, 1) || isFloatConstVal(rhs, 1) {
			return lhs, true
		}
		if isIntConstVal(lhs, 1) || isFloatConstVal(lhs, 1) {
			return rhs, true
		}
		if isIntConstVal(rhs, 0) && isPureExpr(prog, lhs, nil, userSyms, unsafeSyms) {
			return rhs, true
		}
		if isIntConstVal(lhs, 0) && isPureExpr(prog, rhs, nil, userSyms, unsafeSyms) {
			return lhs, true
		}
	case PrimDiv:
		if isIntConstVal(rhs, 1) || isFloatConstVal(rhs, 1) {
			return lhs, true
		}
	case PrimAnd:
		if isBoolConstVal(rhs, true) {
			return lhs, true
		}
		if isBoolConstVal(lhs, true) {
			return rhs, true
		}
		if isBoolConstVal(lhs, false) {
			return lhs, true
		}
		if isBoolConstVal(rhs, false) && isPureExpr(prog, lhs, nil, userSyms, unsafeSyms) {
			return rhs, true
		}
		if samePureOperand(lhs, rhs, unsafeSyms) {
			return lhs, true
		}
		if isNegationOf(prog, lhs, rhs, unsafeSyms) || isNegationOf(prog, rhs, lhs, unsafeSyms) {
			return boolConstInstr(false), true
		}
	case PrimOr:
		if isBoolConstVal(rhs, false) {
			return lhs, true
		}
		if isBoolConstVal(lhs, false) {
			return rhs, true
		}
		if isBoolConstVal(lhs, true) {
			return lhs, true
		}
		if isBoolConstVal(rhs, true) && isPureExpr(prog, lhs, nil, userSyms, unsafeSyms) {
			return rhs, true
		}
		if samePureOperand(lhs, rhs, unsafeSyms) {
			return lhs, true
		}
		if isNegationOf(prog, lhs, rhs, unsafeSyms) || isNegationOf(prog, rhs, lhs, unsafeSyms) {
			return boolConstInstr(true), true
		}
	case PrimEq:
		if provenInt && samePureOperand(lhs, rhs, unsafeSyms) {
			return boolConstInstr(true), true
		}
		if isKnownBoolExpr(lhs) && rhs.Kind == IRConst && rhs.SubOp == ConstBool {
			if rhs.Data != 0 {
				return lhs, true
			}
			return IRInstr{Kind: IRPrim, SubOp: PrimNot, Arg0: ins.Arg0, Arg1: uint32(NoInstr)}, true
		}
		if isKnownBoolExpr(rhs) && lhs.Kind == IRConst && lhs.SubOp == ConstBool {
			if lhs.Data != 0 {
				return rhs, true
			}
			return IRInstr{Kind: IRPrim, SubOp: PrimNot, Arg0: ins.Arg1, Arg1: uint32(NoInstr)}, true
		}
	case PrimLe, PrimGe:
		if provenInt && samePureOperand(lhs, rhs, unsafeSyms) {
			return boolConstInstr(true), true
		}
	case PrimNeq:
		if provenInt && samePureOperand(lhs, rhs, unsafeSyms) {
			return boolConstInstr(false), true
		}
		if isKnownBoolExpr(lhs) && rhs.Kind == IRConst && rhs.SubOp == ConstBool {
			if rhs.Data == 0 {
				return lhs, true
			}
			return IRInstr{Kind: IRPrim, SubOp: PrimNot, Arg0: ins.Arg0, Arg1: uint32(NoInstr)}, true
		}
		if isKnownBoolExpr(rhs) && lhs.Kind == IRConst && lhs.SubOp == ConstBool {
			if lhs.Data == 0 {
				return rhs, true
			}
			return IRInstr{Kind: IRPrim, SubOp: PrimNot, Arg0: ins.Arg1, Arg1: uint32(NoInstr)}, true
		}
	case PrimLt, PrimGt:
		if provenInt && samePureOperand(lhs, rhs, unsafeSyms) {
			return boolConstInstr(false), true
		}
	}
	return IRInstr{}, false
}

func evalFoldedOperands(prog *Program, subOp uint16, lhs, rhs IRInstr, isBinary bool) (IRInstr, bool) {
	if lhs.Kind != IRConst {
		return IRInstr{}, false
	}

	// Unary primitives: PrimNeg, PrimNot
	if !isBinary {
		if subOp == PrimNeg {
			switch lhs.SubOp {
			case ConstInt:
				return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(-int64(lhs.Data))}, true
			case ConstFloat:
				f := -math.Float64frombits(lhs.Data)
				return IRInstr{Kind: IRConst, SubOp: ConstFloat, Data: math.Float64bits(f)}, true
			}
			return IRInstr{}, false
		}
		if subOp == PrimNot && lhs.SubOp == ConstBool {
			b := uint64(0)
			if lhs.Data == 0 {
				b = 1
			}
			return IRInstr{Kind: IRConst, SubOp: ConstBool, Data: b}, true
		}
		return IRInstr{}, false
	}

	if rhs.Kind != IRConst || lhs.SubOp != rhs.SubOp {
		return IRInstr{}, false
	}

	switch lhs.SubOp {
	case ConstInt:
		a := int64(lhs.Data)
		b := int64(rhs.Data)
		switch subOp {
		case PrimAdd:
			return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(a + b)}, true
		case PrimSub:
			return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(a - b)}, true
		case PrimMul:
			return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(a * b)}, true
		case PrimDiv:
			if b != 0 {
				return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(a / b)}, true
			}
		case PrimMod:
			if b != 0 {
				return IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(a % b)}, true
			}
		case PrimEq:
			return boolConstInstr(a == b), true
		case PrimNeq:
			return boolConstInstr(a != b), true
		case PrimLt:
			return boolConstInstr(a < b), true
		case PrimLe:
			return boolConstInstr(a <= b), true
		case PrimGt:
			return boolConstInstr(a > b), true
		case PrimGe:
			return boolConstInstr(a >= b), true
		}

	case ConstFloat:
		a := math.Float64frombits(lhs.Data)
		b := math.Float64frombits(rhs.Data)
		switch subOp {
		case PrimAdd:
			return IRInstr{Kind: IRConst, SubOp: ConstFloat, Data: math.Float64bits(a + b)}, true
		case PrimSub:
			return IRInstr{Kind: IRConst, SubOp: ConstFloat, Data: math.Float64bits(a - b)}, true
		case PrimMul:
			return IRInstr{Kind: IRConst, SubOp: ConstFloat, Data: math.Float64bits(a * b)}, true
		case PrimDiv:
			if b != 0 {
				return IRInstr{Kind: IRConst, SubOp: ConstFloat, Data: math.Float64bits(a / b)}, true
			}
		case PrimEq:
			return boolConstInstr(a == b), true
		case PrimNeq:
			return boolConstInstr(a != b), true
		case PrimLt:
			return boolConstInstr(a < b), true
		case PrimLe:
			return boolConstInstr(a <= b), true
		case PrimGt:
			return boolConstInstr(a > b), true
		case PrimGe:
			return boolConstInstr(a >= b), true
		}

	case ConstBool:
		a := lhs.Data != 0
		b := rhs.Data != 0
		switch subOp {
		case PrimAnd:
			return boolConstInstr(a && b), true
		case PrimOr:
			return boolConstInstr(a || b), true
		case PrimEq:
			return boolConstInstr(a == b), true
		case PrimNeq:
			return boolConstInstr(a != b), true
		}

	case ConstString:
		s1 := prog.Strings.String(token.StringID(lhs.Data))
		s2 := prog.Strings.String(token.StringID(rhs.Data))
		switch subOp {
		case PrimAdd:
			joined := prog.Strings.InternString(s1 + s2)
			return IRInstr{Kind: IRConst, SubOp: ConstString, Data: uint64(joined)}, true
		case PrimEq:
			return boolConstInstr(s1 == s2), true
		case PrimNeq:
			return boolConstInstr(s1 != s2), true
		}
	}

	return IRInstr{}, false
}

func tryFoldSwitchInstr(prog *Program, ins IRInstr, fnEnv, allocEnv map[token.StringID]IRInstr, userSyms, nonFlatSyms, mutableSyms map[token.StringID]bool) (IRInstr, bool) {
	if target, ok := tryFoldSwitch(prog, ins, fnEnv, allocEnv, userSyms, nonFlatSyms, mutableSyms); ok && int(target) < len(prog.Instrs) {
		return prog.Instrs[target], true
	}
	if int(ins.Arg0) >= len(prog.Instrs) || uint32(ins.Data) != 1 || int(ins.Arg1+1) >= len(prog.Extra) || int(ins.Aux) >= len(prog.Instrs) {
		return IRInstr{}, false
	}
	caseTag := prog.Extra[ins.Arg1]
	targetID := InstrID(prog.Extra[ins.Arg1+1])
	auxID := InstrID(ins.Aux)
	if (caseTag != 0 && caseTag != 1) || int(targetID) >= len(prog.Instrs) {
		return IRInstr{}, false
	}
	condIns := prog.Instrs[ins.Arg0]
	thenID, elseID := targetID, auxID
	if caseTag == 0 {
		thenID, elseID = auxID, targetID
	}
	thenIns := prog.Instrs[thenID]
	elseIns := prog.Instrs[elseID]

	// if cond then x else x -> x (when cond is pure)
	if samePureOperand(thenIns, elseIns, mutableSyms) && isPureExpr(prog, condIns, fnEnv, userSyms, mutableSyms) {
		return thenIns, true
	}

	// Simplify boolean branches (including desugared short-circuit && and ||):
	// `if cond then true else false` -> `cond`, `if cond then false else true` -> `not cond`,
	// `if c then true else (not c)` -> `true`, `if c then (not c) else false` -> `false`,
	// `if c then c else false` -> `c`, `if c then true else c` -> `c` (when c is pure).
	if isKnownBoolExpr(condIns) {
		if isBoolConstVal(thenIns, true) && isBoolConstVal(elseIns, false) {
			return condIns, true
		}
		if isBoolConstVal(thenIns, false) && isBoolConstVal(elseIns, true) {
			return IRInstr{Kind: IRPrim, SubOp: PrimNot, Arg0: ins.Arg0, Arg1: uint32(NoInstr)}, true
		}
		if isPureExpr(prog, condIns, fnEnv, userSyms, mutableSyms) {
			if isBoolConstVal(thenIns, true) {
				if isNegationOf(prog, elseIns, condIns, mutableSyms) || isNegationOf(prog, condIns, elseIns, mutableSyms) {
					return boolConstInstr(true), true
				}
				if samePureExpr(prog, condIns, elseIns, mutableSyms) {
					return condIns, true
				}
			}
			if isBoolConstVal(elseIns, false) {
				if isNegationOf(prog, thenIns, condIns, mutableSyms) || isNegationOf(prog, condIns, thenIns, mutableSyms) {
					return boolConstInstr(false), true
				}
				if samePureExpr(prog, condIns, thenIns, mutableSyms) {
					return condIns, true
				}
			}
		}
	}

	// if not c then t else f -> if c then f else t
	if condIns.Kind == IRPrim && condIns.SubOp == PrimNot && int(condIns.Arg0) < len(prog.Instrs) {
		swappedStart, swappedCount := prog.AddSwitchCases([]SwitchCase{{Tag: caseTag, Target: auxID}})
		return IRInstr{
			Kind: IRSwitch,
			Arg0: condIns.Arg0,
			Arg1: swappedStart,
			Aux:  uint32(targetID),
			Data: uint64(swappedCount),
		}, true
	}

	return IRInstr{}, false
}

func tryFoldSwitch(prog *Program, ins IRInstr, fnEnv, allocEnv map[token.StringID]IRInstr, userSyms, nonFlatSyms, mutableSyms map[token.StringID]bool) (InstrID, bool) {
	if int(ins.Arg0) >= len(prog.Instrs) {
		return NoInstr, false
	}
	scrut := prog.Instrs[ins.Arg0]
	var tag uint32
	hasTag := false
	if scrut.Kind == IRConst && scrut.SubOp == ConstBool {
		tag = uint32(scrut.Data)
		hasTag = true
	} else if scrut.Kind == IRConst && scrut.SubOp == ConstInt {
		v := int64(scrut.Data)
		if v < 0 || v > math.MaxUint32 {
			if ins.Aux != uint32(NoInstr) {
				return InstrID(ins.Aux), true
			}
			return NoInstr, false
		}
		tag = uint32(v)
		hasTag = true
	} else if scrut.Kind == IRLoad && scrut.SubOp == LoadADTTag {
		if adtIns, ok := resolveKnownAlloc(prog, InstrID(scrut.Arg0), fnEnv, allocEnv, userSyms, nonFlatSyms, mutableSyms); ok && adtIns.SubOp == AllocADT {
			tag = uint32(adtIns.Data)
			hasTag = true
		}
	}
	if !hasTag {
		return NoInstr, false
	}

	count := uint32(ins.Data)
	for i := uint32(0); i < count; i++ {
		idx := ins.Arg1 + i*2
		if int(idx+1) < len(prog.Extra) {
			caseTag := prog.Extra[idx]
			target := InstrID(prog.Extra[idx+1])
			if caseTag == tag {
				return target, true
			}
		}
	}
	if ins.Aux != uint32(NoInstr) {
		return InstrID(ins.Aux), true
	}
	return NoInstr, false
}

func boolConstInstr(v bool) IRInstr {
	var d uint64
	if v {
		d = 1
	}
	return IRInstr{Kind: IRConst, SubOp: ConstBool, Data: d}
}
