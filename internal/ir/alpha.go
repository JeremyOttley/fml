package ir

import (
	"fml/internal/token"
	"strconv"
)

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
