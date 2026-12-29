package ir

import "fml/internal/token"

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
