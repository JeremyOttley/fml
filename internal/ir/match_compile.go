package ir

import (
	"fmt"
	"math"

	"fml/internal/ast"
	"fml/internal/token"
	"fml/internal/types"
)

// emitMatchFailure emits an IR sequence that raises MatchFailureException.
func (l *Lowerer) emitMatchFailure(tokIdx uint32) InstrID {
	msg := "incomplete pattern match"
	if l.AST != nil && int(tokIdx) < len(l.AST.Tokens) {
		tk := l.AST.Tokens[tokIdx]
		if tk.Line > 0 {
			msg = fmt.Sprintf("incomplete pattern match at line %d, col %d", tk.Line, tk.Col)
		}
	}
	msgConst := l.Prog.Emit(IRInstr{
		Kind:  IRConst,
		SubOp: ConstString,
		Data:  uint64(l.AST.Strings.InternString(msg)),
	})
	exnVal := l.Prog.Emit(IRInstr{
		Kind:  IRAlloc,
		SubOp: AllocADT,
		Arg0:  uint32(msgConst),
		Data:  uint64(l.AST.Strings.InternString("MatchFailureException")),
	})
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimRaise,
		Arg0:  uint32(exnVal),
	})
}

// compileMatch compiles a KindMatch AST node into an IRSwitch decision tree.
// It groups compatible arms (including guarded and nested-pattern arms) by outer
// constructor/literal/list tag into a flat switch table, memoizes fallback DAGs
// to prevent O(2^k) duplication, and caches active-pattern results and list spines.
func (l *Lowerer) compileMatch(n ast.Node, tailPos bool) InstrID {
	prevSeq := l.inSeqGen
	prevBuilder := l.activeCompBuilder
	l.inSeqGen = false
	l.activeCompBuilder = token.NoString
	scrutInstr := l.lowerNode(ast.NodeID(n.Left), false)
	l.inSeqGen = prevSeq
	l.activeCompBuilder = prevBuilder
	scrutSym := l.freshTemp("scrut")
	bindScrut := l.Prog.Emit(IRInstr{
		Kind: IRLet,
		Arg0: uint32(scrutInstr),
		Arg1: uint32(NoInstr),
		Data: uint64(scrutSym),
	})
	scrutVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(scrutSym)})

	armsBlock := l.AST.Get(ast.NodeID(n.Right))
	arms := l.AST.ExtraSlice(armsBlock.Left, armsBlock.Right)

	// Check if matching via a total Active Pattern
	var activeFnSym token.StringID
	for _, armID := range arms {
		arm := l.AST.Get(ast.NodeID(armID))
		pat := l.AST.Get(ast.NodeID(arm.Left))
		for pat.Kind == ast.KindPatAs {
			pat = l.AST.Get(ast.NodeID(pat.Left))
		}
		if pat.Kind == ast.KindPatDU {
			tagID := token.StringID(pat.Data)
			if fnSym, ok := l.ActivePatFns[tagID]; ok && l.ActivePatParamArity[tagID] == 0 && pat.Right == 0 {
				activeFnSym = fnSym
				break
			}
		}
	}

	dispatchVal := scrutVar
	var seq []InstrID
	seq = append(seq, bindScrut)
	if activeFnSym != token.NoString {
		fnVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(activeFnSym)})
		apCall := l.Prog.Emit(IRInstr{
			Kind: IRApp,
			Arg0: uint32(fnVar),
			Arg1: uint32(scrutVar),
		})
		apSym := l.freshTemp("ap_res")
		bindAP := l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(apCall),
			Arg1: uint32(NoInstr),
			Data: uint64(apSym),
		})
		seq = append(seq, bindAP)
		dispatchVal = l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(apSym)})
	}

	treeID := l.buildDecisionTree(arms, scrutVar, dispatchVal, tailPos, n.TokenIdx)
	seq = append(seq, treeID)
	start, count := l.Prog.AddExtra(seq)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSeqBlock,
		Arg0:  start,
		Arg1:  count,
	})
}

func (l *Lowerer) buildDecisionTree(arms []uint32, scrutVar, dispatchVal InstrID, tailPos bool, tokIdx uint32) InstrID {
	return l.buildDecisionTreeWithFallback(arms, scrutVar, dispatchVal, tailPos, NoInstr, tokIdx)
}

func (l *Lowerer) buildDecisionTreeWithFallback(arms []uint32, scrutVar, dispatchVal InstrID, tailPos bool, defaultFallback InstrID, tokIdx uint32) InstrID {
	if len(arms) == 0 {
		if defaultFallback != NoInstr {
			return defaultFallback
		}
		return l.emitMatchFailure(tokIdx)
	}

	// Group consecutive tag-compatible arms (including guarded and nested-pattern arms)
	// into per-tag buckets up to the first catch-all or incompatible arm.
	var tagOrder []uint32
	var tagBuckets map[uint32][]uint32
	isADTSwitch := false
	isListSwitch := false
	idx := 0

	for idx < len(arms) {
		arm := *l.AST.Get(ast.NodeID(arms[idx]))
		pat := *l.AST.Get(ast.NodeID(arm.Left))
		for pat.Kind == ast.KindPatAs {
			pat = *l.AST.Get(ast.NodeID(pat.Left))
		}
		if pat.Kind == ast.KindPatWildcard || pat.Kind == ast.KindPatVar ||
			pat.Kind == ast.KindPatTuple || pat.Kind == ast.KindPatRecord ||
			pat.Kind == ast.KindPatAnd || pat.Kind == ast.KindPatTypeTest {
			break
		}

		tag, adtMode, listMode, ok := l.extractOuterSwitchTag(pat)
		if !ok || (len(tagOrder) > 0 && (adtMode != isADTSwitch || listMode != isListSwitch)) {
			break
		}
		if len(tagOrder) == 0 {
			isADTSwitch = adtMode
			isListSwitch = listMode
		}
		if tagBuckets == nil {
			tagBuckets = make(map[uint32][]uint32, 4)
		}
		if _, exists := tagBuckets[tag]; !exists {
			tagOrder = append(tagOrder, tag)
		}
		tagBuckets[tag] = append(tagBuckets[tag], arms[idx])
		idx++
	}

	var postFallback InstrID
	if idx < len(arms) {
		if len(tagOrder) == 0 {
			return l.compileRemainingArmWithFallback(arms, idx, scrutVar, dispatchVal, tailPos, defaultFallback, tokIdx)
		}
		postFallback = l.buildDecisionTreeWithFallback(arms[idx:], scrutVar, dispatchVal, tailPos, defaultFallback, tokIdx)
	} else if defaultFallback != NoInstr {
		postFallback = defaultFallback
	} else {
		postFallback = l.emitMatchFailure(tokIdx)
	}

	if len(tagOrder) == 0 {
		return postFallback
	}

	switchCases := make([]SwitchCase, 0, len(tagOrder))
	for _, tag := range tagOrder {
		bucket := tagBuckets[tag]
		target := l.compileTagBucket(bucket, 0, isADTSwitch, isListSwitch, scrutVar, dispatchVal, tailPos, postFallback)
		switchCases = append(switchCases, SwitchCase{Tag: tag, Target: target})
	}

	switchScrut := dispatchVal
	if isADTSwitch {
		switchScrut = l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadADTTag,
			Arg0:  uint32(dispatchVal),
		})
	} else if isListSwitch {
		switchScrut = l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadListIsEmpty,
			Arg0:  uint32(dispatchVal),
		})
	}

	start, count := l.Prog.AddSwitchCases(switchCases)
	return l.Prog.Emit(IRInstr{
		Kind: IRSwitch,
		Arg0: uint32(switchScrut),
		Arg1: start,
		Aux:  uint32(postFallback),
		Data: uint64(count),
	})
}

// compileTagBucket compiles arms sharing an already-matched outer switch tag.
func (l *Lowerer) compileTagBucket(bucket []uint32, idx int, isADT, isList bool, scrutVar, dispatchVal InstrID, tailPos bool, postFallback InstrID) InstrID {
	arm := *l.AST.Get(ast.NodeID(bucket[idx]))
	patID := ast.NodeID(arm.Left)

	cachedFB := NoInstr
	nextFallback := func() InstrID {
		if cachedFB != NoInstr {
			return cachedFB
		}
		if idx+1 < len(bucket) {
			cachedFB = l.compileTagBucket(bucket, idx+1, isADT, isList, scrutVar, dispatchVal, tailPos, postFallback)
		} else {
			cachedFB = postFallback
		}
		return cachedFB
	}

	var partialCache map[ast.NodeID]InstrID
	condInstr := l.emitInnerPatternCondition(patID, isADT, isList, scrutVar, dispatchVal, &partialCache)

	var bodyWithGuard InstrID
	if arm.Data != 0 {
		intMark := len(l.intTrail)
		bindings := l.emitPatternBindingsWithCache(patID, scrutVar, dispatchVal, partialCache)
		guardNode := l.AST.Get(ast.NodeID(arm.Data))
		prevSeq := l.inSeqGen
		prevBuilder := l.activeCompBuilder
		l.inSeqGen = false
		l.activeCompBuilder = token.NoString
		guardExpr := l.lowerNode(ast.NodeID(guardNode.Left), false)
		l.inSeqGen = prevSeq
		l.activeCompBuilder = prevBuilder
		var bodyExpr InstrID
		if l.inSeqGen {
			bodyExpr = l.lowerSeqNode(ast.NodeID(arm.Right))
		} else if l.activeCompBuilder != token.NoString {
			bodyExpr = l.lowerCompBranch(l.activeCompBuilder, ast.NodeID(arm.Right), tailPos)
		} else {
			bodyExpr = l.lowerNode(ast.NodeID(arm.Right), tailPos)
		}
		l.unwindIntSyms(intMark)
		fb := nextFallback()
		start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: bodyExpr}})
		guardSwitch := l.Prog.Emit(IRInstr{
			Kind: IRSwitch,
			Arg0: uint32(guardExpr),
			Arg1: start,
			Aux:  uint32(fb),
			Data: uint64(count),
		})
		if len(bindings) > 0 {
			seq := append(bindings, guardSwitch)
			s, c := l.Prog.AddExtra(seq)
			bodyWithGuard = l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s, Arg1: c})
		} else {
			bodyWithGuard = guardSwitch
		}
	} else {
		bodyWithGuard = l.compileArmBodyWithCache(arm, scrutVar, dispatchVal, tailPos, partialCache)
	}

	if condInstr == NoInstr {
		return bodyWithGuard
	}
	fb := nextFallback()
	start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: bodyWithGuard}})
	return l.Prog.Emit(IRInstr{
		Kind: IRSwitch,
		Arg0: uint32(condInstr),
		Arg1: start,
		Aux:  uint32(fb),
		Data: uint64(count),
	})
}

func (l *Lowerer) compileRemainingArmWithFallback(arms []uint32, idx int, scrutVar, dispatchVal InstrID, tailPos bool, defaultFallback InstrID, tokIdx uint32) InstrID {
	arm := *l.AST.Get(ast.NodeID(arms[idx]))
	patID := ast.NodeID(arm.Left)

	// Memoize fallback so guarded arms with pattern conditions share one fallback DAG node (O(k), never O(2^k)).
	cachedFB := NoInstr
	nextFallback := func() InstrID {
		if cachedFB != NoInstr {
			return cachedFB
		}
		if idx+1 < len(arms) {
			cachedFB = l.buildDecisionTreeWithFallback(arms[idx+1:], scrutVar, dispatchVal, tailPos, defaultFallback, tokIdx)
		} else if defaultFallback != NoInstr {
			cachedFB = defaultFallback
		} else {
			cachedFB = l.emitMatchFailure(tokIdx)
		}
		return cachedFB
	}

	var partialCache map[ast.NodeID]InstrID
	var preBindings []InstrID
	condInstr := l.emitPatternConditionWithCache(patID, dispatchVal, &preBindings, &partialCache, true)

	var bodyWithGuard InstrID
	if arm.Data != 0 {
		intMark := len(l.intTrail)
		bindings := l.emitPatternBindingsWithCache(patID, scrutVar, dispatchVal, partialCache)
		guardNode := l.AST.Get(ast.NodeID(arm.Data))
		prevSeq := l.inSeqGen
		prevBuilder := l.activeCompBuilder
		l.inSeqGen = false
		l.activeCompBuilder = token.NoString
		guardExpr := l.lowerNode(ast.NodeID(guardNode.Left), false)
		l.inSeqGen = prevSeq
		l.activeCompBuilder = prevBuilder
		var bodyExpr InstrID
		if l.inSeqGen {
			bodyExpr = l.lowerSeqNode(ast.NodeID(arm.Right))
		} else if l.activeCompBuilder != token.NoString {
			bodyExpr = l.lowerCompBranch(l.activeCompBuilder, ast.NodeID(arm.Right), tailPos)
		} else {
			bodyExpr = l.lowerNode(ast.NodeID(arm.Right), tailPos)
		}
		l.unwindIntSyms(intMark)
		fb := nextFallback()
		start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: bodyExpr}})
		guardSwitch := l.Prog.Emit(IRInstr{
			Kind: IRSwitch,
			Arg0: uint32(guardExpr),
			Arg1: start,
			Aux:  uint32(fb),
			Data: uint64(count),
		})
		if len(bindings) > 0 {
			seq := append(bindings, guardSwitch)
			s, c := l.Prog.AddExtra(seq)
			bodyWithGuard = l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s, Arg1: c})
		} else {
			bodyWithGuard = guardSwitch
		}
	} else {
		bodyWithGuard = l.compileArmBodyWithCache(arm, scrutVar, dispatchVal, tailPos, partialCache)
	}

	var res InstrID
	if condInstr == NoInstr {
		res = bodyWithGuard
	} else {
		fb := nextFallback()
		start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: bodyWithGuard}})
		res = l.Prog.Emit(IRInstr{
			Kind: IRSwitch,
			Arg0: uint32(condInstr),
			Arg1: start,
			Aux:  uint32(fb),
			Data: uint64(count),
		})
	}
	if len(preBindings) > 0 {
		preBindings = append(preBindings, res)
		s, c := l.Prog.AddExtra(preBindings)
		return l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s, Arg1: c})
	}
	return res
}

func (l *Lowerer) compileArmBodyWithCache(arm ast.Node, scrutVar, dispatchVal InstrID, tailPos bool, partialCache map[ast.NodeID]InstrID) InstrID {
	intMark := len(l.intTrail)
	bindings := l.emitPatternBindingsWithCache(ast.NodeID(arm.Left), scrutVar, dispatchVal, partialCache)
	var bodyID InstrID
	if l.inSeqGen {
		bodyID = l.lowerSeqNode(ast.NodeID(arm.Right))
	} else if l.activeCompBuilder != token.NoString {
		bodyID = l.lowerCompBranch(l.activeCompBuilder, ast.NodeID(arm.Right), tailPos)
	} else {
		bodyID = l.lowerNode(ast.NodeID(arm.Right), tailPos)
	}
	l.unwindIntSyms(intMark)
	if len(bindings) == 0 {
		return bodyID
	}
	bindings = append(bindings, bodyID)
	start, count := l.Prog.AddExtra(bindings)
	return l.Prog.Emit(IRInstr{
		Kind:  IRPrim,
		SubOp: PrimSeqBlock,
		Arg0:  start,
		Arg1:  count,
	})
}

// extractOuterSwitchTag extracts the outer constructor/literal/list switch tag even when
// the arm has a `when` guard or nested sub-patterns, allowing consolidated IRSwitch dispatch.
func (l *Lowerer) extractOuterSwitchTag(pat ast.Node) (tag uint32, isADT bool, isList bool, ok bool) {
	for pat.Kind == ast.KindPatAs {
		pat = *l.AST.Get(ast.NodeID(pat.Left))
	}
	switch pat.Kind {
	case ast.KindPatDU:
		tagID := token.StringID(pat.Data)
		if _, isPartial := l.PartialActivePats[tagID]; isPartial {
			return 0, false, false, false
		}
		if l.ActivePatParamArity[tagID] > 0 || pat.Right != 0 {
			return 0, false, false, false
		}
		return uint32(pat.Data), true, false, true
	case ast.KindPatConst:
		if pat.Left != 0 {
			lit := l.AST.Get(ast.NodeID(pat.Left))
			if lit.Kind == ast.KindInt {
				v := int64(lit.Data)
				if v >= 0 && v <= math.MaxUint32 {
					return uint32(v), false, false, true
				}
				return 0, false, false, false
			}
			if lit.Kind == ast.KindBool || lit.Kind == ast.KindString {
				return uint32(lit.Data), false, false, true
			}
		}
		return 0, false, false, false
	case ast.KindPatList:
		if pat.Right == 0 {
			// Empty list `[]` has IsEmpty == 1
			return 1, false, true, true
		}
		// Non-empty fixed-length list `[a; b; ...]` has IsEmpty == 0
		return 0, false, true, true
	case ast.KindPatCons:
		// Non-empty list `h :: t` has IsEmpty == 0
		return 0, false, true, true
	default:
		return 0, false, false, false
	}
}

// emitInnerPatternCondition emits only the sub-pattern checks remaining after the
// outer switch tag/IsEmpty dispatch has already succeeded.
func (l *Lowerer) emitInnerPatternCondition(patID ast.NodeID, isADT, isList bool, scrutVar, dispatchVal InstrID, partialCache *map[ast.NodeID]InstrID) InstrID {
	for patID != ast.NoNode && l.AST.Get(patID).Kind == ast.KindPatAs {
		patID = ast.NodeID(l.AST.Get(patID).Left)
	}
	if patID == ast.NoNode {
		return NoInstr
	}
	pat := *l.AST.Get(patID)
	switch pat.Kind {
	case ast.KindPatDU:
		if pat.Left == 0 {
			return NoInstr
		}
		var payload InstrID
		if _, isActive := l.ActivePatFns[token.StringID(pat.Data)]; isActive {
			payload = l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadADTPayload,
				Arg0:  uint32(dispatchVal),
				Arg1:  uint32(scrutVar),
				Data:  pat.Data,
			})
		} else {
			payload = l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadADTPayload,
				Arg0:  uint32(scrutVar),
				Data:  pat.Data,
			})
		}
		return l.emitPatternConditionWithCache(ast.NodeID(pat.Left), payload, nil, partialCache, false)
	case ast.KindPatConst:
		return NoInstr
	case ast.KindPatList:
		if pat.Right == 0 {
			return NoInstr
		}
		return l.emitListPatternCondition(pat, scrutVar, partialCache, true)
	case ast.KindPatCons:
		var cond InstrID = NoInstr
		leftPat := *l.AST.Get(ast.NodeID(pat.Left))
		if leftPat.Kind != ast.KindPatWildcard && leftPat.Kind != ast.KindPatVar {
			headLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadListHead,
				Arg0:  uint32(scrutVar),
			})
			cond = l.combineConditions(cond, l.emitPatternConditionWithCache(ast.NodeID(pat.Left), headLoad, nil, partialCache, false))
		}
		rightPat := *l.AST.Get(ast.NodeID(pat.Right))
		if rightPat.Kind != ast.KindPatWildcard && rightPat.Kind != ast.KindPatVar {
			tailLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadListTail,
				Arg0:  uint32(scrutVar),
			})
			cond = l.combineConditions(cond, l.emitPatternConditionWithCache(ast.NodeID(pat.Right), tailLoad, nil, partialCache, false))
		}
		return cond
	default:
		return l.emitPatternConditionWithCache(patID, dispatchVal, nil, partialCache, false)
	}
}

func (l *Lowerer) emitPatternCondition(patID ast.NodeID, scrutVar InstrID) InstrID {
	return l.emitPatternConditionWithCache(patID, scrutVar, nil, nil, false)
}

func (l *Lowerer) emitPatternConditionWithCache(patID ast.NodeID, scrutVar InstrID, preBindings *[]InstrID, partialCache *map[ast.NodeID]InstrID, allowPreBind bool) InstrID {
	if patID == ast.NoNode {
		return NoInstr
	}
	pat := *l.AST.Get(patID)
	switch pat.Kind {
	case ast.KindPatWildcard, ast.KindPatVar:
		return NoInstr

	case ast.KindPatAs:
		return l.emitPatternConditionWithCache(ast.NodeID(pat.Left), scrutVar, preBindings, partialCache, allowPreBind)

	case ast.KindPatAnd:
		c1 := l.emitPatternConditionWithCache(ast.NodeID(pat.Left), scrutVar, preBindings, partialCache, allowPreBind)
		c2 := l.emitPatternConditionWithCache(ast.NodeID(pat.Right), scrutVar, preBindings, partialCache, false)
		return l.combineConditions(c1, c2)

	case ast.KindPatTypeTest:
		kind, known := l.Types.GetTypeTestKind(patID)
		if !known {
			typeName := l.AST.Strings.String(token.StringID(pat.Data))
			switch typeName {
			case "exn", "Exception", "System.Exception":
				kind = types.TypeTestAnyExn
			case "unit", "bool", "int", "float", "string":
				kind = types.TypeTestStatic
			default:
				kind = types.TypeTestExnTag
			}
		}
		switch kind {
		case types.TypeTestStatic:
			return NoInstr
		case types.TypeTestAnyExn:
			tagLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadADTTag,
				Arg0:  uint32(scrutVar),
			})
			zero := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
			return l.Prog.Emit(IRInstr{
				Kind:  IRPrim,
				SubOp: PrimNeq,
				Arg0:  uint32(tagLoad),
				Arg1:  uint32(zero),
			})
		default:
			tagLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadADTTag,
				Arg0:  uint32(scrutVar),
			})
			expectedTag := l.Prog.Emit(IRInstr{
				Kind:  IRConst,
				SubOp: ConstInt,
				Data:  pat.Data,
			})
			return l.Prog.Emit(IRInstr{
				Kind:  IRPrim,
				SubOp: PrimEq,
				Arg0:  uint32(tagLoad),
				Arg1:  uint32(expectedTag),
			})
		}

	case ast.KindPatConst:
		if pat.Left != 0 {
			litID := l.lowerNode(ast.NodeID(pat.Left), false)
			return l.Prog.Emit(IRInstr{
				Kind:  IRPrim,
				SubOp: PrimEq,
				Arg0:  uint32(scrutVar),
				Arg1:  uint32(litID),
			})
		}
		return NoInstr

	case ast.KindPatDU:
		tagID := token.StringID(pat.Data)
		if pFnSym, isPartial := l.PartialActivePats[tagID]; isPartial {
			argNodes, payPat := l.splitActivePatArgs(pat)
			call := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(pFnSym)})
			for _, argID := range argNodes {
				argInstr := l.lowerPatArgExpr(argID)
				call = l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(call), Arg1: uint32(argInstr)})
			}
			appCall := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(call), Arg1: uint32(scrutVar)})
			apSym := l.freshTemp("pap_res")
			bindAP := l.Prog.Emit(IRInstr{
				Kind: IRLet,
				Arg0: uint32(appCall),
				Arg1: uint32(NoInstr),
				Data: uint64(apSym),
			})
			apVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(apSym)})
			if partialCache != nil {
				if *partialCache == nil {
					*partialCache = make(map[ast.NodeID]InstrID, 2)
				}
				(*partialCache)[patID] = apVar
			}
			tagLoad := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadADTTag, Arg0: uint32(apVar)})
			someTag := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(l.AST.Strings.InternString("Some"))})
			tagEq := l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(tagLoad), Arg1: uint32(someTag)})
			cond := tagEq
			if payPat != ast.NoNode {
				payload := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadADTPayload, Arg0: uint32(apVar)})
				subCond := l.emitPatternConditionWithCache(payPat, payload, nil, partialCache, false)
				cond = l.combineConditions(tagEq, subCond)
			}
			if allowPreBind && preBindings != nil {
				*preBindings = append(*preBindings, bindAP)
				return cond
			}
			s, c := l.Prog.AddExtra([]InstrID{bindAP, cond})
			return l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s, Arg1: c})
		}
		if aFnSym, isActive := l.ActivePatFns[tagID]; isActive && (l.ActivePatParamArity[tagID] > 0 || pat.Right != 0) {
			argNodes, payPat := l.splitActivePatArgs(pat)
			call := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(aFnSym)})
			for _, argID := range argNodes {
				argInstr := l.lowerPatArgExpr(argID)
				call = l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(call), Arg1: uint32(argInstr)})
			}
			appCall := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(call), Arg1: uint32(scrutVar)})
			apSym := l.freshTemp("ap_res")
			bindAP := l.Prog.Emit(IRInstr{
				Kind: IRLet,
				Arg0: uint32(appCall),
				Arg1: uint32(NoInstr),
				Data: uint64(apSym),
			})
			apVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(apSym)})
			if partialCache != nil {
				if *partialCache == nil {
					*partialCache = make(map[ast.NodeID]InstrID, 2)
				}
				(*partialCache)[patID] = apVar
			}
			tagLoad := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadADTTag, Arg0: uint32(apVar)})
			expectedTag := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: pat.Data})
			tagEq := l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(tagLoad), Arg1: uint32(expectedTag)})
			cond := tagEq
			if payPat != ast.NoNode {
				payload := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadADTPayload, Arg0: uint32(apVar)})
				subCond := l.emitPatternConditionWithCache(payPat, payload, nil, partialCache, false)
				cond = l.combineConditions(tagEq, subCond)
			}
			if allowPreBind && preBindings != nil {
				*preBindings = append(*preBindings, bindAP)
				return cond
			}
			s, c := l.Prog.AddExtra([]InstrID{bindAP, cond})
			return l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s, Arg1: c})
		}
		tagLoad := l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadADTTag,
			Arg0:  uint32(scrutVar),
		})
		expectedTag := l.Prog.Emit(IRInstr{
			Kind:  IRConst,
			SubOp: ConstInt,
			Data:  pat.Data,
		})
		tagEq := l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimEq,
			Arg0:  uint32(tagLoad),
			Arg1:  uint32(expectedTag),
		})
		if pat.Left == 0 {
			return tagEq
		}
		payload := l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadADTPayload,
			Arg0:  uint32(scrutVar),
		})
		subCond := l.emitPatternConditionWithCache(ast.NodeID(pat.Left), payload, nil, partialCache, false)
		return l.combineConditions(tagEq, subCond)

	case ast.KindPatTuple:
		subs := l.AST.ExtraSlice(pat.Left, pat.Right)
		var cond InstrID = NoInstr
		for i, sub := range subs {
			elemLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadTupleElem,
				Arg0:  uint32(scrutVar),
				Arg1:  uint32(i),
			})
			subCond := l.emitPatternConditionWithCache(ast.NodeID(sub), elemLoad, nil, partialCache, false)
			cond = l.combineConditions(cond, subCond)
		}
		return cond

	case ast.KindPatCons:
		isEmpty := l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadListIsEmpty,
			Arg0:  uint32(scrutVar),
		})
		zero := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
		nonEmpty := l.Prog.Emit(IRInstr{
			Kind:  IRPrim,
			SubOp: PrimEq,
			Arg0:  uint32(isEmpty),
			Arg1:  uint32(zero),
		})
		cond := nonEmpty
		leftPat := *l.AST.Get(ast.NodeID(pat.Left))
		if leftPat.Kind != ast.KindPatWildcard && leftPat.Kind != ast.KindPatVar {
			headLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadListHead,
				Arg0:  uint32(scrutVar),
			})
			cond = l.combineConditions(cond, l.emitPatternConditionWithCache(ast.NodeID(pat.Left), headLoad, nil, partialCache, false))
		}
		rightPat := *l.AST.Get(ast.NodeID(pat.Right))
		if rightPat.Kind != ast.KindPatWildcard && rightPat.Kind != ast.KindPatVar {
			tailLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadListTail,
				Arg0:  uint32(scrutVar),
			})
			cond = l.combineConditions(cond, l.emitPatternConditionWithCache(ast.NodeID(pat.Right), tailLoad, nil, partialCache, false))
		}
		return cond

	case ast.KindPatList:
		return l.emitListPatternCondition(pat, scrutVar, partialCache, false)

	case ast.KindPatArray:
		subs := l.AST.ExtraSlice(pat.Left, pat.Right)
		lenFn := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(l.AST.Strings.InternString("Array.length"))})
		lenCall := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(lenFn), Arg1: uint32(scrutVar)})
		wantLen := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(len(subs))})
		cond := l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(lenCall), Arg1: uint32(wantLen)})
		getSym := l.AST.Strings.InternString("Array.get")
		for i, sub := range subs {
			subID := ast.NodeID(sub)
			subPat := *l.AST.Get(subID)
			if subPat.Kind == ast.KindPatWildcard || subPat.Kind == ast.KindPatVar {
				continue
			}
			getFn := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(getSym)})
			appArr := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(getFn), Arg1: uint32(scrutVar)})
			idxConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(i)})
			elemLoad := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(appArr), Arg1: uint32(idxConst)})
			subCond := l.emitPatternConditionWithCache(subID, elemLoad, nil, partialCache, false)
			cond = l.combineConditions(cond, subCond)
		}
		return cond

	case ast.KindPatRecord:
		fields := l.AST.ExtraSlice(pat.Left, pat.Right)
		var cond InstrID = NoInstr
		for _, fID := range fields {
			fn := l.AST.Get(ast.NodeID(fID))
			fLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadRecordField,
				Arg0:  uint32(scrutVar),
				Data:  fn.Data,
			})
			subCond := l.emitPatternConditionWithCache(ast.NodeID(fn.Left), fLoad, nil, partialCache, false)
			cond = l.combineConditions(cond, subCond)
		}
		return cond

	default:
		return NoInstr
	}
}

// emitListPatternCondition checks a fixed-length list pattern `[p0; p1; ...; p_{L-1}]`
// in O(L) tail operations by binding each intermediate tail_i into an IRLet temp inside
// the short-circuiting switch chain.
func (l *Lowerer) emitListPatternCondition(pat ast.Node, scrutVar InstrID, partialCache *map[ast.NodeID]InstrID, firstNonEmptyKnown bool) InstrID {
	subs := l.AST.ExtraSlice(pat.Left, pat.Right)
	if len(subs) == 0 {
		one := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
		endEmpty := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadListIsEmpty, Arg0: uint32(scrutVar)})
		return l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(endEmpty), Arg1: uint32(one)})
	}

	var buildStep func(idx int, curr InstrID, nonEmptyKnown bool) InstrID
	buildStep = func(idx int, curr InstrID, nonEmptyKnown bool) InstrID {
		if idx == len(subs) {
			one := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 1})
			endEmpty := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadListIsEmpty, Arg0: uint32(curr)})
			return l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(endEmpty), Arg1: uint32(one)})
		}

		subID := ast.NodeID(subs[idx])
		subPat := *l.AST.Get(subID)
		var headCond InstrID = NoInstr
		if subPat.Kind != ast.KindPatWildcard && subPat.Kind != ast.KindPatVar {
			head := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadListHead, Arg0: uint32(curr)})
			headCond = l.emitPatternConditionWithCache(subID, head, nil, partialCache, false)
		}

		tailSym := l.freshTemp("list_tail")
		tailLoad := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadListTail, Arg0: uint32(curr)})
		bindTail := l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(tailLoad),
			Arg1: uint32(NoInstr),
			Data: uint64(tailSym),
		})
		tailVar := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(tailSym)})
		restCond := buildStep(idx+1, tailVar, false)
		s, c := l.Prog.AddExtra([]InstrID{bindTail, restCond})
		tailAndRest := l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimSeqBlock, Arg0: s, Arg1: c})

		afterNonEmpty := l.combineConditions(headCond, tailAndRest)
		if nonEmptyKnown {
			return afterNonEmpty
		}
		zero := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: 0})
		isEmpty := l.Prog.Emit(IRInstr{Kind: IRLoad, SubOp: LoadListIsEmpty, Arg0: uint32(curr)})
		nonEmpty := l.Prog.Emit(IRInstr{Kind: IRPrim, SubOp: PrimEq, Arg0: uint32(isEmpty), Arg1: uint32(zero)})
		return l.combineConditions(nonEmpty, afterNonEmpty)
	}

	return buildStep(0, scrutVar, firstNonEmptyKnown)
}

func (l *Lowerer) combineConditions(a, b InstrID) InstrID {
	if a == NoInstr {
		return b
	}
	if b == NoInstr {
		return a
	}
	// Short-circuiting logical AND via IRSwitch so nested LoadListHead / LoadADTPayload
	// conditions are never evaluated when an outer tag or non-empty check fails.
	falseConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstBool, Data: 0})
	start, count := l.Prog.AddSwitchCases([]SwitchCase{{Tag: 1, Target: b}})
	return l.Prog.Emit(IRInstr{
		Kind: IRSwitch,
		Arg0: uint32(a),
		Arg1: start,
		Aux:  uint32(falseConst),
		Data: uint64(count),
	})
}

func (l *Lowerer) emitPatternBindings(patID ast.NodeID, valInstr InstrID) []InstrID {
	return l.emitPatternBindingsWithFlags(patID, valInstr, valInstr, nil, 0)
}

func (l *Lowerer) emitPatternBindingsWithCache(patID ast.NodeID, valInstr, dispatchVal InstrID, partialCache map[ast.NodeID]InstrID) []InstrID {
	return l.emitPatternBindingsWithFlags(patID, valInstr, dispatchVal, partialCache, 0)
}

func (l *Lowerer) collectPatternVarSyms(patID ast.NodeID) []token.StringID {
	if patID == ast.NoNode {
		return nil
	}
	pat := *l.AST.Get(patID)
	switch pat.Kind {
	case ast.KindPatVar:
		sym := token.StringID(pat.Data)
		if sym != token.NoString {
			return []token.StringID{sym}
		}
		return nil
	case ast.KindPatAs:
		var out []token.StringID
		if sym := token.StringID(pat.Data); sym != token.NoString {
			out = append(out, sym)
		}
		return append(out, l.collectPatternVarSyms(ast.NodeID(pat.Left))...)
	case ast.KindPatAnd, ast.KindPatCons:
		out := l.collectPatternVarSyms(ast.NodeID(pat.Left))
		return append(out, l.collectPatternVarSyms(ast.NodeID(pat.Right))...)
	case ast.KindPatDU:
		tagID := token.StringID(pat.Data)
		if _, isPartial := l.PartialActivePats[tagID]; isPartial {
			_, payPat := l.splitActivePatArgs(pat)
			return l.collectPatternVarSyms(payPat)
		}
		if _, isActive := l.ActivePatFns[tagID]; isActive {
			_, payPat := l.splitActivePatArgs(pat)
			return l.collectPatternVarSyms(payPat)
		}
		if pat.Left != 0 {
			return l.collectPatternVarSyms(ast.NodeID(pat.Left))
		}
		return nil
	case ast.KindPatTuple, ast.KindPatList, ast.KindPatArray:
		subs := l.AST.ExtraSlice(pat.Left, pat.Right)
		var out []token.StringID
		for _, sub := range subs {
			out = append(out, l.collectPatternVarSyms(ast.NodeID(sub))...)
		}
		return out
	case ast.KindPatRecord:
		fields := l.AST.ExtraSlice(pat.Left, pat.Right)
		var out []token.StringID
		for _, fID := range fields {
			fn := l.AST.Get(ast.NodeID(fID))
			out = append(out, l.collectPatternVarSyms(ast.NodeID(fn.Left))...)
		}
		return out
	default:
		return nil
	}
}

func (l *Lowerer) emitPatternBindingsWithFlags(patID ast.NodeID, valInstr, dispatchVal InstrID, partialCache map[ast.NodeID]InstrID, bindFlags uint8) []InstrID {
	if patID == ast.NoNode {
		return nil
	}
	pat := *l.AST.Get(patID)
	switch pat.Kind {
	case ast.KindPatVar:
		l.pushIntSym(token.StringID(pat.Data), false)
		return []InstrID{
			l.Prog.Emit(IRInstr{
				Kind:  IRLet,
				Flags: bindFlags,
				Arg0:  uint32(valInstr),
				Arg1:  uint32(NoInstr),
				Data:  pat.Data,
			}),
		}
	case ast.KindPatAs:
		l.pushIntSym(token.StringID(pat.Data), false)
		aliasBind := l.Prog.Emit(IRInstr{
			Kind:  IRLet,
			Flags: bindFlags,
			Arg0:  uint32(valInstr),
			Arg1:  uint32(NoInstr),
			Data:  pat.Data,
		})
		aliasVar := l.Prog.Emit(IRInstr{
			Kind: IRVar,
			Data: pat.Data,
		})
		out := []InstrID{aliasBind}
		nextDispatch := aliasVar
		if dispatchVal != valInstr {
			nextDispatch = dispatchVal
		}
		out = append(out, l.emitPatternBindingsWithFlags(ast.NodeID(pat.Left), aliasVar, nextDispatch, partialCache, bindFlags)...)
		return out
	case ast.KindPatAnd:
		tmpSym := l.freshTemp("and_pat")
		tmpBind := l.Prog.Emit(IRInstr{
			Kind: IRLet,
			Arg0: uint32(valInstr),
			Arg1: uint32(NoInstr),
			Data: uint64(tmpSym),
		})
		tmpVar := l.Prog.Emit(IRInstr{
			Kind: IRVar,
			Data: uint64(tmpSym),
		})
		out := []InstrID{tmpBind}
		out = append(out, l.emitPatternBindingsWithFlags(ast.NodeID(pat.Left), tmpVar, tmpVar, partialCache, bindFlags)...)
		out = append(out, l.emitPatternBindingsWithFlags(ast.NodeID(pat.Right), tmpVar, tmpVar, partialCache, bindFlags)...)
		return out
	case ast.KindPatDU:
		tagID := token.StringID(pat.Data)
		if pFnSym, isPartial := l.PartialActivePats[tagID]; isPartial {
			argNodes, payPat := l.splitActivePatArgs(pat)
			if payPat == ast.NoNode {
				return nil
			}
			var appRes InstrID
			if cached, ok := partialCache[patID]; ok {
				appRes = cached
			} else {
				call := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(pFnSym)})
				for _, argID := range argNodes {
					argInstr := l.lowerPatArgExpr(argID)
					call = l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(call), Arg1: uint32(argInstr)})
				}
				appRes = l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(call), Arg1: uint32(valInstr)})
			}
			payload := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadADTPayload,
				Arg0:  uint32(appRes),
				Data:  uint64(l.AST.Strings.InternString("Some")),
			})
			return l.emitPatternBindingsWithFlags(payPat, payload, payload, partialCache, bindFlags)
		}
		if aFnSym, isActive := l.ActivePatFns[tagID]; isActive {
			argNodes, payPat := l.splitActivePatArgs(pat)
			if payPat == ast.NoNode {
				return nil
			}
			appRes := dispatchVal
			if cached, ok := partialCache[patID]; ok {
				appRes = cached
			} else if appRes == valInstr || len(argNodes) > 0 {
				call := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(aFnSym)})
				for _, argID := range argNodes {
					argInstr := l.lowerPatArgExpr(argID)
					call = l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(call), Arg1: uint32(argInstr)})
				}
				appRes = l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(call), Arg1: uint32(valInstr)})
			}
			payload := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadADTPayload,
				Arg0:  uint32(appRes),
				Arg1:  uint32(valInstr),
				Data:  pat.Data,
			})
			return l.emitPatternBindingsWithFlags(payPat, payload, payload, partialCache, bindFlags)
		}
		if pat.Left == 0 {
			return nil
		}
		payload := l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadADTPayload,
			Arg0:  uint32(valInstr),
			Data:  pat.Data,
		})
		return l.emitPatternBindingsWithFlags(ast.NodeID(pat.Left), payload, payload, partialCache, bindFlags)
	case ast.KindPatTuple:
		subs := l.AST.ExtraSlice(pat.Left, pat.Right)
		var out []InstrID
		for i, sub := range subs {
			elemLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadTupleElem,
				Arg0:  uint32(valInstr),
				Arg1:  uint32(i),
			})
			out = append(out, l.emitPatternBindingsWithFlags(ast.NodeID(sub), elemLoad, elemLoad, partialCache, bindFlags)...)
		}
		return out
	case ast.KindPatCons:
		headLoad := l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadListHead,
			Arg0:  uint32(valInstr),
		})
		tailLoad := l.Prog.Emit(IRInstr{
			Kind:  IRLoad,
			SubOp: LoadListTail,
			Arg0:  uint32(valInstr),
		})
		out := l.emitPatternBindingsWithFlags(ast.NodeID(pat.Left), headLoad, headLoad, partialCache, bindFlags)
		out = append(out, l.emitPatternBindingsWithFlags(ast.NodeID(pat.Right), tailLoad, tailLoad, partialCache, bindFlags)...)
		return out
	case ast.KindPatArray:
		subs := l.AST.ExtraSlice(pat.Left, pat.Right)
		getSym := l.AST.Strings.InternString("Array.get")
		var out []InstrID
		for i, sub := range subs {
			getFn := l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(getSym)})
			appArr := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(getFn), Arg1: uint32(valInstr)})
			idxConst := l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstInt, Data: uint64(i)})
			elemLoad := l.Prog.Emit(IRInstr{Kind: IRApp, Arg0: uint32(appArr), Arg1: uint32(idxConst)})
			out = append(out, l.emitPatternBindingsWithFlags(ast.NodeID(sub), elemLoad, elemLoad, partialCache, bindFlags)...)
		}
		return out
	case ast.KindPatList:
		subs := l.AST.ExtraSlice(pat.Left, pat.Right)
		curr := valInstr
		var out []InstrID
		for i, sub := range subs {
			headLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadListHead,
				Arg0:  uint32(curr),
			})
			out = append(out, l.emitPatternBindingsWithFlags(ast.NodeID(sub), headLoad, headLoad, partialCache, bindFlags)...)
			if i+1 < len(subs) {
				tailSym := l.freshTemp("list_tail")
				tailLoad := l.Prog.Emit(IRInstr{
					Kind:  IRLoad,
					SubOp: LoadListTail,
					Arg0:  uint32(curr),
				})
				out = append(out, l.Prog.Emit(IRInstr{
					Kind: IRLet,
					Arg0: uint32(tailLoad),
					Arg1: uint32(NoInstr),
					Data: uint64(tailSym),
				}))
				curr = l.Prog.Emit(IRInstr{Kind: IRVar, Data: uint64(tailSym)})
			}
		}
		return out
	case ast.KindPatRecord:
		fields := l.AST.ExtraSlice(pat.Left, pat.Right)
		var out []InstrID
		for _, fID := range fields {
			fn := l.AST.Get(ast.NodeID(fID))
			fLoad := l.Prog.Emit(IRInstr{
				Kind:  IRLoad,
				SubOp: LoadRecordField,
				Arg0:  uint32(valInstr),
				Data:  fn.Data,
			})
			out = append(out, l.emitPatternBindingsWithFlags(ast.NodeID(fn.Left), fLoad, fLoad, partialCache, bindFlags)...)
		}
		return out
	default:
		return nil
	}
}

func (l *Lowerer) splitActivePatArgs(pat ast.Node) ([]ast.NodeID, ast.NodeID) {
	paramArity := l.ActivePatParamArity[token.StringID(pat.Data)]
	if paramArity <= 0 && pat.Right == 0 {
		return nil, ast.NodeID(pat.Left)
	}
	var all []ast.NodeID
	if pat.Right != 0 {
		ab := l.AST.Get(ast.NodeID(pat.Right))
		for _, ch := range l.AST.ExtraSlice(ab.Left, ab.Right) {
			all = append(all, ast.NodeID(ch))
		}
	}
	if pat.Left != 0 {
		all = append(all, ast.NodeID(pat.Left))
	}
	nArgs := paramArity
	if nArgs > len(all) {
		nArgs = len(all)
	}
	var payPat ast.NodeID
	if len(all) > nArgs {
		payPat = all[nArgs]
	}
	return all[:nArgs], payPat
}

func (l *Lowerer) lowerPatArgExpr(argID ast.NodeID) InstrID {
	n := *l.AST.Get(argID)
	switch n.Kind {
	case ast.KindPatConst:
		if n.Left == 0 {
			return l.Prog.Emit(IRInstr{Kind: IRConst, SubOp: ConstUnit})
		}
		return l.lowerNode(ast.NodeID(n.Left), false)
	case ast.KindPatVar:
		return l.Prog.Emit(IRInstr{Kind: IRVar, Data: n.Data})
	case ast.KindPatTuple:
		subs := l.AST.ExtraSlice(n.Left, n.Right)
		elems := make([]InstrID, len(subs))
		for i, sub := range subs {
			elems[i] = l.lowerPatArgExpr(ast.NodeID(sub))
		}
		start, count := l.Prog.AddExtra(elems)
		return l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocTuple, Arg0: start, Arg1: count})
	case ast.KindPatList:
		subs := l.AST.ExtraSlice(n.Left, n.Right)
		elems := make([]InstrID, len(subs))
		for i, sub := range subs {
			elems[i] = l.lowerPatArgExpr(ast.NodeID(sub))
		}
		start, count := l.Prog.AddExtra(elems)
		return l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocList, Arg0: start, Arg1: count})
	case ast.KindPatArray:
		subs := l.AST.ExtraSlice(n.Left, n.Right)
		elems := make([]InstrID, len(subs))
		for i, sub := range subs {
			elems[i] = l.lowerPatArgExpr(ast.NodeID(sub))
		}
		start, count := l.Prog.AddExtra(elems)
		return l.Prog.Emit(IRInstr{Kind: IRAlloc, SubOp: AllocArray, Arg0: start, Arg1: count})
	default:
		return l.lowerNode(argID, false)
	}
}
