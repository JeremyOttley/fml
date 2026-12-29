package ir

import (
	"fml/internal/token"
	"strings"
)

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
