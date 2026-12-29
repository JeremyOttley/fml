package ir

import (
	"fml/internal/token"
	"math"
)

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
