package codegen

import (
	"bytes"
	"fml/internal/ir"
	"fml/internal/token"
	"fmt"
	"sort"
	"strconv"
	"strings"
)

func unboxedIntExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil {
		return "", false
	}
	return nativeScalarExpr(prog, id, scalarInt, scalars, scalars.nativeFns, nil)
}

func unboxedFloatExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil {
		return "", false
	}
	return nativeScalarExpr(prog, id, scalarFloat, scalars, scalars.nativeFns, nil)
}

func unboxedBoolExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil {
		return "", false
	}
	return nativeScalarExpr(prog, id, scalarBool, scalars, scalars.nativeFns, nil)
}

func unboxedStringExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil {
		return "", false
	}
	return nativeScalarExpr(prog, id, scalarString, scalars, scalars.nativeFns, nil)
}

func primCmpOpString(subOp uint16) string {
	switch subOp {
	case ir.PrimEq:
		return "=="
	case ir.PrimNeq:
		return "!="
	case ir.PrimLt:
		return "<"
	case ir.PrimLe:
		return "<="
	case ir.PrimGt:
		return ">"
	case ir.PrimGe:
		return ">="
	default:
		return "=="
	}
}

func unboxedCompositeCallValueExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) || prog.Instrs[id].Kind != ir.IRApp {
		return "", false
	}
	sh := scalars.compInstr[id]
	if sh == nil {
		return "", false
	}
	callExpr, ok := nativeCompositeCallExpr(prog, id, sh, scalars, scalars.nativeFns, nil)
	if !ok {
		return "", false
	}
	tmpVars := make([]string, len(sh.components))
	for i := range sh.components {
		tmpVars[i] = fmt.Sprintf("c_%d", i)
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "func() runtime.Value {\n\t%s := %s\n", strings.Join(tmpVars, ", "), callExpr)
	switch sh.kind {
	case compTuple:
		boxed := make([]string, len(sh.components))
		for i, ck := range sh.components {
			boxed[i] = boxScalarExpr(ck, tmpVars[i])
		}
		fmt.Fprintf(&sb, "\treturn runtime.TupleVal{Elems: []runtime.Value{%s}}\n}()", strings.Join(boxed, ", "))
		return sb.String(), true

	case compRecord:
		immutable := true
		if scalars != nil && len(scalars.mutatedFields) > 0 {
			for _, fID := range sh.fieldIDs {
				if scalars.mutatedFields[fID] {
					immutable = false
					break
				}
			}
		}
		fmt.Fprintf(&sb, "\trec := runtime.NewRecordVal(%d, %v)\n", len(sh.fieldIDs), immutable)
		for i, fID := range sh.fieldIDs {
			fName := prog.Strings.String(fID)
			bExpr := boxScalarExpr(sh.components[i], tmpVars[i])
			fmt.Fprintf(&sb, "\trec.Fields = append(rec.Fields, runtime.RecordField{ID: token.StringID(%d), Name: %q, Val: %s})\n", fID, fName, bExpr)
		}
		sb.WriteString("\treturn rec\n}()")
		return sb.String(), true

	case compADT:
		for i := 1; i < len(tmpVars); i++ {
			fmt.Fprintf(&sb, "\t_ = %s\n", tmpVars[i])
		}
		fmt.Fprintf(&sb, "\tswitch token.StringID(%s) {\n", tmpVars[0])
		var tags []int
		for t := range sh.adtTags {
			tags = append(tags, int(t))
		}
		sort.Ints(tags)
		for _, rawTag := range tags {
			tag := token.StringID(rawTag)
			tagName := prog.Strings.String(tag)
			pk := sh.adtTags[tag]
			fmt.Fprintf(&sb, "\tcase token.StringID(%d):\n", tag)
			if isNativeScalarKind(pk) {
				slot := sh.adtPayloadSlot(pk)
				fmt.Fprintf(&sb, "\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q, Payload: %s}\n", tag, tagName, boxScalarExpr(pk, tmpVars[slot]))
			} else {
				fmt.Fprintf(&sb, "\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q}\n", tag, tagName)
			}
		}
		sb.WriteString("\tdefault:\n\t\treturn runtime.Unit\n\t}\n}()")
		return sb.String(), true

	case compList:
		if !isNativeSliceShape(sh) {
			return "", false
		}
		elemK := sh.components[0]
		fmt.Fprintf(&sb, "\telems := make([]runtime.Value, len(%s))\n", tmpVars[0])
		fmt.Fprintf(&sb, "\tfor i, v := range %s {\n\t\telems[i] = %s\n\t}\n", tmpVars[0], boxScalarExpr(elemK, "v"))
		sb.WriteString("\treturn runtime.SliceToList(elems)\n}()")
		return sb.String(), true

	case compArray:
		if !isNativeSliceShape(sh) {
			return "", false
		}
		elemK := sh.components[0]
		fmt.Fprintf(&sb, "\telems := make([]runtime.Value, len(%s))\n", tmpVars[0])
		fmt.Fprintf(&sb, "\tfor i, v := range %s {\n\t\telems[i] = %s\n\t}\n", tmpVars[0], boxScalarExpr(elemK, "v"))
		sb.WriteString("\treturn &runtime.ArrayVal{Elems: elems}\n}()")
		return sb.String(), true
	}
	return "", false
}

func unboxedValueExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if iExpr, ok := unboxedIntExpr(prog, id, scalars); ok {
		return "runtime.IntVal{V: " + iExpr + "}", true
	}
	if fExpr, ok := unboxedFloatExpr(prog, id, scalars); ok {
		return "runtime.FloatVal{V: " + fExpr + "}", true
	}
	if bExpr, ok := unboxedBoolExpr(prog, id, scalars); ok {
		return "runtime.BoolVal{V: " + bExpr + "}", true
	}
	if sExpr, ok := unboxedStringExpr(prog, id, scalars); ok {
		return "runtime.StringVal{V: " + sExpr + "}", true
	}
	if cExpr, ok := unboxedCompositeCallValueExpr(prog, id, scalars); ok {
		return cExpr, true
	}
	return "", false
}

type aotCaseEmitter struct {
	prog    *ir.Program
	emitted []bool
	inQueue []bool
	queue   []ir.InstrID
}

func writeBufInt(buf *bytes.Buffer, v int64) {
	var tmp [24]byte
	buf.Write(strconv.AppendInt(tmp[:0], v, 10))
}

func writeBufUint(buf *bytes.Buffer, v uint64) {
	var tmp [24]byte
	buf.Write(strconv.AppendUint(tmp[:0], v, 10))
}

func writeBufHex(buf *bytes.Buffer, v uint64) {
	var tmp [24]byte
	buf.Write(strconv.AppendUint(tmp[:0], v, 16))
}

func emitCompiledCasesDemandDriven(out *bytes.Buffer, prog *ir.Program, selfTailCalls map[ir.InstrID]*selfTailCallInfo, scalars *aotScalarInfo) {
	if prog == nil || prog.Root == ir.NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return
	}
	n := len(prog.Instrs)
	flags := make([]bool, n*2)
	em := &aotCaseEmitter{
		prog:    prog,
		emitted: flags[:n],
		inQueue: flags[n:],
		queue:   make([]ir.InstrID, 0, 64),
	}
	em.need(prog.Root)
	for head := 0; head < len(em.queue); head++ {
		id := em.queue[head]
		em.inQueue[id] = false
		em.emitted[id] = true
		emitCompiledCase(out, prog, id, prog.Instrs[id], selfTailCalls, scalars, em)
	}
}

func (em *aotCaseEmitter) need(id ir.InstrID) {
	if em == nil || id == ir.NoInstr || int(id) >= len(em.prog.Instrs) {
		return
	}
	if em.emitted[id] || em.inQueue[id] {
		return
	}
	em.inQueue[id] = true
	em.queue = append(em.queue, id)
}

func emitCompiledCase(buf *bytes.Buffer, prog *ir.Program, id ir.InstrID, ins ir.IRInstr, selfTailCalls map[ir.InstrID]*selfTailCallInfo, scalars *aotScalarInfo, em *aotCaseEmitter) {
	buf.WriteString("\t\tcase ")
	writeBufUint(buf, uint64(id))
	buf.WriteString(":\n")
	switch ins.Kind {
	case ir.IRConst:
		switch ins.SubOp {
		case ir.ConstUnit:
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		case ir.ConstBool:
			if ins.Data != 0 {
				buf.WriteString("\t\t\treturn runtime.BoolVal{V: true}, nil\n")
			} else {
				buf.WriteString("\t\t\treturn runtime.BoolVal{V: false}, nil\n")
			}
		case ir.ConstInt:
			buf.WriteString("\t\t\treturn runtime.IntVal{V: ")
			writeBufInt(buf, int64(ins.Data))
			buf.WriteString("}, nil\n")
		case ir.ConstFloat:
			buf.WriteString("\t\t\treturn runtime.FloatVal{V: math.Float64frombits(0x")
			writeBufHex(buf, ins.Data)
			buf.WriteString(")}, nil\n")
		case ir.ConstString:
			s := prog.Strings.String(token.StringID(ins.Data))
			buf.WriteString("\t\t\treturn runtime.StringVal{V: ")
			buf.WriteString(strconv.Quote(s))
			buf.WriteString("}, nil\n")
		default:
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		}

	case ir.IRVar:
		symName := prog.Strings.String(token.StringID(ins.Data))
		buf.WriteString("\t\t\tif v, ok := env.Get(token.StringID(")
		writeBufUint(buf, ins.Data)
		buf.WriteString(")); ok {\n\t\t\t\treturn runtime.DerefCell(v), nil\n\t\t\t}\n\t\t\tif v, ok := vm.Globals[token.StringID(")
		writeBufUint(buf, ins.Data)
		buf.WriteString(")]; ok {\n\t\t\t\treturn runtime.DerefCell(v), nil\n\t\t\t}\n\t\t\treturn nil, fmt.Errorf(\"unbound identifier %q\", ")
		buf.WriteString(strconv.Quote(symName))
		buf.WriteString(")\n")

	case ir.IRLet:
		sym := token.StringID(ins.Data)
		hasBody := ir.InstrID(ins.Arg1) != ir.NoInstr
		scopedBody := hasBody && !ir.LetExportsBinding(prog, ins)
		if ins.Flags&(ir.IRFlagRec|ir.IRFlagDispose) == 0 {
			if uVal, ok := unboxedValueExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
				buf.WriteString("\t\t\tval := runtime.Value(")
				buf.WriteString(uVal)
				buf.WriteString(")\n")
				if scopedBody {
					buf.WriteString("\t\t\tenv = env.Clone()\n")
				}
				if ins.Flags&ir.IRFlagMutable != 0 {
					buf.WriteString("\t\t\tval = &runtime.RefCell{Val: val}\n")
				}
				if sym != token.NoString {
					buf.WriteString("\t\t\tenv.Bind(token.StringID(")
					writeBufUint(buf, uint64(sym))
					buf.WriteString("), val)\n")
				}
				if hasBody {
					em.need(ir.InstrID(ins.Arg1))
					buf.WriteString("\t\t\tid = ")
					writeBufUint(buf, uint64(ins.Arg1))
					buf.WriteString("\n\t\t\tcontinue tcoLoop\n")
				} else {
					buf.WriteString("\t\t\treturn runtime.DerefCell(val), nil\n")
				}
				return
			}
		}
		em.need(ir.InstrID(ins.Arg0))
		buf.WriteString("\t\t\tval, err := evalAOTInner(vm, ")
		writeBufUint(buf, uint64(ins.Arg0))
		buf.WriteString(", env)\n\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		if scopedBody {
			buf.WriteString("\t\t\tenv = env.Clone()\n")
		}
		if ins.Flags&ir.IRFlagRec != 0 {
			buf.WriteString("\t\t\tif clos, ok := val.(*runtime.ClosureVal); ok {\n")
			fmt.Fprintf(buf, "\t\t\t\tclos.SelfSym = token.StringID(%d)\n", sym)
			fmt.Fprintf(buf, "\t\t\t\tenv.WireMutualRec(token.StringID(%d), clos)\n", sym)
			buf.WriteString("\t\t\t}\n")
		}
		if ins.Flags&ir.IRFlagMutable != 0 {
			buf.WriteString("\t\t\tval = &runtime.RefCell{Val: runtime.DerefCell(val)}\n")
		}
		if sym != token.NoString {
			fmt.Fprintf(buf, "\t\t\tenv.Bind(token.StringID(%d), val)\n", sym)
		}
		if hasBody {
			em.need(ir.InstrID(ins.Arg1))
			if ins.Flags&ir.IRFlagDispose != 0 {
				fmt.Fprintf(buf, "\t\t\tres, err := evalAOT(vm, %d, env)\n", ins.Arg1)
				buf.WriteString("\t\t\truntime.DisposeValue(val)\n")
				buf.WriteString("\t\t\treturn res, err\n")
			} else {
				fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ins.Arg1)
			}
		} else {
			buf.WriteString("\t\t\treturn runtime.DerefCell(val), nil\n")
		}

	case ir.IRFn:
		param := token.StringID(ins.Data)
		body := ir.InstrID(ins.Arg0)
		em.need(body)
		closed := ins.Flags&ir.IRFlagClosed != 0
		if ins.Aux > 0 {
			buf.WriteString("\t\t\tenv.Escaped = true\n")
			fmt.Fprintf(buf, "\t\t\tcaptured := make([]runtime.EnvBinding, 0, %d)\n", ins.Aux)
			for i := uint32(0); i < ins.Aux; i++ {
				capSym := token.StringID(prog.Extra[ins.Arg1+i])
				fmt.Fprintf(buf, "\t\t\tif v, ok := env.Get(token.StringID(%d)); ok {\n", capSym)
				fmt.Fprintf(buf, "\t\t\t\tcaptured = append(captured, runtime.EnvBinding{Sym: token.StringID(%d), Val: v})\n", capSym)
				fmt.Fprintf(buf, "\t\t\t} else if v, ok := vm.Globals[token.StringID(%d)]; ok {\n", capSym)
				fmt.Fprintf(buf, "\t\t\t\tcaptured = append(captured, runtime.EnvBinding{Sym: token.StringID(%d), Val: v})\n", capSym)
				buf.WriteString("\t\t\t} else {\n")
				fmt.Fprintf(buf, "\t\t\t\tcaptured = append(captured, runtime.EnvBinding{Sym: token.StringID(%d), Val: nil})\n", capSym)
				buf.WriteString("\t\t\t}\n")
			}
			fmt.Fprintf(buf, "\t\t\treturn &runtime.ClosureVal{Param: token.StringID(%d), Body: %d, Captures: captured, Closed: %v}, nil\n", param, body, closed)
		} else if closed {
			fmt.Fprintf(buf, "\t\t\treturn &runtime.ClosureVal{Param: token.StringID(%d), Body: %d, Closed: true}, nil\n", param, body)
		} else {
			buf.WriteString("\t\t\tenv.Escaped = true\n")
			buf.WriteString("\t\t\tcaptured := env.SnapshotAll()\n")
			fmt.Fprintf(buf, "\t\t\treturn &runtime.ClosureVal{Param: token.StringID(%d), Body: %d, Captures: captured}, nil\n", param, body)
		}

	case ir.IRApp:
		if tc, ok := selfTailCalls[id]; ok {
			buf.WriteString("\t\t\t// Direct self-recursive tail-call loop lowering\n")
			for i, argID := range tc.argIDs {
				if uVal, ok := unboxedValueExpr(prog, argID, scalars); ok {
					fmt.Fprintf(buf, "\t\t\targVal_%d := runtime.Value(%s)\n", i, uVal)
					continue
				}
				if int(argID) < len(prog.Instrs) {
					aIns := prog.Instrs[argID]
					if aIns.Kind == ir.IRPrim && (aIns.SubOp == ir.PrimDiv || aIns.SubOp == ir.PrimMod) {
						if lhs, okL := unboxedIntExpr(prog, ir.InstrID(aIns.Arg0), scalars); okL {
							if rhs, okR := unboxedIntExpr(prog, ir.InstrID(aIns.Arg1), scalars); okR {
								op := "/"
								errMsg := "division by zero"
								if aIns.SubOp == ir.PrimMod {
									op = "%"
									errMsg = "modulo by zero"
								}
								fmt.Fprintf(buf, "\t\t\trhsInt_%d := %s\n", i, rhs)
								fmt.Fprintf(buf, "\t\t\tif rhsInt_%d == 0 {\n\t\t\t\treturn nil, fmt.Errorf(%q)\n\t\t\t}\n", i, errMsg)
								fmt.Fprintf(buf, "\t\t\targVal_%d := runtime.Value(runtime.IntVal{V: (%s %s rhsInt_%d)})\n", i, lhs, op, i)
								continue
							}
						}
					}
				}
				em.need(argID)
				fmt.Fprintf(buf, "\t\t\targVal_%d, err := evalAOTInner(vm, %d, env)\n", i, argID)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			}
			if tc.inPlaceEnv {
				for i, p := range tc.params {
					if p != token.NoString {
						fmt.Fprintf(buf, "\t\t\tenv.Bind(token.StringID(%d), runtime.DerefCell(argVal_%d))\n", p, i)
					}
				}
			} else {
				buf.WriteString("\t\t\tnextEnv := env.Clone()\n")
				for i, p := range tc.params {
					if p != token.NoString {
						fmt.Fprintf(buf, "\t\t\tnextEnv.Bind(token.StringID(%d), runtime.DerefCell(argVal_%d))\n", p, i)
					}
				}
				buf.WriteString("\t\t\tenv = nextEnv\n")
			}
			em.need(tc.targetBody)
			fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", tc.targetBody)
			return
		}
		if uVal, ok := unboxedValueExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Direct native Go function call specialization\n")
			fmt.Fprintf(buf, "\t\t\treturn %s, nil\n", uVal)
			return
		}
		// Unroll left-nested multi-arg IRApp spines for BuiltinVals (OPT-BE-05).
		if ins.Flags&ir.IRFlagTailCall == 0 && int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRApp {
			var argIDs [4]ir.InstrID
			nArgs := 1
			argIDs[0] = ir.InstrID(ins.Arg1)
			headID := ir.InstrID(ins.Arg0)
			for nArgs < len(argIDs) && int(headID) < len(prog.Instrs) && prog.Instrs[headID].Kind == ir.IRApp {
				h := prog.Instrs[headID]
				argIDs[nArgs] = ir.InstrID(h.Arg1)
				nArgs++
				headID = ir.InstrID(h.Arg0)
			}
			for l, r := 0, nArgs-1; l < r; l, r = l+1, r-1 {
				argIDs[l], argIDs[r] = argIDs[r], argIDs[l]
			}
			em.need(headID)
			fmt.Fprintf(buf, "\t\t\theadVal, err := evalAOTInner(vm, %d, env)\n", headID)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			buf.WriteString("\t\t\theadVal = runtime.Deref(headVal)\n")
			fmt.Fprintf(buf, "\t\t\tif b, ok := headVal.(*runtime.BuiltinVal); ok && len(b.Args)+%d <= b.Arity {\n", nArgs)
			fmt.Fprintf(buf, "\t\t\t\tvar argVals [%d]runtime.Value\n", nArgs)
			for i := 0; i < nArgs; i++ {
				em.need(argIDs[i])
				fmt.Fprintf(buf, "\t\t\t\tav_%d, err := evalAOTInner(vm, %d, env)\n", i, argIDs[i])
				buf.WriteString("\t\t\t\tif err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\t\targVals[%d] = runtime.DerefCell(av_%d)\n", i, i)
			}
			buf.WriteString("\t\t\t\treturn vm.ApplyN(b, argVals[:])\n")
			buf.WriteString("\t\t\t}\n")
			buf.WriteString("\t\t\tcurVal := headVal\n")
			for i := 0; i < nArgs; i++ {
				fmt.Fprintf(buf, "\t\t\tfav_%d, err := evalAOTInner(vm, %d, env)\n", i, argIDs[i])
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\tcurVal, err = vm.Apply(curVal, fav_%d)\n", i)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			}
			buf.WriteString("\t\t\treturn curVal, nil\n")
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		em.need(ir.InstrID(ins.Arg1))
		fmt.Fprintf(buf, "\t\t\tfnVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\targVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg1)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		if ins.Flags&ir.IRFlagTailCall != 0 {
			buf.WriteString("\t\t\tfnVal = runtime.Deref(fnVal)\n")
			buf.WriteString("\t\t\targVal = runtime.DerefCell(argVal)\n")
			buf.WriteString("\t\t\tif clos, ok := fnVal.(*runtime.ClosureVal); ok {\n")
			buf.WriteString("\t\t\t\tif env.Escaped {\n\t\t\t\t\tenv = &runtime.Env{}\n\t\t\t\t} else {\n\t\t\t\t\tenv.N = 0\n\t\t\t\t\tenv.Extra = env.Extra[:0]\n\t\t\t\t}\n")
			buf.WriteString("\t\t\t\tenv.Captures = clos.Captures\n")
			buf.WriteString("\t\t\t\tif clos.SelfSym != token.NoString {\n\t\t\t\t\tenv.Bind(clos.SelfSym, clos)\n\t\t\t\t}\n")
			buf.WriteString("\t\t\t\tif clos.Param != token.NoString {\n\t\t\t\t\tenv.Bind(clos.Param, argVal)\n\t\t\t\t}\n")
			buf.WriteString("\t\t\t\tid = clos.Body\n")
			buf.WriteString("\t\t\t\tcontinue tcoLoop\n")
			buf.WriteString("\t\t\t}\n")
		}
		buf.WriteString("\t\t\treturn vm.Apply(fnVal, argVal)\n")

	case ir.IRSwitch:
		count := uint32(ins.Data)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			if caseTag == 0 || caseTag == 1 {
				if condExpr, ok := unboxedBoolExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
					em.need(target)
					em.need(ir.InstrID(ins.Aux))
					buf.WriteString("\t\t\t// Unboxed boolean branch specialization\n")
					if caseTag == 1 {
						fmt.Fprintf(buf, "\t\t\tif %s {\n\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n\t\t\t}\n", condExpr, target)
						fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ir.InstrID(ins.Aux))
					} else {
						fmt.Fprintf(buf, "\t\t\tif !(%s) {\n\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n\t\t\t}\n", condExpr, target)
						fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ir.InstrID(ins.Aux))
					}
					return
				}
			}
		}
		if intExpr, ok := unboxedIntExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
			buf.WriteString("\t\t\t// Unboxed int64 switch specialization\n")
			fmt.Fprintf(buf, "\t\t\tswitch int64(%s) {\n", intExpr)
			seenTags := make(map[uint32]bool, count)
			for i := uint32(0); i < count; i++ {
				caseTag := prog.Extra[ins.Arg1+i*2]
				target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
				if seenTags[caseTag] {
					continue
				}
				seenTags[caseTag] = true
				em.need(target)
				fmt.Fprintf(buf, "\t\t\tcase %d:\n\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n", caseTag, target)
			}
			em.need(ir.InstrID(ins.Aux))
			fmt.Fprintf(buf, "\t\t\tdefault:\n\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n", ir.InstrID(ins.Aux))
			buf.WriteString("\t\t\t}\n")
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tscrutVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tif scrutTag, ok := runtime.ExtractSwitchTagChecked(runtime.Deref(scrutVal), vm.Prog.Strings); ok {\n")
		buf.WriteString("\t\t\t\tswitch scrutTag {\n")
		seenTags := make(map[uint32]bool, count)
		for i := uint32(0); i < count; i++ {
			caseTag := prog.Extra[ins.Arg1+i*2]
			target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
			if seenTags[caseTag] {
				continue
			}
			seenTags[caseTag] = true
			em.need(target)
			fmt.Fprintf(buf, "\t\t\t\tcase %d:\n\t\t\t\t\tid = %d\n\t\t\t\t\tcontinue tcoLoop\n", caseTag, target)
		}
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		em.need(ir.InstrID(ins.Aux))
		fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ir.InstrID(ins.Aux))

	case ir.IRPrim:
		emitCompiledPrim(buf, prog, id, ins, scalars, em)

	case ir.IRAlloc:
		emitCompiledAlloc(buf, prog, ins, scalars, em)

	case ir.IRLoad:
		emitCompiledLoad(buf, prog, id, ins, scalars, em)

	case ir.IRStore:
		if ins.SubOp == ir.StoreRecordField {
			if int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRVar {
				fmt.Fprintf(buf, "\t\t\trecvVal := aotLoadValue(vm, env, token.StringID(%d))\n", prog.Instrs[ins.Arg0].Data)
			} else {
				em.need(ir.InstrID(ins.Arg0))
				fmt.Fprintf(buf, "\t\t\trecvVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				buf.WriteString("\t\t\trecvVal = runtime.Deref(recvVal)\n")
			}
			if uVal, ok := unboxedValueExpr(prog, ir.InstrID(ins.Arg1), scalars); ok {
				fmt.Fprintf(buf, "\t\t\tval := runtime.Value(%s)\n", uVal)
			} else {
				em.need(ir.InstrID(ins.Arg1))
				fmt.Fprintf(buf, "\t\t\tval, err := evalAOTInner(vm, %d, env)\n", ins.Arg1)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				buf.WriteString("\t\t\tval = runtime.Deref(val)\n")
			}
			fID := token.StringID(ins.Data)
			fName := prog.Strings.String(fID)
			buf.WriteString("\t\t\trec, ok := recvVal.(*runtime.RecordVal)\n")
			buf.WriteString("\t\t\tif !ok {\n\t\t\t\treturn nil, fmt.Errorf(\"field mutation on non-record value %v\", recvVal)\n\t\t\t}\n")
			fmt.Fprintf(buf, "\t\t\tif !rec.SetField(token.StringID(%d), %q, val) {\n\t\t\t\treturn nil, fmt.Errorf(\"missing record field %%q\", %q)\n\t\t\t}\n", fID, fName, fName)
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
			return
		}
		if uVal, ok := unboxedValueExpr(prog, ir.InstrID(ins.Arg1), scalars); ok {
			fmt.Fprintf(buf, "\t\t\tval := runtime.Value(%s)\n", uVal)
		} else {
			em.need(ir.InstrID(ins.Arg1))
			fmt.Fprintf(buf, "\t\t\tval, err := evalAOTInner(vm, %d, env)\n", ins.Arg1)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			buf.WriteString("\t\t\tval = runtime.Deref(val)\n")
		}
		if ins.SubOp == ir.StoreArrayElem {
			em.need(ir.InstrID(ins.Arg0))
			em.need(ir.InstrID(ins.Aux))
			fmt.Fprintf(buf, "\t\t\tarrVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			fmt.Fprintf(buf, "\t\t\tidxVal, err := evalAOTInner(vm, %d, env)\n", ins.Aux)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			buf.WriteString("\t\t\tarr, okA := runtime.Deref(arrVal).(*runtime.ArrayVal)\n")
			buf.WriteString("\t\t\tiv, okI := runtime.Deref(idxVal).(runtime.IntVal)\n")
			buf.WriteString("\t\t\tif !okA || !okI {\n\t\t\t\treturn nil, fmt.Errorf(\"array store requires array and int index\")\n\t\t\t}\n")
			buf.WriteString("\t\t\tif !arr.Set(int(iv.V), val) {\n\t\t\t\treturn nil, fmt.Errorf(\"array index %d out of bounds\", iv.V)\n\t\t\t}\n")
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		} else {
			sym := token.StringID(ins.Data)
			fmt.Fprintf(buf, "\t\t\tif existing, ok := env.Get(token.StringID(%d)); ok {\n", sym)
			buf.WriteString("\t\t\t\tif cell, isCell := existing.(*runtime.RefCell); isCell {\n")
			buf.WriteString("\t\t\t\t\tcell.Set(val)\n\t\t\t\t\treturn runtime.Unit, nil\n")
			buf.WriteString("\t\t\t\t}\n\t\t\t}\n")
			fmt.Fprintf(buf, "\t\t\tif existing, ok := vm.Globals[token.StringID(%d)]; ok {\n", sym)
			buf.WriteString("\t\t\t\tif cell, isCell := existing.(*runtime.RefCell); isCell {\n")
			buf.WriteString("\t\t\t\t\tcell.Set(val)\n\t\t\t\t\treturn runtime.Unit, nil\n")
			buf.WriteString("\t\t\t\t}\n\t\t\t}\n")
			fmt.Fprintf(buf, "\t\t\tenv.Bind(token.StringID(%d), &runtime.RefCell{Val: val})\n", sym)
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		}
	}
}

func emitCompiledPrim(buf *bytes.Buffer, prog *ir.Program, id ir.InstrID, ins ir.IRInstr, scalars *aotScalarInfo, em *aotCaseEmitter) {
	switch ins.SubOp {
	case ir.PrimSeqBlock:
		if ins.Arg1 == 0 {
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
			return
		}
		for j := uint32(0); j < ins.Arg1-1; j++ {
			childID := ir.InstrID(prog.Extra[ins.Arg0+j])
			em.need(childID)
			fmt.Fprintf(buf, "\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n", childID)
		}
		lastChild := ir.InstrID(prog.Extra[ins.Arg0+ins.Arg1-1])
		em.need(lastChild)
		fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", lastChild)
		return

	case ir.PrimWhile:
		em.need(ir.InstrID(ins.Arg1))
		if condExpr, ok := unboxedBoolExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
			buf.WriteString("\t\t\t// Unboxed while-loop condition specialization\n")
			fmt.Fprintf(buf, "\t\t\tfor %s {\n", condExpr)
			fmt.Fprintf(buf, "\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n", ins.Arg1)
			buf.WriteString("\t\t\t}\n")
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		buf.WriteString("\t\t\tfor {\n")
		fmt.Fprintf(buf, "\t\t\t\tcVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\t\tif err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n")
		buf.WriteString("\t\t\t\tbv, ok := runtime.Deref(cVal).(runtime.BoolVal)\n")
		buf.WriteString("\t\t\t\tif !ok || !bv.V {\n\t\t\t\t\tbreak\n\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		return

	case ir.PrimForTo:
		em.need(ir.InstrID(ins.Arg1))
		if int(ins.Arg0) < len(prog.Instrs) {
			rIns := prog.Instrs[ins.Arg0]
			if rIns.Kind == ir.IRPrim && rIns.SubOp == ir.PrimRange {
				buf.WriteString("\t\t\t// Direct integer for-to loop (0 ListVal/slice allocations)\n")
				if sExpr, okS := unboxedIntExpr(prog, ir.InstrID(rIns.Arg0), scalars); okS {
					fmt.Fprintf(buf, "\t\t\taotStart := %s\n", sExpr)
				} else {
					em.need(ir.InstrID(rIns.Arg0))
					fmt.Fprintf(buf, "\t\t\tsVal, err := evalAOTInner(vm, %d, env)\n", rIns.Arg0)
					buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
					buf.WriteString("\t\t\tsInt, okS := runtime.Deref(sVal).(runtime.IntVal)\n")
					buf.WriteString("\t\t\tif !okS {\n\t\t\t\treturn nil, fmt.Errorf(\"type error: '..' range requires int bounds\")\n\t\t\t}\n")
					buf.WriteString("\t\t\taotStart := sInt.V\n")
				}
				if eExpr, okE := unboxedIntExpr(prog, ir.InstrID(rIns.Arg1), scalars); okE {
					fmt.Fprintf(buf, "\t\t\taotEnd := %s\n", eExpr)
				} else {
					em.need(ir.InstrID(rIns.Arg1))
					fmt.Fprintf(buf, "\t\t\teVal, err := evalAOTInner(vm, %d, env)\n", rIns.Arg1)
					buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
					buf.WriteString("\t\t\teInt, okE := runtime.Deref(eVal).(runtime.IntVal)\n")
					buf.WriteString("\t\t\tif !okE {\n\t\t\t\treturn nil, fmt.Errorf(\"type error: '..' range requires int bounds\")\n\t\t\t}\n")
					buf.WriteString("\t\t\taotEnd := eInt.V\n")
				}
				downto := ins.Flags != 0 || rIns.Flags != 0
				buf.WriteString("\t\t\tvar aotLoopTick int64\n")
				if downto {
					buf.WriteString("\t\t\tfor aotI := aotStart; aotI >= aotEnd; aotI-- {\n")
				} else {
					buf.WriteString("\t\t\tfor aotI := aotStart; aotI <= aotEnd; aotI++ {\n")
				}
				buf.WriteString("\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
				buf.WriteString("\t\t\t\t\taotLoopTick++\n")
				buf.WriteString("\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
				buf.WriteString("\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t}\n")
				buf.WriteString("\t\t\t\t\t}\n")
				buf.WriteString("\t\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\t\tenv.Bind(token.StringID(%d), runtime.IntVal{V: aotI})\n", token.StringID(ins.Data))
				fmt.Fprintf(buf, "\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n", ins.Arg1)
				buf.WriteString("\t\t\t\tif aotI == aotEnd {\n\t\t\t\t\tbreak\n\t\t\t\t}\n")
				buf.WriteString("\t\t\t}\n")
				buf.WriteString("\t\t\tif aotMaxSteps > 0 {\n")
				buf.WriteString("\t\t\t\tif rem := aotLoopTick & aotBatchMask; rem > 0 {\n")
				buf.WriteString("\t\t\t\t\tif err := vm.CheckLimitsBatch(rem); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n")
				buf.WriteString("\t\t\t\t}\n")
				buf.WriteString("\t\t\t}\n")
				buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
				return
			}
		}
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\trVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tvar aotLoopTick int64\n")
		buf.WriteString("\t\t\tswitch c := runtime.Deref(rVal).(type) {\n")
		buf.WriteString("\t\t\tcase *runtime.ListVal:\n")
		buf.WriteString("\t\t\t\tfor curr := c; curr != nil && !curr.Empty; curr = curr.Tail {\n")
		buf.WriteString("\t\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\t\t\t\taotLoopTick++\n")
		buf.WriteString("\t\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\t\tenv.Bind(token.StringID(%d), curr.Head)\n", token.StringID(ins.Data))
		fmt.Fprintf(buf, "\t\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\tcase *runtime.ArrayVal:\n")
		buf.WriteString("\t\t\t\tfor _, elem := range c.Snapshot() {\n")
		buf.WriteString("\t\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\t\t\t\taotLoopTick++\n")
		buf.WriteString("\t\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\t\tenv.Bind(token.StringID(%d), elem)\n", token.StringID(ins.Data))
		fmt.Fprintf(buf, "\t\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\tif aotMaxSteps > 0 {\n")
		buf.WriteString("\t\t\t\tif rem := aotLoopTick & aotBatchMask; rem > 0 {\n")
		buf.WriteString("\t\t\t\t\tif err := vm.CheckLimitsBatch(rem); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		return

	case ir.PrimForIn:
		em.need(ir.InstrID(ins.Arg0))
		em.need(ir.InstrID(ins.Arg1))
		fmt.Fprintf(buf, "\t\t\trVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tvar aotLoopTick int64\n")
		buf.WriteString("\t\t\tswitch c := runtime.Deref(rVal).(type) {\n")
		buf.WriteString("\t\t\tcase *runtime.ListVal:\n")
		buf.WriteString("\t\t\t\tfor curr := c; curr != nil && !curr.Empty; curr = curr.Tail {\n")
		buf.WriteString("\t\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\t\t\t\taotLoopTick++\n")
		buf.WriteString("\t\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\t\tenv.Bind(token.StringID(%d), curr.Head)\n", token.StringID(ins.Data))
		fmt.Fprintf(buf, "\t\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\tcase *runtime.ArrayVal:\n")
		buf.WriteString("\t\t\t\tfor _, elem := range c.Snapshot() {\n")
		buf.WriteString("\t\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\t\t\t\taotLoopTick++\n")
		buf.WriteString("\t\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\t\tenv.Bind(token.StringID(%d), elem)\n", token.StringID(ins.Data))
		fmt.Fprintf(buf, "\t\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\tif aotMaxSteps > 0 {\n")
		buf.WriteString("\t\t\t\tif rem := aotLoopTick & aotBatchMask; rem > 0 {\n")
		buf.WriteString("\t\t\t\t\tif err := vm.CheckLimitsBatch(rem); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		return

	case ir.PrimTryFinally:
		em.need(ir.InstrID(ins.Arg0))
		em.need(ir.InstrID(ins.Arg1))
		fmt.Fprintf(buf, "\t\t\tres, err := evalAOT(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil && runtime.IsFatalRuntimeError(err) {\n")
		if ins.Flags&ir.IRFlagDispose != 0 && int(ins.Arg1) < len(prog.Instrs) {
			disposeSym := token.StringID(prog.Instrs[ins.Arg1].Data)
			fmt.Fprintf(buf, "\t\t\t\tif symVal, ok := env.Get(token.StringID(%d)); ok {\n", disposeSym)
			buf.WriteString("\t\t\t\t\truntime.DisposeValue(symVal)\n")
			buf.WriteString("\t\t\t\t}\n")
		}
		buf.WriteString("\t\t\t\treturn nil, err\n\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\tcleanupVal, cErr := evalAOTInner(vm, %d, env)\n", ins.Arg1)
		if ins.Flags&ir.IRFlagDispose != 0 && int(ins.Arg1) < len(prog.Instrs) {
			disposeSym := token.StringID(prog.Instrs[ins.Arg1].Data)
			fmt.Fprintf(buf, "\t\t\tif symVal, ok := env.Get(token.StringID(%d)); ok {\n", disposeSym)
			buf.WriteString("\t\t\t\truntime.DisposeValue(symVal)\n")
			buf.WriteString("\t\t\t} else {\n\t\t\t\truntime.DisposeValue(cleanupVal)\n\t\t\t}\n")
		} else {
			buf.WriteString("\t\t\t_ = cleanupVal\n")
		}
		buf.WriteString("\t\t\tif cErr != nil {\n\t\t\t\treturn nil, cErr\n\t\t\t}\n")
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn res, nil\n")
		return

	case ir.PrimTryWith:
		em.need(ir.InstrID(ins.Arg0))
		em.need(ir.InstrID(ins.Arg1))
		fmt.Fprintf(buf, "\t\t\tres, err := evalAOT(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n")
		buf.WriteString("\t\t\t\tif runtime.IsFatalRuntimeError(err) {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n")
		if exnSym := token.StringID(ins.Data); exnSym != token.NoString {
			buf.WriteString("\t\t\t\thEnv := env.Clone()\n")
			fmt.Fprintf(buf, "\t\t\t\thEnv.Bind(token.StringID(%d), runtime.ExtractExceptionValue(vm.Prog.Strings, err))\n", exnSym)
			buf.WriteString("\t\t\t\tenv = hEnv\n")
		}
		fmt.Fprintf(buf, "\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n", ins.Arg1)
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn res, nil\n")
		return

	case ir.PrimRaise:
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tv, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn nil, runtime.NewRaisedException(v)\n")
		return

	case ir.PrimSeqGen:
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ins.Arg0)
		return

	case ir.PrimSprintf:
		if sExpr, ok := unboxedStringExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Specialized direct fmt.Sprintf AOT emission\n")
			fmt.Fprintf(buf, "\t\t\treturn runtime.StringVal{V: %s}, nil\n", sExpr)
			return
		}
		buf.WriteString("\t\t\t// Specialized fmt.Sprintf AOT emission\n")
		var fmtBuf strings.Builder
		var args []string
		argIdx := 0
		for i := uint32(0); i+1 < ins.Arg1; i += 2 {
			valID := ir.InstrID(prog.Extra[ins.Arg0+i])
			specID := token.StringID(prog.Extra[ins.Arg0+i+1])
			spec := ""
			if specID != token.NoString {
				spec = prog.Strings.String(specID)
			}
			if spec == "" && int(valID) < len(prog.Instrs) {
				vIns := prog.Instrs[valID]
				if vIns.Kind == ir.IRConst && vIns.SubOp == ir.ConstString {
					lit := prog.Strings.String(token.StringID(vIns.Data))
					fmtBuf.WriteString(strings.ReplaceAll(lit, "%", "%%"))
					continue
				}
			}
			unboxed := false
			if scalars != nil {
				for _, k := range []scalarKind{scalarString, scalarInt, scalarFloat, scalarBool} {
					if expr, ok := nativeScalarExpr(prog, valID, k, scalars, scalars.nativeFns, nil); ok {
						if verb, arg, okV := aotGoSprintfVerb(spec, k, expr); okV {
							fmtBuf.WriteString(verb)
							args = append(args, arg)
							unboxed = true
							break
						}
					}
				}
			}
			if unboxed {
				continue
			}
			em.need(valID)
			tmpVar := fmt.Sprintf("sp_%d", argIdx)
			argIdx++
			fmt.Fprintf(buf, "\t\t\t%s, err := evalAOTInner(vm, %d, env)\n", tmpVar, valID)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			fmtBuf.WriteString("%s")
			if spec == "" {
				args = append(args, fmt.Sprintf("runtime.Deref(%s).String()", tmpVar))
			} else {
				args = append(args, fmt.Sprintf("runtime.FormatInterpolatedValue(%s, %q)", tmpVar, spec))
			}
		}
		if len(args) == 0 {
			fmt.Fprintf(buf, "\t\t\treturn runtime.StringVal{V: %q}, nil\n", strings.ReplaceAll(fmtBuf.String(), "%%", "%"))
		} else {
			fmt.Fprintf(buf, "\t\t\treturn runtime.StringVal{V: fmt.Sprintf(%q, %s)}, nil\n", fmtBuf.String(), strings.Join(args, ", "))
		}
		return

	case ir.PrimNeg:
		if iExpr, ok := unboxedIntExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Unboxed int64 specialization\n")
			fmt.Fprintf(buf, "\t\t\treturn runtime.IntVal{V: %s}, nil\n", iExpr)
			return
		}
		if fExpr, ok := unboxedFloatExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Unboxed float64 specialization\n")
			fmt.Fprintf(buf, "\t\t\treturn runtime.FloatVal{V: %s}, nil\n", fExpr)
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tv, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tswitch nv := runtime.Deref(v).(type) {\n")
		buf.WriteString("\t\t\tcase runtime.IntVal:\n\t\t\t\treturn runtime.IntVal{V: -nv.V}, nil\n")
		buf.WriteString("\t\t\tcase runtime.FloatVal:\n\t\t\t\treturn runtime.FloatVal{V: -nv.V}, nil\n")
		buf.WriteString("\t\t\tdefault:\n\t\t\t\treturn nil, fmt.Errorf(\"unary negation requires numeric value\")\n\t\t\t}\n")
		return

	case ir.PrimNot:
		if bExpr, ok := unboxedBoolExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Unboxed bool specialization\n")
			fmt.Fprintf(buf, "\t\t\treturn runtime.BoolVal{V: %s}, nil\n", bExpr)
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tv, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tbv, ok := runtime.Deref(v).(runtime.BoolVal)\n")
		buf.WriteString("\t\t\tif !ok {\n\t\t\t\treturn nil, fmt.Errorf(\"not requires bool\")\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.BoolVal{V: !bv.V}, nil\n")
		return
	}

	// Unboxed scalar specialization for binary arithmetic, comparison, and boolean logic
	if iExpr, ok := unboxedIntExpr(prog, id, scalars); ok {
		buf.WriteString("\t\t\t// Unboxed int64 specialization\n")
		fmt.Fprintf(buf, "\t\t\treturn runtime.IntVal{V: %s}, nil\n", iExpr)
		return
	}
	if fExpr, ok := unboxedFloatExpr(prog, id, scalars); ok {
		if ins.SubOp == ir.PrimDiv {
			buf.WriteString("\t\t\t// Unboxed float64 division specialization\n")
		} else {
			buf.WriteString("\t\t\t// Unboxed float64 specialization\n")
		}
		fmt.Fprintf(buf, "\t\t\treturn runtime.FloatVal{V: %s}, nil\n", fExpr)
		return
	}
	if bExpr, ok := unboxedBoolExpr(prog, id, scalars); ok {
		buf.WriteString("\t\t\t// Unboxed bool specialization\n")
		fmt.Fprintf(buf, "\t\t\treturn runtime.BoolVal{V: %s}, nil\n", bExpr)
		return
	}
	if sExpr, ok := unboxedStringExpr(prog, id, scalars); ok {
		buf.WriteString("\t\t\t// Unboxed string specialization\n")
		fmt.Fprintf(buf, "\t\t\treturn runtime.StringVal{V: %s}, nil\n", sExpr)
		return
	}
	if ins.SubOp == ir.PrimDiv || ins.SubOp == ir.PrimMod {
		if lhs, okL := unboxedIntExpr(prog, ir.InstrID(ins.Arg0), scalars); okL {
			if rhs, okR := unboxedIntExpr(prog, ir.InstrID(ins.Arg1), scalars); okR {
				op := "/"
				errMsg := "division by zero"
				if ins.SubOp == ir.PrimMod {
					op = "%"
					errMsg = "modulo by zero"
				}
				buf.WriteString("\t\t\t// Unboxed int64 division/modulo specialization\n")
				fmt.Fprintf(buf, "\t\t\trhsInt := %s\n", rhs)
				fmt.Fprintf(buf, "\t\t\tif rhsInt == 0 {\n\t\t\t\treturn nil, fmt.Errorf(%q)\n\t\t\t}\n", errMsg)
				fmt.Fprintf(buf, "\t\t\treturn runtime.IntVal{V: (%s %s rhsInt)}, nil\n", lhs, op)
				return
			}
		}
		if ins.SubOp == ir.PrimDiv {
			if lhs, okL := unboxedFloatExpr(prog, ir.InstrID(ins.Arg0), scalars); okL {
				if rhs, okR := unboxedFloatExpr(prog, ir.InstrID(ins.Arg1), scalars); okR {
					buf.WriteString("\t\t\t// Unboxed float64 division specialization (IEEE-754)\n")
					fmt.Fprintf(buf, "\t\t\treturn runtime.FloatVal{V: aotDivFloat(%s, %s)}, nil\n", lhs, rhs)
					return
				}
			}
		}
	}

	// Binary primitives fallback
	em.need(ir.InstrID(ins.Arg0))
	em.need(ir.InstrID(ins.Arg1))
	fmt.Fprintf(buf, "\t\t\tlhs, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
	buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
	fmt.Fprintf(buf, "\t\t\trhs, err := evalAOTInner(vm, %d, env)\n", ins.Arg1)
	buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
	fmt.Fprintf(buf, "\t\t\treturn runtime.EvalBinaryPrim(%d, %d, lhs, rhs)\n", ins.SubOp, ins.Flags)
}

func emitCompiledAlloc(buf *bytes.Buffer, prog *ir.Program, ins ir.IRInstr, scalars *aotScalarInfo, em *aotCaseEmitter) {
	switch ins.SubOp {
	case ir.AllocTuple, ir.AllocArray, ir.AllocList:
		fmt.Fprintf(buf, "\t\t\telems := make([]runtime.Value, %d)\n", ins.Arg1)
		needsEval := false
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(prog.Extra[ins.Arg0+i])
			if _, ok := unboxedValueExpr(prog, ch, scalars); !ok {
				needsEval = true
				break
			}
		}
		if needsEval {
			buf.WriteString("\t\t\tvar v runtime.Value\n\t\t\tvar err error\n")
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(prog.Extra[ins.Arg0+i])
			if uVal, ok := unboxedValueExpr(prog, ch, scalars); ok {
				fmt.Fprintf(buf, "\t\t\telems[%d] = %s\n", i, uVal)
			} else {
				em.need(ch)
				fmt.Fprintf(buf, "\t\t\tv, err = evalAOTInner(vm, %d, env)\n", ch)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\telems[%d] = runtime.DerefCell(v)\n", i)
			}
		}
		switch ins.SubOp {
		case ir.AllocArray:
			buf.WriteString("\t\t\treturn &runtime.ArrayVal{Elems: elems}, nil\n")
		case ir.AllocList:
			buf.WriteString("\t\t\treturn runtime.SliceToList(elems), nil\n")
		default:
			buf.WriteString("\t\t\treturn runtime.TupleVal{Elems: elems}, nil\n")
		}

	case ir.AllocRecord:
		nFields := int(ins.Arg1 / 2)
		capHint := nFields
		if ins.Flags != 0 {
			capHint += 4
		}
		canBeImmutable := true
		if scalars != nil && len(scalars.mutatedFields) > 0 {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				fID := token.StringID(prog.Extra[ins.Arg0+i])
				if scalars.mutatedFields[fID] {
					canBeImmutable = false
					break
				}
			}
		}
		fmt.Fprintf(buf, "\t\t\trec := runtime.NewRecordVal(%d, %v)\n", capHint, canBeImmutable)
		if ins.Flags != 0 {
			em.need(ir.InstrID(ins.Aux))
			fmt.Fprintf(buf, "\t\t\tbaseVal, err := evalAOTInner(vm, %d, env)\n", ins.Aux)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			buf.WriteString("\t\t\tif baseRec, ok := runtime.Deref(baseVal).(*runtime.RecordVal); ok {\n")
			buf.WriteString("\t\t\t\tif !rec.CopyFieldsFrom(baseRec) {\n\t\t\t\t\trec.Immutable = false\n\t\t\t\t}\n")
			buf.WriteString("\t\t\t}\n")
		}
		needsEval := false
		for i := uint32(0); i < ins.Arg1; i += 2 {
			valInstr := ir.InstrID(prog.Extra[ins.Arg0+i+1])
			if _, ok := unboxedValueExpr(prog, valInstr, scalars); !ok {
				needsEval = true
				break
			}
		}
		if needsEval {
			buf.WriteString("\t\t\tvar fv runtime.Value\n\t\t\tvar fErr error\n")
		}
		for i := uint32(0); i < ins.Arg1; i += 2 {
			fID := token.StringID(prog.Extra[ins.Arg0+i])
			valInstr := ir.InstrID(prog.Extra[ins.Arg0+i+1])
			fName := prog.Strings.String(fID)
			if uVal, ok := unboxedValueExpr(prog, valInstr, scalars); ok {
				if ins.Flags == 0 {
					fmt.Fprintf(buf, "\t\t\trec.Fields = append(rec.Fields, runtime.RecordField{ID: token.StringID(%d), Name: %q, Val: %s})\n", fID, fName, uVal)
				} else {
					fmt.Fprintf(buf, "\t\t\trec.PutFieldInit(token.StringID(%d), %q, %s)\n", fID, fName, uVal)
				}
			} else {
				em.need(valInstr)
				fmt.Fprintf(buf, "\t\t\tfv, fErr = evalAOTInner(vm, %d, env)\n", valInstr)
				buf.WriteString("\t\t\tif fErr != nil {\n\t\t\t\treturn nil, fErr\n\t\t\t}\n")
				buf.WriteString("\t\t\tfv = runtime.DerefCell(fv)\n")
				if ins.Flags == 0 {
					fmt.Fprintf(buf, "\t\t\trec.Fields = append(rec.Fields, runtime.RecordField{ID: token.StringID(%d), Name: %q, Val: fv})\n", fID, fName)
				} else {
					fmt.Fprintf(buf, "\t\t\trec.PutFieldInit(token.StringID(%d), %q, fv)\n", fID, fName)
				}
			}
		}
		buf.WriteString("\t\t\treturn rec, nil\n")

	case ir.AllocADT:
		tag := token.StringID(ins.Data)
		tagName := prog.Strings.String(tag)
		if ir.InstrID(ins.Arg0) != ir.NoInstr {
			if uVal, ok := unboxedValueExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
				fmt.Fprintf(buf, "\t\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q, Payload: %s}, nil\n", tag, tagName, uVal)
			} else {
				em.need(ir.InstrID(ins.Arg0))
				fmt.Fprintf(buf, "\t\t\tv, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q, Payload: runtime.DerefCell(v)}, nil\n", tag, tagName)
			}
		} else {
			fmt.Fprintf(buf, "\t\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q}, nil\n", tag, tagName)
		}

	default:
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
	}
}

func emitCompiledLoad(buf *bytes.Buffer, prog *ir.Program, id ir.InstrID, ins ir.IRInstr, scalars *aotScalarInfo, em *aotCaseEmitter) {
	if ins.SubOp == ir.LoadRecordField && ins.Aux != 0 {
		qualSym := token.StringID(ins.Aux)
		fmt.Fprintf(buf, "\t\t\tif v, ok := env.Get(token.StringID(%d)); ok {\n", qualSym)
		buf.WriteString("\t\t\t\treturn runtime.Deref(v), nil\n\t\t\t}\n")
		if int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRVar {
			recvSym := token.StringID(prog.Instrs[ins.Arg0].Data)
			fmt.Fprintf(buf, "\t\t\tif _, shadowed := env.Get(token.StringID(%d)); !shadowed {\n", recvSym)
			fmt.Fprintf(buf, "\t\t\t\tif _, gShadowed := vm.Globals[token.StringID(%d)]; !gShadowed {\n", recvSym)
			fmt.Fprintf(buf, "\t\t\t\t\tif v, ok := vm.Globals[token.StringID(%d)]; ok {\n", qualSym)
			buf.WriteString("\t\t\t\t\t\treturn runtime.Deref(v), nil\n\t\t\t\t\t}\n\t\t\t\t}\n\t\t\t}\n")
		} else {
			fmt.Fprintf(buf, "\t\t\tif v, ok := vm.Globals[token.StringID(%d)]; ok {\n", qualSym)
			buf.WriteString("\t\t\t\treturn runtime.Deref(v), nil\n\t\t\t}\n")
		}
	} else if uVal, ok := unboxedValueExpr(prog, id, scalars); ok {
		buf.WriteString("\t\t\t// Unboxed composite/ADT load specialization\n")
		fmt.Fprintf(buf, "\t\t\treturn %s, nil\n", uVal)
		return
	}

	if int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRVar {
		fmt.Fprintf(buf, "\t\t\ttarget := aotLoadValue(vm, env, token.StringID(%d))\n", prog.Instrs[ins.Arg0].Data)
	} else {
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\ttarget, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\ttarget = runtime.Deref(target)\n")
	}

	switch ins.SubOp {
	case ir.LoadTupleElem:
		buf.WriteString("\t\t\ttup, ok := target.(runtime.TupleVal)\n")
		fmt.Fprintf(buf, "\t\t\tif !ok || %d >= len(tup.Elems) {\n", ins.Arg1)
		fmt.Fprintf(buf, "\t\t\t\treturn nil, fmt.Errorf(\"tuple element index %d out of bounds\")\n", ins.Arg1)
		buf.WriteString("\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\treturn tup.Elems[%d], nil\n", ins.Arg1)

	case ir.LoadRecordField:
		fID := token.StringID(ins.Data)
		fName := prog.Strings.String(fID)
		buf.WriteString("\t\t\trec, ok := target.(*runtime.RecordVal)\n")
		buf.WriteString("\t\t\tif !ok {\n\t\t\t\treturn nil, fmt.Errorf(\"field access on non-record value %v\", target)\n\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\tif v, exists := rec.GetFieldByID(token.StringID(%d)); exists {\n\t\t\t\treturn v, nil\n\t\t\t}\n", fID)
		fmt.Fprintf(buf, "\t\t\tif v, exists := rec.GetField(token.NoString, %q); exists {\n\t\t\t\treturn v, nil\n\t\t\t}\n", fName)
		fmt.Fprintf(buf, "\t\t\treturn nil, fmt.Errorf(\"missing record field %%q\", %q)\n", fName)

	case ir.LoadADTTag:
		buf.WriteString("\t\t\tif adt, ok := target.(runtime.ADTVal); ok {\n")
		buf.WriteString("\t\t\t\treturn runtime.IntVal{V: int64(adt.Tag)}, nil\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.IntVal{V: 0}, nil\n")

	case ir.LoadADTPayload:
		buf.WriteString("\t\t\tif adt, ok := target.(runtime.ADTVal); ok {\n")
		if ins.Data != 0 {
			expectedName := prog.Strings.String(token.StringID(ins.Data))
			fmt.Fprintf(buf, "\t\t\t\tif adt.Tag != token.StringID(%d) {\n\t\t\t\t\treturn nil, fmt.Errorf(\"match failure: expected constructor %%s, got %%s\", %q, adt.TagName)\n\t\t\t\t}\n", ins.Data, expectedName)
		}
		buf.WriteString("\t\t\t\tif adt.Payload != nil {\n\t\t\t\t\treturn adt.Payload, nil\n\t\t\t\t}\n")
		if ins.Arg1 != 0 {
			em.need(ir.InstrID(ins.Arg1))
			fmt.Fprintf(buf, "\t\t\t\treturn evalAOTInner(vm, %d, env)\n", ins.Arg1)
		}
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")

	case ir.LoadListIsEmpty:
		buf.WriteString("\t\t\tif lv, ok := target.(*runtime.ListVal); ok && (lv == nil || lv.Empty) {\n")
		buf.WriteString("\t\t\t\treturn runtime.IntVal{V: 1}, nil\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.IntVal{V: 0}, nil\n")

	case ir.LoadListHead:
		buf.WriteString("\t\t\tif lv, ok := target.(*runtime.ListVal); ok && lv != nil && !lv.Empty {\n")
		buf.WriteString("\t\t\t\treturn lv.Head, nil\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn nil, fmt.Errorf(\"head of empty list\")\n")

	case ir.LoadListTail:
		buf.WriteString("\t\t\tif lv, ok := target.(*runtime.ListVal); ok && lv != nil && !lv.Empty {\n")
		buf.WriteString("\t\t\t\tif lv.Tail == nil {\n\t\t\t\t\treturn runtime.EmptyList, nil\n\t\t\t\t}\n")
		buf.WriteString("\t\t\t\treturn lv.Tail, nil\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.EmptyList, nil\n")

	default:
		buf.WriteString("\t\t\treturn target, nil\n")
	}
}
