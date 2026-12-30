package runtime

import (
	"fmt"
	"math"
	"strings"

	"fml/internal/ir"
	"fml/internal/token"
)

type bcFrame struct {
	proto    *BCProto
	captures []EnvBinding
	pc       uint32
	bp       int
}

type bcHandlerKind uint8

const (
	bcHandlerTry bcHandlerKind = iota
	bcHandlerFinally
	bcHandlerDispose
)

type bcHandler struct {
	kind         bcHandlerKind
	frameDepth   int
	bp           int
	sp           int
	pc           uint32
	slot         uint16
	disposeFlags uint8
	forIntDepth  int
	forIterDepth int
	finallyDepth int
	proto        *BCProto
	captures     []EnvBinding
}

type bcForIntState struct {
	cur    int64
	end    int64
	downto bool
}

type bcForIterState struct {
	list   *ListVal
	arr    []Value
	arrIdx int
}

type bcFinallyState struct {
	val bcVal
	err error
}

func growBCStack(stack []bcVal, need int) []bcVal {
	if need <= cap(stack) {
		if need > len(stack) {
			oldLen := len(stack)
			stack = stack[:need]
			for i := oldLen; i < need; i++ {
				stack[i] = bcVal{}
			}
		}
		return stack
	}
	newCap := cap(stack) * 2
	if newCap < need {
		newCap = need + 64
	}
	ns := make([]bcVal, need, newCap)
	copy(ns, stack)
	return ns
}

type bcCatchResult struct {
	handlers  []bcHandler
	forInts   []bcForIntState
	forIters  []bcForIterState
	finallies []bcFinallyState
	proto     *BCProto
	captures  []EnvBinding
	frameDep  int
	bp        int
	sp        int
	pc        uint32
}

func (vm *VM) commitTopLevelGlobals(entry *BCProto, stack []bcVal) {
	for _, tls := range entry.TopLevelSlots {
		sv := stack[int(tls.Slot)]
		if sv.kind != bcNil {
			val := vm.bcValToValue(sv)
			if tls.Mutable {
				if _, isCell := val.(*RefCell); !isCell {
					val = &RefCell{Val: DerefCell(val)}
				}
			}
			vm.setGlobalSlot(tls.Sym, val)
		}
	}
}

func (vm *VM) bcEvalBinarySlow(subOp uint16, flags uint8, a, b bcVal) (bcVal, error) {
	res, err := EvalBinaryPrim(subOp, flags, vm.bcValDerefValue(a), vm.bcValDerefValue(b))
	if err != nil {
		return bcVal{}, err
	}
	return bcFromValue(res), nil
}

func (vm *VM) bcEvalCmpSlow(flags uint8, a, b bcVal) bool {
	if a.kind == bcFloat && b.kind == bcFloat {
		fa := math.Float64frombits(uint64(a.bits))
		fb := math.Float64frombits(uint64(b.bits))
		switch flags {
		case bcCmpEq:
			return fa == fb
		case bcCmpNeq:
			return fa != fb
		case bcCmpLt:
			return fa < fb
		case bcCmpLe:
			return fa <= fb
		case bcCmpGt:
			return fa > fb
		case bcCmpGe:
			return fa >= fb
		}
	}
	if a.kind == bcBool && b.kind == bcBool && (flags == bcCmpEq || flags == bcCmpNeq) {
		if flags == bcCmpEq {
			return a.bits == b.bits
		}
		return a.bits != b.bits
	}
	av := vm.bcValDerefValue(a)
	bv := vm.bcValDerefValue(b)
	switch flags {
	case bcCmpEq:
		return ValuesEqual(av, bv)
	case bcCmpNeq:
		return !ValuesEqual(av, bv)
	case bcCmpLt:
		return ValuesLt(av, bv)
	case bcCmpLe:
		return ValuesLe(av, bv)
	case bcCmpGt:
		return ValuesGt(av, bv)
	case bcCmpGe:
		return ValuesGe(av, bv)
	default:
		return false
	}
}

func (vm *VM) bcResolveSwitch(tbl *BCSwitchTable, v bcVal) uint32 {
	var tag uint32
	ok := true
	switch v.kind {
	case bcADT:
		tag = uint32(v.tag)
	case bcBool:
		if v.bits != 0 {
			tag = 1
		}
	case bcInt:
		if v.bits < 0 || v.bits > math.MaxUint32 {
			ok = false
		} else {
			tag = uint32(v.bits)
		}
	default:
		tag, ok = extractSwitchTagChecked(vm.bcValDerefValue(v), vm.Prog.Strings)
	}
	if !ok {
		return tbl.Default
	}
	if tbl.JumpTable != nil {
		if tag >= tbl.MinTag {
			if off := tag - tbl.MinTag; int(off) < len(tbl.JumpTable) {
				return tbl.JumpTable[off]
			}
		}
		return tbl.Default
	}
	if tbl.Sorted {
		lo, hi := 0, len(tbl.Cases)
		for lo < hi {
			mid := int(uint(lo+hi) >> 1)
			mt := tbl.Cases[mid].Tag
			if mt < tag {
				lo = mid + 1
			} else if mt > tag {
				hi = mid
			} else {
				return tbl.Cases[mid].Target
			}
		}
		return tbl.Default
	}
	for i := range tbl.Cases {
		if tbl.Cases[i].Tag == tag {
			return tbl.Cases[i].Target
		}
	}
	return tbl.Default
}

func (vm *VM) bcLoadADTPayloadSlow(v bcVal, expectedTag token.StringID) (bcVal, error) {
	if v.kind == bcADT {
		return bcVal{}, fmt.Errorf("match failure: expected constructor %s, got %s",
			vm.Prog.Strings.String(expectedTag), vm.Prog.Strings.String(v.tag))
	}
	target := vm.bcValDerefValue(v)
	if adt, ok := target.(ADTVal); ok {
		if expectedTag != 0 && adt.Tag != expectedTag {
			return bcVal{}, fmt.Errorf("match failure: expected constructor %s, got %s",
				vm.Prog.Strings.String(expectedTag), adt.TagName)
		}
		if adt.Payload != nil {
			return bcFromValue(adt.Payload), nil
		}
	}
	return bcVal{kind: bcUnit}, nil
}

func (vm *VM) bcSetRecLocal(proto *BCProto, stack []bcVal, bp int, ins BCInstr, bv bcVal) bcVal {
	sym := token.StringID(ins.B)
	if bv.kind == bcBoxed {
		if clos, ok := bv.obj.(*ClosureVal); ok {
			if clos.Proto != nil && clos == clos.Proto.Singleton {
				cloned := *clos
				clos = &cloned
				bv.obj = clos
			}
			clos.SelfSym = sym
			for i := range clos.Captures {
				if clos.Captures[i].Sym == sym && clos.Captures[i].Val == nil {
					clos.Captures[i].Val = clos
				}
			}
			for _, prevSlot := range proto.RecSlots {
				if prevSlot == ins.A {
					continue
				}
				pv := stack[bp+int(prevSlot)]
				if pv.kind != bcBoxed {
					continue
				}
				prevClos, ok := pv.obj.(*ClosureVal)
				if !ok || prevClos == clos || prevClos.SelfSym == token.NoString {
					continue
				}
				filled := false
				for i := range prevClos.Captures {
					if prevClos.Captures[i].Sym == sym {
						if prevClos.Captures[i].Val == nil {
							prevClos.Captures[i].Val = clos
						}
						filled = true
						break
					}
				}
				if !filled && !prevClos.Closed {
					prevClos.BindCapture(sym, clos)
				}
				if !clos.Closed {
					clos.BindCapture(prevClos.SelfSym, prevClos)
				} else {
					for i := range clos.Captures {
						if clos.Captures[i].Sym == prevClos.SelfSym && clos.Captures[i].Val == nil {
							clos.Captures[i].Val = prevClos
							break
						}
					}
				}
			}
		}
	}
	if ins.Flags != 0 {
		bv = bcVal{kind: bcBoxed, obj: &RefCell{Val: vm.bcValDerefValue(bv)}}
	}
	return bv
}

func (vm *VM) bcAllocClosure(cp *BCProto, stack []bcVal, bp int, captures []EnvBinding) bcVal {
	vm.Allocs++
	var capVals []EnvBinding
	if len(cp.Captures) > 0 {
		capVals = make([]EnvBinding, len(cp.Captures))
		for i, spec := range cp.Captures {
			var cv Value
			switch spec.Kind {
			case CaptureLocal:
				cv = vm.bcValToValue(stack[bp+int(spec.Index)])
			case CaptureUpvalue:
				cv = captures[spec.Index].Val
			case CaptureGlobal:
				if int(spec.Sym) < len(vm.globalSlots) {
					cv = vm.globalSlots[spec.Sym]
				}
				if cv == nil {
					cv = vm.Globals[spec.Sym]
				}
			case CaptureForward:
				cv = nil
			}
			capVals[i] = EnvBinding{Sym: spec.Sym, Val: cv}
		}
	}
	return bcVal{
		kind: bcBoxed,
		obj: &ClosureVal{
			Param:    cp.ParamSym,
			Body:     cp.BodyIR,
			Captures: capVals,
			Closed:   cp.Closed,
			Proto:    cp,
		},
	}
}

func (vm *VM) bcSprintf(specs []string, vals []bcVal) bcVal {
	var sb strings.Builder
	sb.Grow(len(specs) * 8)
	for i := range specs {
		sv := vals[i]
		if sv.kind == bcADT {
			appendFormattedValue(&sb, vm.bcADTToValue(sv), specs[i])
		} else {
			appendFormattedBCVal(&sb, sv, specs[i])
		}
	}
	return bcVal{kind: bcBoxed, obj: StringVal{V: sb.String()}}
}

func (vm *VM) bcAllocTuple(vals []bcVal) bcVal {
	vm.Allocs++
	elems := make([]Value, len(vals))
	for i := range vals {
		elems[i] = vm.bcValToValue(bcDerefCell(vals[i]))
	}
	return bcVal{kind: bcBoxed, obj: TupleVal{Elems: elems}}
}

func (vm *VM) bcAllocArray(vals []bcVal) bcVal {
	vm.Allocs++
	elems := make([]Value, len(vals))
	for i := range vals {
		elems[i] = vm.bcValDerefValue(vals[i])
	}
	return bcVal{kind: bcBoxed, obj: &ArrayVal{Elems: elems}}
}

func (vm *VM) bcAllocList(vals []bcVal) bcVal {
	vm.Allocs++
	res := EmptyList
	for i := len(vals) - 1; i >= 0; i-- {
		res = &ListVal{Head: vm.bcValDerefValue(vals[i]), Tail: res}
	}
	return bcVal{kind: bcBoxed, obj: res}
}

func (vm *VM) bcAllocRecord(spec *BCRecordSpec, stack []bcVal, valBase int) (bcVal, int) {
	vm.Allocs++
	n := len(spec.FieldIDs)
	capHint := n
	if spec.HasBase {
		capHint += 4
	}
	rec := NewRecordVal(capHint, spec.Immutable)
	immutable := spec.Immutable
	newSP := valBase
	if spec.HasBase {
		baseVal := vm.bcValDerefValue(stack[valBase-1])
		if baseRec, ok := baseVal.(*RecordVal); ok {
			if !rec.CopyFieldsFrom(baseRec) {
				immutable = false
			}
		}
		for i := 0; i < n; i++ {
			rec.PutFieldInit(spec.FieldIDs[i], spec.FieldNames[i], vm.bcValToValue(bcDerefCell(stack[valBase+i])))
		}
		if len(rec.Fields) > 8 {
			rec.BuildFieldIndex()
		}
		newSP = valBase - 1
	} else {
		for i := 0; i < n; i++ {
			rec.Fields = append(rec.Fields, RecordField{
				ID:   spec.FieldIDs[i],
				Name: spec.FieldNames[i],
				Val:  vm.bcValToValue(bcDerefCell(stack[valBase+i])),
			})
		}
		rec.fieldIdx = spec.FieldIdx
	}
	rec.Immutable = immutable
	return bcVal{kind: bcBoxed, obj: rec}, newSP
}

func (vm *VM) bcLoadRecordField(v bcVal, fID token.StringID, fName string) (bcVal, error) {
	target := vm.bcValDerefValue(v)
	rec, ok := target.(*RecordVal)
	if !ok {
		return bcVal{}, fmt.Errorf("field access on non-record value %v", target)
	}
	if val, exists := rec.GetFieldByID(fID); exists {
		return bcFromValue(val), nil
	}
	if val, exists := rec.GetField(token.NoString, fName); exists {
		return bcFromValue(val), nil
	}
	return bcVal{}, fmt.Errorf("missing record field %q", fName)
}

func (vm *VM) bcStoreArrayElem(valBV, arrBV, idxBV bcVal) error {
	arrVal := vm.bcValDerefValue(arrBV)
	val := vm.bcValDerefValue(valBV)
	arr, okA := arrVal.(*ArrayVal)
	if idxBV.kind == bcBoxed {
		idxBV = bcFromValue(Deref(idxBV.obj))
	}
	if !okA || idxBV.kind != bcInt {
		return fmt.Errorf("array store requires array and int index")
	}
	if !arr.Set(int(idxBV.bits), val) {
		return fmt.Errorf("array index %d out of bounds (len %d)", idxBV.bits, arr.Len())
	}
	return nil
}

func (vm *VM) bcStoreRecordField(recvBV, valBV bcVal, fID token.StringID, fName string) error {
	val := vm.bcValDerefValue(valBV)
	recv := vm.bcValDerefValue(recvBV)
	rec, ok := recv.(*RecordVal)
	if !ok {
		return fmt.Errorf("field mutation on non-record value %v", recv)
	}
	if !rec.SetField(fID, fName, val) {
		return fmt.Errorf("missing record field %q", fName)
	}
	return nil
}

func (vm *VM) handleBCErr(
	stack []bcVal,
	handlers []bcHandler,
	forInts []bcForIntState,
	forIters []bcForIterState,
	finallies []bcFinallyState,
	err error,
) (bool, error, bcCatchResult) {
	fatal := IsFatalRuntimeError(err)
	for len(handlers) > 0 {
		last := len(handlers) - 1
		h := handlers[last]
		handlers = handlers[:last]

		for len(finallies) > h.finallyDepth {
			topF := finallies[len(finallies)-1]
			finallies = finallies[:len(finallies)-1]
			if !fatal && topF.err != nil && IsFatalRuntimeError(topF.err) {
				err = topF.err
				fatal = true
			}
		}

		switch h.kind {
		case bcHandlerDispose:
			if h.bp+int(h.slot) < len(stack) {
				if sv := stack[h.bp+int(h.slot)]; sv.kind == bcBoxed {
					disposeValue(sv.obj)
				}
			}
			continue

		case bcHandlerFinally:
			if fatal {
				if h.disposeFlags == 1 && h.bp+int(h.slot) < len(stack) {
					if sv := stack[h.bp+int(h.slot)]; sv.kind == bcBoxed {
						disposeValue(sv.obj)
					}
				} else if h.disposeFlags == 2 && int(h.slot) < len(h.captures) {
					disposeValue(h.captures[h.slot].Val)
				}
				continue
			}
			forInts = forInts[:h.forIntDepth]
			forIters = forIters[:h.forIterDepth]
			finallies = append(finallies[:h.finallyDepth], bcFinallyState{err: err})
			return true, nil, bcCatchResult{
				handlers:  handlers,
				forInts:   forInts,
				forIters:  forIters,
				finallies: finallies,
				proto:     h.proto,
				captures:  h.captures,
				frameDep:  h.frameDepth,
				bp:        h.bp,
				sp:        h.sp,
				pc:        h.pc,
			}

		case bcHandlerTry:
			if fatal {
				continue
			}
			forInts = forInts[:h.forIntDepth]
			forIters = forIters[:h.forIterDepth]
			finallies = finallies[:h.finallyDepth]
			if h.slot != bcNoSlot {
				stack[h.bp+int(h.slot)] = bcFromValue(vm.extractExceptionValue(err))
			}
			return true, nil, bcCatchResult{
				handlers:  handlers,
				forInts:   forInts,
				forIters:  forIters,
				finallies: finallies,
				proto:     h.proto,
				captures:  h.captures,
				frameDep:  h.frameDepth,
				bp:        h.bp,
				sp:        h.sp,
				pc:        h.pc,
			}
		}
	}
	for len(finallies) > 0 {
		topF := finallies[len(finallies)-1]
		finallies = finallies[:len(finallies)-1]
		if !fatal && topF.err != nil && IsFatalRuntimeError(topF.err) {
			err = topF.err
			fatal = true
		}
	}
	return false, err, bcCatchResult{}
}

// runBytecode executes the compiled entry prototype of vm.bc and commits
// top-level bindings to vm.Globals on normal completion.
func (vm *VM) runBytecode() (Value, error) {
	if vm.bc == nil || vm.bcProg != vm.Prog || vm.bcRoot != vm.Prog.Root || vm.bcInstrLen != len(vm.Prog.Instrs) {
		if vm.bcProg == vm.Prog && vm.bcInstrLen == len(vm.Prog.Instrs) && vm.mutatedFields != nil {
			vm.bc = compileBytecodeWithMeta(vm.Prog, vm.mutatedFields, vm.symNames)
		} else {
			vm.bc = CompileBytecode(vm.Prog)
		}
		vm.bcProg = vm.Prog
		if vm.Prog != nil {
			vm.bcRoot = vm.Prog.Root
			vm.bcInstrLen = len(vm.Prog.Instrs)
		} else {
			vm.bcRoot = 0
			vm.bcInstrLen = 0
		}
	}
	if vm.bc == nil || len(vm.bc.Protos) == 0 {
		return Unit, nil
	}
	vm.syncGlobalSlots()
	return vm.execProto(vm.bc.Protos[0], nil, nil, bcVal{}, true)
}

// execClosure invokes a bytecode-backed ClosureVal with argVal.
func (vm *VM) execClosure(clos *ClosureVal, argVal Value) (Value, error) {
	if vm.inExecProto == 0 {
		vm.syncGlobalSlots()
	}
	return vm.execProto(clos.Proto, clos.Captures, clos, bcFromValue(argVal), false)
}

func nextBCStepCheck(steps, maxSteps int64, hasCtx bool) int64 {
	limit := int64(math.MaxInt64)
	if maxSteps > 0 {
		limit = maxSteps + 1
	}
	if hasCtx {
		var nextCtx int64
		if steps < 1 {
			nextCtx = 1
		} else {
			nextCtx = (steps &^ 1023) + 1024
		}
		if nextCtx < limit {
			limit = nextCtx
		}
	}
	return limit
}

func (vm *VM) execProto(entry *BCProto, entryCaptures []EnvBinding, selfClos *ClosureVal, argVal bcVal, commitGlobals bool) (Value, error) {
	var stackBuf [32]bcVal
	stack := stackBuf[:0]
	var framesBuf [8]bcFrame
	frames := framesBuf[:0]
	var argCopy [8]bcVal
	var handlers []bcHandler
	var forInts []bcForIntState
	var forIters []bcForIterState
	var finallies []bcFinallyState

	vm.inExecProto++
	maxCallDepth := vm.effectiveMaxCallDepth()

	proto := entry
	captures := entryCaptures
	bp := 0
	nLocals := int(proto.MaxLocals)
	if need := nLocals + int(proto.MaxStack) + 8; need > len(stack) {
		stack = growBCStack(stack, need)
	}
	if selfClos != nil && proto.SelfSlot != bcNoSlot {
		stack[int(proto.SelfSlot)] = bcVal{kind: bcBoxed, obj: selfClos}
	}
	if argVal.kind != bcNil && proto.ParamSlot != bcNoSlot {
		stack[int(proto.ParamSlot)] = argVal
	}
	sp := nLocals
	var pc uint32
	code := proto.Code
	consts := proto.Consts

	maxSteps := vm.MaxSteps
	ctx := vm.Ctx
	hasCtx := ctx != nil
	steps := vm.Steps
	stepCheckAt := nextBCStepCheck(steps, maxSteps, hasCtx)
	var ins BCInstr
	var pendingErr error

	for {
		steps++
		if steps >= stepCheckAt {
			if maxSteps > 0 && steps > maxSteps {
				vm.Steps = steps
				pendingErr = fmt.Errorf("%w (limit: %d)", ErrStepLimitExceeded, maxSteps)
				goto handleErrBlock
			}
			if hasCtx {
				if cErr := ctx.Err(); cErr != nil {
					vm.Steps = steps
					pendingErr = fmt.Errorf("%w: %v", ErrExecutionCancelled, cErr)
					goto handleErrBlock
				}
			}
			stepCheckAt = nextBCStepCheck(steps, maxSteps, hasCtx)
		}

		ins = code[pc]
		pc++

		switch ins.Op {
		case OpConst:
			stack[sp] = consts[ins.B]
			sp++

		case OpPushUnit:
			stack[sp] = bcVal{kind: bcUnit}
			sp++

		case OpPop:
			sp--

		case OpDup:
			stack[sp] = stack[sp-1]
			sp++

		case OpGetLocal:
			v := stack[bp+int(ins.A)]
			if v.kind == bcBoxed {
				v = bcDerefBoxedCell(v)
			}
			stack[sp] = v
			sp++

		case OpSetLocal:
			sp--
			stack[bp+int(ins.A)] = stack[sp]

		case OpSetMutLocal:
			sp--
			stack[bp+int(ins.A)] = bcVal{kind: bcBoxed, obj: &RefCell{Val: vm.bcValDerefValue(stack[sp])}}

		case OpSetRecLocal:
			sp--
			stack[bp+int(ins.A)] = vm.bcSetRecLocal(proto, stack, bp, ins, stack[sp])

		case OpGetCapture:
			stack[sp] = bcFromValue(DerefCell(captures[ins.A].Val))
			sp++

		case OpGetGlobal:
			sym := token.StringID(ins.B)
			var v Value
			if int(sym) < len(vm.globalSlots) {
				v = vm.globalSlots[sym]
			}
			if v == nil {
				var ok bool
				v, ok = vm.Globals[sym]
				if !ok {
					pendingErr = fmt.Errorf("unbound identifier %q", vm.Prog.Strings.String(sym))
					goto handleErrBlock
				}
			}
			stack[sp] = bcFromValue(DerefCell(v))
			sp++

		case OpTryLoadQual:
			sym := token.StringID(ins.B)
			shadowed := false
			if ins.A > 0 && int(ins.A-1) < len(proto.QualRecvs) {
				recvSym := proto.QualRecvs[ins.A-1]
				if int(recvSym) < len(vm.globalSlots) && vm.globalSlots[recvSym] != nil {
					shadowed = true
				}
			}
			if !shadowed && int(sym) < len(vm.globalSlots) {
				if v := vm.globalSlots[sym]; v != nil {
					stack[sp] = bcFromValue(Deref(v))
					sp++
					pc = ins.C
				}
			}

		case OpClosure:
			cp := vm.bc.Protos[ins.B]
			if cp.Singleton != nil {
				stack[sp] = bcVal{kind: bcBoxed, obj: cp.Singleton}
				sp++
				continue
			}
			stack[sp] = vm.bcAllocClosure(cp, stack, bp, captures)
			sp++

		case OpCall, OpTailCall:
			nArgs := int(ins.A)
			fnIdx := sp - 1 - nArgs
			fnBV := stack[fnIdx]
			var fnVal Value
			if fnBV.kind == bcBoxed {
				if clos, ok := fnBV.obj.(*ClosureVal); ok {
					fnVal = clos
				} else {
					fnVal = Deref(fnBV.obj)
				}
			} else {
				fnVal = vm.bcValToValue(fnBV)
			}

			// Single-argument fast path for bytecode closures (in-VM frame push / TCO).
			if nArgs == 1 {
				arg := stack[fnIdx+1]
				if arg.kind == bcBoxed {
					arg = bcDerefBoxedCell(arg)
				}
				if clos, ok := fnVal.(*ClosureVal); ok && clos.Proto != nil && vm.CustomEval == nil {
					target := clos.Proto
					if ins.Op == OpTailCall {
						if len(frames) == 0 && commitGlobals {
							commitGlobals = false
							vm.commitTopLevelGlobals(entry, stack)
						}
						nLoc := int(target.MaxLocals)
						if target != proto {
							if need := bp + nLoc + int(target.MaxStack) + 8; need > len(stack) {
								stack = growBCStack(stack, need)
							}
							proto = target
							code = target.Code
							consts = target.Consts
						}
						if target.NeedsLocalClear {
							clear(stack[bp : bp+nLoc])
						}
						if target.SelfSlot != bcNoSlot {
							stack[bp+int(target.SelfSlot)] = bcVal{kind: bcBoxed, obj: clos}
						}
						if target.ParamSlot != bcNoSlot {
							stack[bp+int(target.ParamSlot)] = arg
						}
						captures = clos.Captures
						sp = bp + nLoc
						pc = 0
						continue
					}
					if maxCallDepth > 0 && vm.callDepth+len(frames)+1 > maxCallDepth {
						err := fmt.Errorf("%w (limit: %d)", ErrCallDepthExceeded, maxCallDepth)
						pendingErr = err
						goto handleErrBlock
					}
					frames = append(frames, bcFrame{
						proto:    proto,
						captures: captures,
						pc:       pc,
						bp:       bp,
					})
					newBP := fnIdx
					nLoc := int(target.MaxLocals)
					if need := newBP + nLoc + int(target.MaxStack) + 8; need > len(stack) {
						stack = growBCStack(stack, need)
					}
					if target.NeedsLocalClear {
						clear(stack[newBP : newBP+nLoc])
					}
					if target.SelfSlot != bcNoSlot {
						stack[newBP+int(target.SelfSlot)] = bcVal{kind: bcBoxed, obj: clos}
					}
					if target.ParamSlot != bcNoSlot {
						stack[newBP+int(target.ParamSlot)] = arg
					}
					bp = newBP
					proto = target
					captures = clos.Captures
					code = target.Code
					consts = target.Consts
					sp = newBP + nLoc
					pc = 0
					continue
				}
				prevDepth := vm.callDepth
				vm.callDepth += len(frames)
				vm.Steps = steps
				var res Value
				var err error
				if b, ok := fnVal.(*BuiltinVal); ok && len(b.Args)+1 == b.Arity {
					res, err = vm.callBuiltin1(b, vm.bcValToValue(arg))
				} else {
					res, err = vm.Apply(fnVal, vm.bcValToValue(arg))
				}
				steps = vm.Steps
				stepCheckAt = nextBCStepCheck(steps, maxSteps, hasCtx)
				vm.callDepth = prevDepth
				if err != nil {
					pendingErr = err
					goto handleErrBlock
				}
				stack[fnIdx] = bcFromValue(res)
				sp = fnIdx + 1
				continue
			}

			// Multi-argument direct fast path for curried bytecode closures (`fn p0 -> fn p1 -> ...`)!
			// Avoids intermediate closure allocations and Go recursion completely.
			if clos, ok := fnVal.(*ClosureVal); ok && clos.Proto != nil && clos.Proto.FastArity == nArgs && clos.Proto.FastProto != nil && vm.CustomEval == nil {
				target := clos.Proto.FastProto
				for i := 0; i < nArgs; i++ {
					av := stack[fnIdx+1+i]
					if av.kind == bcBoxed {
						av = bcDerefBoxedCell(av)
					}
					argCopy[i] = av
				}
				if ins.Op == OpTailCall {
					if len(frames) == 0 && commitGlobals {
						commitGlobals = false
						vm.commitTopLevelGlobals(entry, stack)
					}
					nLoc := int(target.MaxLocals)
					if target != proto {
						if need := bp + nLoc + int(target.MaxStack) + 8; need > len(stack) {
							stack = growBCStack(stack, need)
						}
						proto = target
						code = target.Code
						consts = target.Consts
					}
					if target.NeedsLocalClear {
						clear(stack[bp : bp+nLoc])
					}
					if target.SelfSlot != bcNoSlot {
						stack[bp+int(target.SelfSlot)] = bcVal{kind: bcBoxed, obj: clos}
					}
					for i, pSlot := range target.ParamSlots {
						if pSlot != bcNoSlot {
							stack[bp+int(pSlot)] = argCopy[i]
						}
					}
					captures = clos.Captures
					sp = bp + nLoc
					pc = 0
					continue
				}
				if maxCallDepth > 0 && vm.callDepth+len(frames)+1 > maxCallDepth {
					err := fmt.Errorf("%w (limit: %d)", ErrCallDepthExceeded, maxCallDepth)
					pendingErr = err
					goto handleErrBlock
				}
				frames = append(frames, bcFrame{
					proto:    proto,
					captures: captures,
					pc:       pc,
					bp:       bp,
				})
				newBP := fnIdx
				nLoc := int(target.MaxLocals)
				if need := newBP + nLoc + int(target.MaxStack) + 8; need > len(stack) {
					stack = growBCStack(stack, need)
				}
				if target.NeedsLocalClear {
					clear(stack[newBP : newBP+nLoc])
				}
				if target.SelfSlot != bcNoSlot {
					stack[newBP+int(target.SelfSlot)] = bcVal{kind: bcBoxed, obj: clos}
				}
				for i, pSlot := range target.ParamSlots {
					if pSlot != bcNoSlot {
						stack[newBP+int(pSlot)] = argCopy[i]
					}
				}
				bp = newBP
				proto = target
				captures = clos.Captures
				code = target.Code
				consts = target.Consts
				sp = newBP + nLoc
				pc = 0
				continue
			}

			// Multi-arg BuiltinVal fast path (direct argStack push without [4]Value heap escape).
			if b, ok := fnVal.(*BuiltinVal); ok && len(b.Args)+nArgs <= b.Arity {
				total := len(b.Args) + nArgs
				if total == b.Arity {
					argBase := len(vm.argStack)
					need := argBase + total
					if cap(vm.argStack) < need {
						vm.growArgStack(need)
					}
					vm.argStack = vm.argStack[:need]
					argsSlice := vm.argStack[argBase:need:need]
					copied := copy(argsSlice, b.Args)
					for i := 0; i < nArgs; i++ {
						argsSlice[copied+i] = vm.bcValToValue(bcDerefCell(stack[fnIdx+1+i]))
					}
					prevDepth := vm.callDepth
					vm.callDepth += len(frames)
					vm.Steps = steps
					res, err := b.Fn(vm, argsSlice)
					steps = vm.Steps
					stepCheckAt = nextBCStepCheck(steps, maxSteps, hasCtx)
					vm.callDepth = prevDepth
					clear(vm.argStack[argBase:need])
					vm.argStack = vm.argStack[:argBase]
					if err != nil {
						pendingErr = err
						goto handleErrBlock
					}
					stack[fnIdx] = bcFromValue(res)
					sp = fnIdx + 1
					continue
				}
				nextArgs := make([]Value, total)
				copied := copy(nextArgs, b.Args)
				for i := 0; i < nArgs; i++ {
					nextArgs[copied+i] = vm.bcValToValue(bcDerefCell(stack[fnIdx+1+i]))
				}
				stack[fnIdx] = bcVal{kind: bcBoxed, obj: &BuiltinVal{
					Name:  b.Name,
					Arity: b.Arity,
					Args:  nextArgs,
					Fn:    b.Fn,
				}}
				sp = fnIdx + 1
				continue
			}

			// General curried application for nArgs-1 args, then last arg with TCO check.
			cur := fnVal
			var callErr error
			prevDepth := vm.callDepth
			vm.callDepth += len(frames)
			vm.Steps = steps
			for i := 0; i < nArgs-1; i++ {
				cur, callErr = vm.Apply(cur, vm.bcValToValue(bcDerefCell(stack[fnIdx+1+i])))
				if callErr != nil {
					break
				}
			}
			steps = vm.Steps
			stepCheckAt = nextBCStepCheck(steps, maxSteps, hasCtx)
			vm.callDepth = prevDepth
			if callErr != nil {
				pendingErr = callErr
				goto handleErrBlock
			}
			lastArg := bcDerefCell(stack[sp-1])
			cur = Deref(cur)
			if clos, ok := cur.(*ClosureVal); ok && clos.Proto != nil && vm.CustomEval == nil {
				target := clos.Proto
				if ins.Op == OpTailCall {
					if len(frames) == 0 && commitGlobals {
						commitGlobals = false
						vm.commitTopLevelGlobals(entry, stack)
					}
					nLoc := int(target.MaxLocals)
					if need := bp + nLoc + int(target.MaxStack) + 8; need > len(stack) {
						stack = growBCStack(stack, need)
					}
					if target.NeedsLocalClear {
						clear(stack[bp : bp+nLoc])
					}
					if target.SelfSlot != bcNoSlot {
						stack[bp+int(target.SelfSlot)] = bcVal{kind: bcBoxed, obj: clos}
					}
					if target.ParamSlot != bcNoSlot {
						stack[bp+int(target.ParamSlot)] = lastArg
					}
					proto = target
					captures = clos.Captures
					code = target.Code
					consts = target.Consts
					sp = bp + nLoc
					pc = 0
					continue
				}
				if maxCallDepth > 0 && vm.callDepth+len(frames)+1 > maxCallDepth {
					err := fmt.Errorf("%w (limit: %d)", ErrCallDepthExceeded, maxCallDepth)
					pendingErr = err
					goto handleErrBlock
				}
				frames = append(frames, bcFrame{
					proto:    proto,
					captures: captures,
					pc:       pc,
					bp:       bp,
				})
				newBP := fnIdx
				nLoc := int(target.MaxLocals)
				if need := newBP + nLoc + int(target.MaxStack) + 8; need > len(stack) {
					stack = growBCStack(stack, need)
				}
				if target.NeedsLocalClear {
					clear(stack[newBP : newBP+nLoc])
				}
				if target.SelfSlot != bcNoSlot {
					stack[newBP+int(target.SelfSlot)] = bcVal{kind: bcBoxed, obj: clos}
				}
				if target.ParamSlot != bcNoSlot {
					stack[newBP+int(target.ParamSlot)] = lastArg
				}
				bp = newBP
				proto = target
				captures = clos.Captures
				code = target.Code
				consts = target.Consts
				sp = newBP + nLoc
				pc = 0
				continue
			}
			prevDepth = vm.callDepth
			vm.callDepth += len(frames)
			vm.Steps = steps
			res, err := vm.Apply(cur, vm.bcValToValue(lastArg))
			steps = vm.Steps
			stepCheckAt = nextBCStepCheck(steps, maxSteps, hasCtx)
			vm.callDepth = prevDepth
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[fnIdx] = bcFromValue(res)
			sp = fnIdx + 1

		case OpReturn:
			retVal := stack[sp-1]
			if len(frames) == 0 {
				if commitGlobals {
					commitGlobals = false
					vm.commitTopLevelGlobals(entry, stack)
				}
				vm.Steps = steps
				vm.inExecProto--
				return vm.bcValDerefValue(retVal), nil
			}
			caller := frames[len(frames)-1]
			frames = frames[:len(frames)-1]
			stack[bp] = retVal
			sp = bp + 1
			bp = caller.bp
			proto = caller.proto
			captures = caller.captures
			code = proto.Code
			consts = proto.Consts
			pc = caller.pc

		case OpJump:
			pc = ins.B

		case OpJumpIfFalse:
			sp--
			v := stack[sp]
			switch v.kind {
			case bcBool:
				if v.bits == 0 {
					pc = ins.B
				}
			case bcInt:
				if v.bits != 1 {
					pc = ins.B
				}
			default:
				if tag, ok := extractSwitchTagChecked(vm.bcValDerefValue(v), vm.Prog.Strings); !ok || tag != 1 {
					pc = ins.B
				}
			}

		case OpSwitch:
			sp--
			pc = vm.bcResolveSwitch(&proto.Switches[ins.B], stack[sp])

		case OpForIntInit:
			endV := stack[sp-1]
			startV := stack[sp-2]
			sp -= 2
			if startV.kind == bcBoxed {
				startV = bcFromValue(Deref(startV.obj))
			}
			if endV.kind == bcBoxed {
				endV = bcFromValue(Deref(endV.obj))
			}
			if startV.kind != bcInt || endV.kind != bcInt {
				err := fmt.Errorf("type error: '..' range requires int bounds")
				pendingErr = err
				goto handleErrBlock
			}
			downto := ins.Flags != 0
			if (downto && startV.bits < endV.bits) || (!downto && startV.bits > endV.bits) {
				pc = ins.B
				continue
			}
			forInts = append(forInts, bcForIntState{cur: startV.bits, end: endV.bits, downto: downto})
			stack[bp+int(ins.A)] = startV

		case OpForIntStep:
			st := &forInts[len(forInts)-1]
			if st.cur == st.end {
				forInts = forInts[:len(forInts)-1]
				continue
			}
			if st.downto {
				st.cur--
			} else {
				st.cur++
			}
			stack[bp+int(ins.A)] = bcVal{kind: bcInt, bits: st.cur}
			pc = ins.B

		case OpForIterInit:
			sp--
			cVal := bcDerefValue(stack[sp])
			switch c := cVal.(type) {
			case *ListVal:
				if c == nil || c.Empty {
					pc = ins.B
					continue
				}
				forIters = append(forIters, bcForIterState{list: c.Tail})
				stack[bp+int(ins.A)] = bcFromValue(c.Head)
			case *ArrayVal:
				snap := c.Snapshot()
				if len(snap) == 0 {
					pc = ins.B
					continue
				}
				forIters = append(forIters, bcForIterState{arr: snap, arrIdx: 1})
				stack[bp+int(ins.A)] = bcFromValue(snap[0])
			default:
				pc = ins.B
			}

		case OpForIterStep:
			st := &forIters[len(forIters)-1]
			if st.arr != nil {
				if st.arrIdx >= len(st.arr) {
					forIters = forIters[:len(forIters)-1]
					continue
				}
				stack[bp+int(ins.A)] = bcFromValue(st.arr[st.arrIdx])
				st.arrIdx++
				pc = ins.B
			} else {
				if st.list == nil || st.list.Empty {
					forIters = forIters[:len(forIters)-1]
					continue
				}
				stack[bp+int(ins.A)] = bcFromValue(st.list.Head)
				st.list = st.list.Tail
				pc = ins.B
			}

		case OpAdd:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcVal{kind: bcInt, bits: a.bits + b.bits}
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[sp-1] = bcFromFloat(math.Float64frombits(uint64(a.bits)) + math.Float64frombits(uint64(b.bits)))
				continue
			}
			res, err := vm.bcEvalBinarySlow(ir.PrimAdd, ins.Flags, a, b)
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = res

		case OpSub:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcVal{kind: bcInt, bits: a.bits - b.bits}
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[sp-1] = bcFromFloat(math.Float64frombits(uint64(a.bits)) - math.Float64frombits(uint64(b.bits)))
				continue
			}
			res, err := vm.bcEvalBinarySlow(ir.PrimSub, ins.Flags, a, b)
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = res

		case OpMul:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcVal{kind: bcInt, bits: a.bits * b.bits}
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[sp-1] = bcFromFloat(math.Float64frombits(uint64(a.bits)) * math.Float64frombits(uint64(b.bits)))
				continue
			}
			res, err := vm.bcEvalBinarySlow(ir.PrimMul, ins.Flags, a, b)
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = res

		case OpDiv:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt && b.bits != 0 {
				stack[sp-1] = bcVal{kind: bcInt, bits: a.bits / b.bits}
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[sp-1] = bcFromFloat(math.Float64frombits(uint64(a.bits)) / math.Float64frombits(uint64(b.bits)))
				continue
			}
			res, err := vm.bcEvalBinarySlow(ir.PrimDiv, ins.Flags, a, b)
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = res

		case OpMod:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt && b.bits != 0 {
				stack[sp-1] = bcVal{kind: bcInt, bits: a.bits % b.bits}
				continue
			}
			res, err := vm.bcEvalBinarySlow(ir.PrimMod, ins.Flags, a, b)
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = res

		case OpNeg:
			v := stack[sp-1]
			switch v.kind {
			case bcInt:
				stack[sp-1] = bcVal{kind: bcInt, bits: -v.bits}
			case bcFloat:
				stack[sp-1] = bcFromFloat(-math.Float64frombits(uint64(v.bits)))
			default:
				switch nv := bcDerefValue(v).(type) {
				case IntVal:
					stack[sp-1] = bcVal{kind: bcInt, bits: -nv.V}
				case FloatVal:
					stack[sp-1] = bcFromFloat(-nv.V)
				default:
					pendingErr = fmt.Errorf("unary negation requires numeric value")
					goto handleErrBlock
				}
			}

		case OpEq:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcFromBool(a.bits == b.bits)
				continue
			}
			if a.kind == bcBool && b.kind == bcBool {
				stack[sp-1] = bcFromBool(a.bits == b.bits)
				continue
			}
			if a.kind == bcADT && b.kind == bcADT {
				if a.tag != b.tag {
					stack[sp-1] = bcVal{kind: bcBool}
					continue
				}
				if a.payload == bcNil && b.payload == bcNil {
					stack[sp-1] = bcVal{kind: bcBool, bits: 1}
					continue
				}
				if a.payload == bcInt && b.payload == bcInt {
					stack[sp-1] = bcFromBool(a.bits == b.bits)
					continue
				}
				if a.payload == bcBool && b.payload == bcBool {
					stack[sp-1] = bcFromBool(a.bits == b.bits)
					continue
				}
			}
			stack[sp-1] = bcFromBool(ValuesEqual(vm.bcValDerefValue(a), vm.bcValDerefValue(b)))

		case OpNeq:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcFromBool(a.bits != b.bits)
				continue
			}
			if a.kind == bcBool && b.kind == bcBool {
				stack[sp-1] = bcFromBool(a.bits != b.bits)
				continue
			}
			if a.kind == bcADT && b.kind == bcADT {
				if a.tag != b.tag {
					stack[sp-1] = bcVal{kind: bcBool, bits: 1}
					continue
				}
				if a.payload == bcNil && b.payload == bcNil {
					stack[sp-1] = bcVal{kind: bcBool}
					continue
				}
				if a.payload == bcInt && b.payload == bcInt {
					stack[sp-1] = bcFromBool(a.bits != b.bits)
					continue
				}
				if a.payload == bcBool && b.payload == bcBool {
					stack[sp-1] = bcFromBool(a.bits != b.bits)
					continue
				}
			}
			stack[sp-1] = bcFromBool(!ValuesEqual(vm.bcValDerefValue(a), vm.bcValDerefValue(b)))

		case OpLt:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcFromBool(a.bits < b.bits)
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[sp-1] = bcFromBool(math.Float64frombits(uint64(a.bits)) < math.Float64frombits(uint64(b.bits)))
				continue
			}
			stack[sp-1] = bcFromBool(ValuesLt(vm.bcValDerefValue(a), vm.bcValDerefValue(b)))

		case OpLe:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcFromBool(a.bits <= b.bits)
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[sp-1] = bcFromBool(math.Float64frombits(uint64(a.bits)) <= math.Float64frombits(uint64(b.bits)))
				continue
			}
			stack[sp-1] = bcFromBool(ValuesLe(vm.bcValDerefValue(a), vm.bcValDerefValue(b)))

		case OpGt:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcFromBool(a.bits > b.bits)
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[sp-1] = bcFromBool(math.Float64frombits(uint64(a.bits)) > math.Float64frombits(uint64(b.bits)))
				continue
			}
			stack[sp-1] = bcFromBool(ValuesGt(vm.bcValDerefValue(a), vm.bcValDerefValue(b)))

		case OpGe:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt {
				stack[sp-1] = bcFromBool(a.bits >= b.bits)
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[sp-1] = bcFromBool(math.Float64frombits(uint64(a.bits)) >= math.Float64frombits(uint64(b.bits)))
				continue
			}
			stack[sp-1] = bcFromBool(ValuesGe(vm.bcValDerefValue(a), vm.bcValDerefValue(b)))

		case OpAnd:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcBool && b.kind == bcBool {
				stack[sp-1] = bcFromBool(a.bits != 0 && b.bits != 0)
				continue
			}
			res, err := EvalBinaryPrim(ir.PrimAnd, ins.Flags, bcDerefValue(a), bcDerefValue(b))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(res)

		case OpOr:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcBool && b.kind == bcBool {
				stack[sp-1] = bcFromBool(a.bits != 0 || b.bits != 0)
				continue
			}
			res, err := EvalBinaryPrim(ir.PrimOr, ins.Flags, bcDerefValue(a), bcDerefValue(b))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(res)

		case OpNot:
			v := stack[sp-1]
			if v.kind == bcBool {
				if v.bits == 0 {
					stack[sp-1] = bcVal{kind: bcBool, bits: 1}
				} else {
					stack[sp-1] = bcVal{kind: bcBool}
				}
				continue
			}
			bv, ok := bcDerefValue(v).(BoolVal)
			if !ok {
				err := fmt.Errorf("not requires bool")
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromBool(!bv.V)

		case OpCons:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			tail, _ := vm.bcValDerefValue(b).(*ListVal)
			if tail == nil {
				tail = EmptyList
			}
			stack[sp-1] = bcVal{kind: bcBoxed, obj: &ListVal{Head: vm.bcValDerefValue(a), Tail: tail}}

		case OpAppend:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			stack[sp-1] = bcVal{kind: bcBoxed, obj: appendLists(vm.bcValDerefValue(a), vm.bcValDerefValue(b))}

		case OpRange:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			res, err := vm.bcEvalBinarySlow(ir.PrimRange, ins.Flags, a, b)
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = res

		case OpSprintf:
			specs := proto.Formats[ins.B]
			base := sp - len(specs)
			stack[base] = vm.bcSprintf(specs, stack[base:sp])
			sp = base + 1

		case OpAllocTuple:
			base := sp - int(ins.A)
			stack[base] = vm.bcAllocTuple(stack[base:sp])
			sp = base + 1

		case OpAllocArray:
			base := sp - int(ins.A)
			stack[base] = vm.bcAllocArray(stack[base:sp])
			sp = base + 1

		case OpAllocList:
			base := sp - int(ins.A)
			stack[base] = vm.bcAllocList(stack[base:sp])
			sp = base + 1

		case OpAllocRecord:
			spec := &proto.Records[ins.B]
			recVal, newSP := vm.bcAllocRecord(spec, stack, sp-len(spec.FieldIDs))
			stack[newSP] = recVal
			sp = newSP + 1

		case OpAllocADT:
			vm.Allocs++
			tag := token.StringID(ins.B)
			if vm.Prog != nil && vm.Prog.Strings != nil && tag != token.NoString {
				if ins.Flags != 0 {
					sp--
					p := stack[sp]
					if p.kind == bcBoxed {
						p = bcDerefBoxedCell(p)
					}
					if p.kind == bcADT {
						stack[sp] = bcVal{
							kind:    bcADT,
							payload: bcBoxed,
							tag:     tag,
							obj:     vm.bcADTToValue(p),
						}
					} else {
						stack[sp] = bcVal{
							kind:    bcADT,
							payload: p.kind,
							tag:     tag,
							bits:    p.bits,
							obj:     p.obj,
						}
					}
				} else {
					stack[sp] = bcVal{
						kind: bcADT,
						tag:  tag,
					}
				}
				sp++
				continue
			}
			var payload Value
			if ins.Flags != 0 {
				sp--
				payload = vm.bcValToValue(bcDerefCell(stack[sp]))
			}
			stack[sp] = bcVal{
				kind: bcBoxed,
				obj: ADTVal{
					Tag:     tag,
					TagName: proto.Strings[ins.C],
					Payload: payload,
				},
			}
			sp++

		case OpLoadTupleElem:
			target := vm.bcValDerefValue(stack[sp-1])
			tup, ok := target.(TupleVal)
			if !ok || int(ins.A) >= len(tup.Elems) {
				err := fmt.Errorf("tuple element index %d out of bounds", ins.A)
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(tup.Elems[ins.A])

		case OpLoadRecordField:
			val, err := vm.bcLoadRecordField(stack[sp-1], token.StringID(ins.B), proto.Strings[ins.C])
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = val

		case OpLoadADTTag:
			v := stack[sp-1]
			if v.kind == bcADT {
				stack[sp-1] = bcVal{kind: bcInt, bits: int64(v.tag)}
			} else if adt, ok := vm.bcValDerefValue(v).(ADTVal); ok {
				stack[sp-1] = bcVal{kind: bcInt, bits: int64(adt.Tag)}
			} else {
				stack[sp-1] = bcVal{kind: bcInt, bits: 0}
			}

		case OpLoadADTPayload:
			v := stack[sp-1]
			if v.kind == bcADT && (ins.B == 0 || v.tag == token.StringID(ins.B)) {
				if v.payload != bcNil {
					stack[sp-1] = bcVal{kind: v.payload, bits: v.bits, obj: v.obj}
					if ins.Flags != 0 {
						pc = ins.C
					}
					continue
				}
				if ins.Flags != 0 {
					sp--
					continue
				}
				stack[sp-1] = bcVal{kind: bcUnit}
				if ins.Flags != 0 {
					pc = ins.C
				}
				continue
			}
			target := vm.bcValDerefValue(v)
			if adt, ok := target.(ADTVal); ok {
				if ins.B != 0 && adt.Tag != token.StringID(ins.B) {
					err := fmt.Errorf("match failure: expected constructor %s, got %s",
						vm.Prog.Strings.String(token.StringID(ins.B)), adt.TagName)
					pendingErr = err
					goto handleErrBlock
				}
				if adt.Payload != nil {
					stack[sp-1] = bcFromValue(adt.Payload)
					if ins.Flags != 0 {
						pc = ins.C
					}
					continue
				}
				if ins.Flags != 0 {
					sp--
					continue
				}
			}
			stack[sp-1] = bcVal{kind: bcUnit}
			if ins.Flags != 0 {
				pc = ins.C
			}

		case OpLoadListIsEmpty:
			if lv, ok := bcDerefValue(stack[sp-1]).(*ListVal); ok && (lv == nil || lv.Empty) {
				stack[sp-1] = bcVal{kind: bcInt, bits: 1}
			} else {
				stack[sp-1] = bcVal{kind: bcInt, bits: 0}
			}

		case OpLoadListHead:
			if lv, ok := bcDerefValue(stack[sp-1]).(*ListVal); ok && lv != nil && !lv.Empty {
				stack[sp-1] = bcFromValue(lv.Head)
				continue
			}
			err := fmt.Errorf("head of empty list")
			pendingErr = err
			goto handleErrBlock

		case OpLoadListTail:
			if lv, ok := bcDerefValue(stack[sp-1]).(*ListVal); ok && lv != nil && !lv.Empty {
				if lv.Tail == nil {
					stack[sp-1] = bcVal{kind: bcBoxed, obj: EmptyList}
				} else {
					stack[sp-1] = bcVal{kind: bcBoxed, obj: lv.Tail}
				}
			} else {
				stack[sp-1] = bcVal{kind: bcBoxed, obj: EmptyList}
			}

		case OpStoreLocalDirect:
			v := stack[sp-1]
			if v.kind == bcBoxed {
				v = bcDerefBoxedCell(v)
			}
			stack[bp+int(ins.A)] = v
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpStoreLocalDirectPop:
			sp--
			v := stack[sp]
			if v.kind == bcBoxed {
				v = bcDerefBoxedCell(v)
			}
			stack[bp+int(ins.A)] = v

		case OpStoreLocalVar:
			val := vm.bcValDerefValue(stack[sp-1])
			slot := bp + int(ins.A)
			if stack[slot].kind == bcBoxed {
				if cell, ok := stack[slot].obj.(*RefCell); ok {
					cell.Set(val)
					stack[sp-1] = bcVal{kind: bcUnit}
					continue
				}
			}
			stack[slot] = bcVal{kind: bcBoxed, obj: &RefCell{Val: val}}
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpStoreCaptureVar:
			val := vm.bcValDerefValue(stack[sp-1])
			if cell, ok := captures[ins.A].Val.(*RefCell); ok {
				cell.Set(val)
			}
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpStoreGlobalVar:
			val := vm.bcValDerefValue(stack[sp-1])
			sym := token.StringID(ins.B)
			var existing Value
			if int(sym) < len(vm.globalSlots) {
				existing = vm.globalSlots[sym]
			} else {
				existing = vm.Globals[sym]
			}
			if cell, ok := existing.(*RefCell); ok {
				cell.Set(val)
				stack[sp-1] = bcVal{kind: bcUnit}
				continue
			}
			vm.setGlobalSlot(sym, &RefCell{Val: val})
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpStoreArrayElem:
			err := vm.bcStoreArrayElem(stack[sp-3], stack[sp-2], stack[sp-1])
			sp -= 2
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpStoreRecordField:
			err := vm.bcStoreRecordField(stack[sp-2], stack[sp-1], token.StringID(ins.B), proto.Strings[ins.C])
			sp--
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpPushTry:
			handlers = append(handlers, bcHandler{
				kind:         bcHandlerTry,
				frameDepth:   len(frames),
				bp:           bp,
				sp:           sp,
				pc:           ins.B,
				slot:         ins.A,
				forIntDepth:  len(forInts),
				forIterDepth: len(forIters),
				finallyDepth: len(finallies),
				proto:        proto,
				captures:     captures,
			})

		case OpPopTry:
			handlers = handlers[:len(handlers)-1]

		case OpPushFinally:
			handlers = append(handlers, bcHandler{
				kind:         bcHandlerFinally,
				frameDepth:   len(frames),
				bp:           bp,
				sp:           sp,
				pc:           ins.B,
				slot:         ins.A,
				disposeFlags: ins.Flags,
				forIntDepth:  len(forInts),
				forIterDepth: len(forIters),
				finallyDepth: len(finallies),
				proto:        proto,
				captures:     captures,
			})

		case OpEnterFinallyNormal:
			handlers = handlers[:len(handlers)-1]
			sp--
			finallies = append(finallies, bcFinallyState{val: stack[sp]})

		case OpEndFinally:
			sp--
			cleanupVal := stack[sp]
			switch ins.Flags {
			case 1:
				if sv := stack[bp+int(ins.A)]; sv.kind == bcBoxed {
					disposeValue(sv.obj)
				}
			case 2:
				disposeValue(captures[ins.A].Val)
			case 3:
				if cleanupVal.kind == bcBoxed {
					disposeValue(cleanupVal.obj)
				}
			}
			fs := finallies[len(finallies)-1]
			finallies = finallies[:len(finallies)-1]
			if fs.err != nil {
				pendingErr = fs.err
				goto handleErrBlock
			}
			stack[sp] = fs.val
			sp++

		case OpPushDispose:
			handlers = append(handlers, bcHandler{
				kind:         bcHandlerDispose,
				frameDepth:   len(frames),
				bp:           bp,
				sp:           sp,
				slot:         ins.A,
				forIntDepth:  len(forInts),
				forIterDepth: len(forIters),
				finallyDepth: len(finallies),
				proto:        proto,
				captures:     captures,
			})

		case OpPopDispose:
			handlers = handlers[:len(handlers)-1]
			if sv := stack[bp+int(ins.A)]; sv.kind == bcBoxed {
				disposeValue(sv.obj)
			}

		case OpRaise:
			sp--
			pendingErr = NewRaisedException(vm.bcValToValue(stack[sp]))
			goto handleErrBlock

		case OpBinOpLocals, OpBinOpLocalConst:
			a := stack[bp+int(ins.A)]
			if a.kind == bcBoxed {
				a = bcDerefBoxedCell(a)
			}
			var b bcVal
			if ins.Op == OpBinOpLocalConst {
				b = consts[ins.B]
			} else {
				b = stack[bp+int(ins.B)]
				if b.kind == bcBoxed {
					b = bcDerefBoxedCell(b)
				}
			}
			binKind := ins.Flags & 3
			if a.kind == bcInt && b.kind == bcInt {
				var r int64
				switch binKind {
				case bcBinAdd:
					r = a.bits + b.bits
				case bcBinSub:
					r = a.bits - b.bits
				default:
					r = a.bits * b.bits
				}
				stack[sp] = bcVal{kind: bcInt, bits: r}
				sp++
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				fa := math.Float64frombits(uint64(a.bits))
				fb := math.Float64frombits(uint64(b.bits))
				var r float64
				switch binKind {
				case bcBinAdd:
					r = fa + fb
				case bcBinSub:
					r = fa - fb
				default:
					r = fa * fb
				}
				stack[sp] = bcFromFloat(r)
				sp++
				continue
			}
			subOp := ir.PrimAdd
			if binKind == bcBinSub {
				subOp = ir.PrimSub
			} else if binKind == bcBinMul {
				subOp = ir.PrimMul
			}
			res, err := vm.bcEvalBinarySlow(subOp, ins.Flags>>2, a, b)
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp] = res
			sp++

		case OpAddLocalsToLocal:
			a := stack[bp+int(ins.B)]
			if a.kind == bcBoxed {
				a = bcDerefBoxedCell(a)
			}
			b := stack[bp+int(ins.C)]
			if b.kind == bcBoxed {
				b = bcDerefBoxedCell(b)
			}
			if a.kind == bcInt && b.kind == bcInt {
				stack[bp+int(ins.A)] = bcVal{kind: bcInt, bits: a.bits + b.bits}
				continue
			}
			if a.kind == bcFloat && b.kind == bcFloat {
				stack[bp+int(ins.A)] = bcFromFloat(math.Float64frombits(uint64(a.bits)) + math.Float64frombits(uint64(b.bits)))
				continue
			}
			res, err := vm.bcEvalBinarySlow(ir.PrimAdd, ins.Flags, a, b)
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[bp+int(ins.A)] = res

		case OpCmpLocalConstJumpFalse, OpCmpLocalsJumpFalse:
			a := stack[bp+int(ins.A)]
			if a.kind == bcBoxed {
				a = bcDerefBoxedCell(a)
			}
			var b bcVal
			if ins.Op == OpCmpLocalConstJumpFalse {
				b = consts[ins.B]
			} else {
				b = stack[bp+int(ins.B)]
				if b.kind == bcBoxed {
					b = bcDerefBoxedCell(b)
				}
			}
			var cond bool
			if a.kind == bcInt && b.kind == bcInt {
				switch ins.Flags {
				case bcCmpEq:
					cond = a.bits == b.bits
				case bcCmpNeq:
					cond = a.bits != b.bits
				case bcCmpLt:
					cond = a.bits < b.bits
				case bcCmpLe:
					cond = a.bits <= b.bits
				case bcCmpGt:
					cond = a.bits > b.bits
				case bcCmpGe:
					cond = a.bits >= b.bits
				}
			} else {
				cond = vm.bcEvalCmpSlow(ins.Flags, a, b)
			}
			if !cond {
				pc = ins.C
			}

		case OpSwitchLocal:
			v := stack[bp+int(ins.A)]
			if v.kind == bcBoxed {
				v = bcDerefBoxedCell(v)
			}
			pc = vm.bcResolveSwitch(&proto.Switches[ins.B], v)

		case OpLoadADTPayloadToLocal:
			v := stack[bp+int(ins.A)]
			if v.kind == bcBoxed {
				v = bcDerefBoxedCell(v)
			}
			if v.kind == bcADT && (ins.B == 0 || v.tag == token.StringID(ins.B)) {
				if v.payload != bcNil {
					stack[bp+int(ins.C)] = bcVal{kind: v.payload, bits: v.bits, obj: v.obj}
				} else {
					stack[bp+int(ins.C)] = bcVal{kind: bcUnit}
				}
				continue
			}
			res, err := vm.bcLoadADTPayloadSlow(v, token.StringID(ins.B))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[bp+int(ins.C)] = res
		}
		continue

	handleErrBlock:
		{
			vm.Steps = steps
			caught, outErr, res := vm.handleBCErr(stack, handlers, forInts, forIters, finallies, pendingErr)
			steps = vm.Steps
			stepCheckAt = nextBCStepCheck(steps, maxSteps, hasCtx)
			if !caught {
				vm.inExecProto--
				return nil, outErr
			}
			frames = frames[:res.frameDep]
			handlers = res.handlers
			forInts = res.forInts
			forIters = res.forIters
			finallies = res.finallies
			proto = res.proto
			captures = res.captures
			code = proto.Code
			consts = proto.Consts
			bp = res.bp
			sp = res.sp
			pc = res.pc
		}
	}
}
