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
			val := bcToValue(sv)
			if tls.Mutable {
				if _, isCell := val.(*RefCell); !isCell {
					val = &RefCell{Val: DerefCell(val)}
				}
			}
			vm.setGlobalSlot(tls.Sym, val)
		}
	}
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
			stack[bp+int(ins.A)] = bcVal{kind: bcBoxed, obj: &RefCell{Val: bcDerefValue(stack[sp])}}

		case OpSetRecLocal:
			sp--
			bv := stack[sp]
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
				bv = bcVal{kind: bcBoxed, obj: &RefCell{Val: bcDerefValue(bv)}}
			}
			stack[bp+int(ins.A)] = bv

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
			vm.Allocs++
			var capVals []EnvBinding
			if len(cp.Captures) > 0 {
				capVals = make([]EnvBinding, len(cp.Captures))
				for i, spec := range cp.Captures {
					var cv Value
					switch spec.Kind {
					case CaptureLocal:
						cv = bcToValue(stack[bp+int(spec.Index)])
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
			stack[sp] = bcVal{
				kind: bcBoxed,
				obj: &ClosureVal{
					Param:    cp.ParamSym,
					Body:     cp.BodyIR,
					Captures: capVals,
					Closed:   cp.Closed,
					Proto:    cp,
				},
			}
			sp++

		case OpCall, OpTailCall:
			nArgs := int(ins.A)
			fnIdx := sp - 1 - nArgs
			fnBV := stack[fnIdx]
			var fnVal Value
			if fnBV.kind == bcBoxed {
				fnVal = Deref(fnBV.obj)
			} else {
				fnVal = bcToValue(fnBV)
			}

			// Single-argument fast path for bytecode closures (in-VM frame push / TCO).
			if nArgs == 1 {
				arg := bcDerefCell(stack[fnIdx+1])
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
						clear(stack[bp : bp+nLoc])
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
					for i := 0; i < nLoc; i++ {
						stack[newBP+i] = bcVal{}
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
					res, err = vm.callBuiltin1(b, bcToValue(arg))
				} else {
					res, err = vm.Apply(fnVal, bcToValue(arg))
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
				var argCopy [4]bcVal
				for i := 0; i < nArgs; i++ {
					argCopy[i] = bcDerefCell(stack[fnIdx+1+i])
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
					clear(stack[bp : bp+nLoc])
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
				for i := 0; i < nLoc; i++ {
					stack[newBP+i] = bcVal{}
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
						argsSlice[copied+i] = bcToValue(bcDerefCell(stack[fnIdx+1+i]))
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
					nextArgs[copied+i] = bcToValue(bcDerefCell(stack[fnIdx+1+i]))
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
				cur, callErr = vm.Apply(cur, bcToValue(bcDerefCell(stack[fnIdx+1+i])))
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
					for i := 0; i < nLoc; i++ {
						stack[bp+i] = bcVal{}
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
				for i := 0; i < nLoc; i++ {
					stack[newBP+i] = bcVal{}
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
			res, err := vm.Apply(cur, bcToValue(lastArg))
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
				return bcDerefValue(retVal), nil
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
				if tag, ok := extractSwitchTagChecked(bcDerefValue(v), vm.Prog.Strings); !ok || tag != 1 {
					pc = ins.B
				}
			}

		case OpSwitch:
			sp--
			v := stack[sp]
			var tag uint32
			ok := true
			switch v.kind {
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
				tag, ok = extractSwitchTagChecked(bcDerefValue(v), vm.Prog.Strings)
			}
			tbl := &proto.Switches[ins.B]
			target := tbl.Default
			if ok {
				if tbl.JumpTable != nil {
					if tag >= tbl.MinTag {
						if off := tag - tbl.MinTag; int(off) < len(tbl.JumpTable) {
							target = tbl.JumpTable[off]
						}
					}
				} else if tbl.Sorted {
					lo, hi := 0, len(tbl.Cases)
					for lo < hi {
						mid := int(uint(lo+hi) >> 1)
						mt := tbl.Cases[mid].Tag
						if mt < tag {
							lo = mid + 1
						} else if mt > tag {
							hi = mid
						} else {
							target = tbl.Cases[mid].Target
							break
						}
					}
				} else {
					for i := range tbl.Cases {
						if tbl.Cases[i].Tag == tag {
							target = tbl.Cases[i].Target
							break
						}
					}
				}
			}
			pc = target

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
			res, err := EvalBinaryPrim(ir.PrimAdd, ins.Flags, bcDerefValue(a), bcDerefValue(b))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(res)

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
			res, err := EvalBinaryPrim(ir.PrimSub, ins.Flags, bcDerefValue(a), bcDerefValue(b))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(res)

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
			res, err := EvalBinaryPrim(ir.PrimMul, ins.Flags, bcDerefValue(a), bcDerefValue(b))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(res)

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
			res, err := EvalBinaryPrim(ir.PrimDiv, ins.Flags, bcDerefValue(a), bcDerefValue(b))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(res)

		case OpMod:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			if a.kind == bcInt && b.kind == bcInt && b.bits != 0 {
				stack[sp-1] = bcVal{kind: bcInt, bits: a.bits % b.bits}
				continue
			}
			res, err := EvalBinaryPrim(ir.PrimMod, ins.Flags, bcDerefValue(a), bcDerefValue(b))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(res)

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
			stack[sp-1] = bcFromBool(ValuesEqual(bcDerefValue(a), bcDerefValue(b)))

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
			stack[sp-1] = bcFromBool(!ValuesEqual(bcDerefValue(a), bcDerefValue(b)))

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
			stack[sp-1] = bcFromBool(ValuesLt(bcDerefValue(a), bcDerefValue(b)))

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
			stack[sp-1] = bcFromBool(ValuesLe(bcDerefValue(a), bcDerefValue(b)))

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
			stack[sp-1] = bcFromBool(ValuesGt(bcDerefValue(a), bcDerefValue(b)))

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
			stack[sp-1] = bcFromBool(ValuesGe(bcDerefValue(a), bcDerefValue(b)))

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
			tail, _ := bcDerefValue(b).(*ListVal)
			if tail == nil {
				tail = EmptyList
			}
			stack[sp-1] = bcVal{kind: bcBoxed, obj: &ListVal{Head: bcDerefValue(a), Tail: tail}}

		case OpAppend:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			stack[sp-1] = bcVal{kind: bcBoxed, obj: appendLists(bcDerefValue(a), bcDerefValue(b))}

		case OpRange:
			b := stack[sp-1]
			a := stack[sp-2]
			sp--
			res, err := EvalBinaryPrim(ir.PrimRange, ins.Flags, bcDerefValue(a), bcDerefValue(b))
			if err != nil {
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcVal{kind: bcBoxed, obj: res}

		case OpSprintf:
			specs := proto.Formats[ins.B]
			n := len(specs)
			base := sp - n
			var sb strings.Builder
			sb.Grow(n * 8)
			for i := 0; i < n; i++ {
				appendFormattedBCVal(&sb, stack[base+i], specs[i])
			}
			sp = base
			stack[sp] = bcVal{kind: bcBoxed, obj: StringVal{V: sb.String()}}
			sp++

		case OpAllocTuple:
			vm.Allocs++
			n := int(ins.A)
			base := sp - n
			elems := make([]Value, n)
			for i := 0; i < n; i++ {
				elems[i] = bcToValue(bcDerefCell(stack[base+i]))
			}
			sp = base
			stack[sp] = bcVal{kind: bcBoxed, obj: TupleVal{Elems: elems}}
			sp++

		case OpAllocArray:
			vm.Allocs++
			n := int(ins.A)
			base := sp - n
			elems := make([]Value, n)
			for i := 0; i < n; i++ {
				elems[i] = bcDerefValue(stack[base+i])
			}
			sp = base
			stack[sp] = bcVal{kind: bcBoxed, obj: &ArrayVal{Elems: elems}}
			sp++

		case OpAllocList:
			vm.Allocs++
			n := int(ins.A)
			base := sp - n
			res := EmptyList
			for i := n - 1; i >= 0; i-- {
				res = &ListVal{Head: bcDerefValue(stack[base+i]), Tail: res}
			}
			sp = base
			stack[sp] = bcVal{kind: bcBoxed, obj: res}
			sp++

		case OpAllocRecord:
			vm.Allocs++
			spec := &proto.Records[ins.B]
			n := len(spec.FieldIDs)
			capHint := n
			if spec.HasBase {
				capHint += 4
			}
			rec := NewRecordVal(capHint, spec.Immutable)
			immutable := spec.Immutable
			valBase := sp - n
			if spec.HasBase {
				baseVal := bcDerefValue(stack[valBase-1])
				if baseRec, ok := baseVal.(*RecordVal); ok {
					if !rec.CopyFieldsFrom(baseRec) {
						immutable = false
					}
				}
				for i := 0; i < n; i++ {
					rec.PutFieldInit(spec.FieldIDs[i], spec.FieldNames[i], bcToValue(bcDerefCell(stack[valBase+i])))
				}
				if len(rec.Fields) > 8 {
					rec.BuildFieldIndex()
				}
				sp = valBase - 1
			} else {
				for i := 0; i < n; i++ {
					rec.Fields = append(rec.Fields, RecordField{
						ID:   spec.FieldIDs[i],
						Name: spec.FieldNames[i],
						Val:  bcToValue(bcDerefCell(stack[valBase+i])),
					})
				}
				rec.fieldIdx = spec.FieldIdx
				sp = valBase
			}
			rec.Immutable = immutable
			stack[sp] = bcVal{kind: bcBoxed, obj: rec}
			sp++

		case OpAllocADT:
			vm.Allocs++
			var payload Value
			if ins.Flags != 0 {
				sp--
				payload = bcToValue(bcDerefCell(stack[sp]))
			}
			stack[sp] = bcVal{
				kind: bcBoxed,
				obj: ADTVal{
					Tag:     token.StringID(ins.B),
					TagName: proto.Strings[ins.C],
					Payload: payload,
				},
			}
			sp++

		case OpLoadTupleElem:
			target := bcDerefValue(stack[sp-1])
			tup, ok := target.(TupleVal)
			if !ok || int(ins.A) >= len(tup.Elems) {
				err := fmt.Errorf("tuple element index %d out of bounds", ins.A)
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcFromValue(tup.Elems[ins.A])

		case OpLoadRecordField:
			target := bcDerefValue(stack[sp-1])
			rec, ok := target.(*RecordVal)
			if !ok {
				err := fmt.Errorf("field access on non-record value %v", target)
				pendingErr = err
				goto handleErrBlock
			}
			fID := token.StringID(ins.B)
			if v, exists := rec.GetFieldByID(fID); exists {
				stack[sp-1] = bcFromValue(v)
				continue
			}
			fName := proto.Strings[ins.C]
			if v, exists := rec.GetField(token.NoString, fName); exists {
				stack[sp-1] = bcFromValue(v)
				continue
			}
			err := fmt.Errorf("missing record field %q", fName)
			pendingErr = err
			goto handleErrBlock

		case OpLoadADTTag:
			if adt, ok := bcDerefValue(stack[sp-1]).(ADTVal); ok {
				stack[sp-1] = bcVal{kind: bcInt, bits: int64(adt.Tag)}
			} else {
				stack[sp-1] = bcVal{kind: bcInt, bits: 0}
			}

		case OpLoadADTPayload:
			target := bcDerefValue(stack[sp-1])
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
			stack[bp+int(ins.A)] = bcDerefCell(stack[sp-1])
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpStoreLocalVar:
			val := bcDerefValue(stack[sp-1])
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
			val := bcDerefValue(stack[sp-1])
			if cell, ok := captures[ins.A].Val.(*RefCell); ok {
				cell.Set(val)
			}
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpStoreGlobalVar:
			val := bcDerefValue(stack[sp-1])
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
			idxBV := stack[sp-1]
			arrVal := bcDerefValue(stack[sp-2])
			val := bcDerefValue(stack[sp-3])
			sp -= 2
			arr, okA := arrVal.(*ArrayVal)
			if idxBV.kind == bcBoxed {
				idxBV = bcFromValue(Deref(idxBV.obj))
			}
			if !okA || idxBV.kind != bcInt {
				err := fmt.Errorf("array store requires array and int index")
				pendingErr = err
				goto handleErrBlock
			}
			if !arr.Set(int(idxBV.bits), val) {
				err := fmt.Errorf("array index %d out of bounds (len %d)", idxBV.bits, arr.Len())
				pendingErr = err
				goto handleErrBlock
			}
			stack[sp-1] = bcVal{kind: bcUnit}

		case OpStoreRecordField:
			val := bcDerefValue(stack[sp-1])
			recv := bcDerefValue(stack[sp-2])
			sp--
			rec, ok := recv.(*RecordVal)
			if !ok {
				err := fmt.Errorf("field mutation on non-record value %v", recv)
				pendingErr = err
				goto handleErrBlock
			}
			fID := token.StringID(ins.B)
			fName := proto.Strings[ins.C]
			if !rec.SetField(fID, fName, val) {
				err := fmt.Errorf("missing record field %q", fName)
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
			pendingErr = NewRaisedException(bcToValue(stack[sp]))
			goto handleErrBlock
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
