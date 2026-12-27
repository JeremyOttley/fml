package stdlib

import (
	"fmt"
	"math"

	"fml/internal/runtime"
)

func checkSeqCtx(execVM *runtime.VM) error {
	if execVM != nil && execVM.Ctx != nil {
		select {
		case <-execVM.Ctx.Done():
			return runtime.ErrExecutionCancelled
		default:
		}
	}
	return nil
}

// SeqStep advances an active lazy sequence iterator using the consumer's active VM.
type SeqStep func(execVM *runtime.VM) (runtime.Value, bool, error)

// SeqIter is a pull-based lazy iterator factory `func(execVM *runtime.VM) SeqStep`.
// It runs as a closure state machine without per-element goroutines or channels.
// Call `next(execVM)` to get each value, and stop calling it when finished.
type SeqIter func(execVM *runtime.VM) SeqStep

func formatSeqPayload(any) string { return "<seq>" }

func wrapSeq(iter SeqIter) *runtime.NativeVal {
	return &runtime.NativeVal{
		Kind:    "Seq",
		Payload: iter,
		Format:  formatSeqPayload,
	}
}

func unwrapSeq(v runtime.Value) (SeqIter, error) {
	v = runtime.Deref(v)
	if nv, ok := v.(*runtime.NativeVal); ok {
		if it, ok := nv.Payload.(SeqIter); ok {
			return it, nil
		}
	}
	if lv, ok := v.(*runtime.ListVal); ok {
		return func(_ *runtime.VM) SeqStep {
			curr := lv
			return func(_ *runtime.VM) (runtime.Value, bool, error) {
				if curr == nil || curr.Empty {
					return nil, false, nil
				}
				val := curr.Head
				curr = curr.Tail
				return val, true, nil
			}
		}, nil
	}
	if av, ok := v.(*runtime.ArrayVal); ok {
		n := av.Len()
		return func(_ *runtime.VM) SeqStep {
			idx := 0
			return func(_ *runtime.VM) (runtime.Value, bool, error) {
				if idx >= n {
					return nil, false, nil
				}
				val, ok := av.Get(idx)
				if !ok {
					return nil, false, nil
				}
				idx++
				return val, true, nil
			}
		}, nil
	}
	return nil, fmt.Errorf("expected Seq, List, or Array value, got %v", v)
}

// RegisterSeq registers the lazy `Seq` module in vm.
func RegisterSeq(vm *runtime.VM) {
	seqInit := &runtime.BuiltinVal{
		Name:  "Seq.init",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			count, err := expectInt("Seq.init", args[0])
			if err != nil {
				return nil, err
			}
			fn := runtime.Deref(args[1])
			return wrapSeq(func(_ *runtime.VM) SeqStep {
				idx := int64(0)
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					if err := checkSeqCtx(execVM); err != nil {
						return nil, false, err
					}
					if idx >= count {
						return nil, false, nil
					}
					cur := idx
					idx++
					res, err := execVM.Apply(fn, runtime.IntVal{V: cur})
					return res, err == nil, err
				}
			}), nil
		},
	}

	seqInitInfinite := &runtime.BuiltinVal{
		Name:  "Seq.initInfinite",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			return wrapSeq(func(_ *runtime.VM) SeqStep {
				idx := int64(0)
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					if err := checkSeqCtx(execVM); err != nil {
						return nil, false, err
					}
					cur := idx
					idx++
					res, err := execVM.Apply(fn, runtime.IntVal{V: cur})
					return res, err == nil, err
				}
			}), nil
		},
	}

	seqMap := &runtime.BuiltinVal{
		Name:  "Seq.map",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			srcIter, err := unwrapSeq(args[1])
			if err != nil {
				return nil, err
			}
			return wrapSeq(func(initVM *runtime.VM) SeqStep {
				next := srcIter(initVM)
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					elem, ok, err := next(execVM)
					if !ok || err != nil {
						return nil, ok, err
					}
					mapped, err := execVM.Apply(fn, elem)
					return mapped, err == nil, err
				}
			}), nil
		},
	}

	seqFilter := &runtime.BuiltinVal{
		Name:  "Seq.filter",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			srcIter, err := unwrapSeq(args[1])
			if err != nil {
				return nil, err
			}
			return wrapSeq(func(initVM *runtime.VM) SeqStep {
				next := srcIter(initVM)
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					for {
						if err := checkSeqCtx(execVM); err != nil {
							return nil, false, err
						}
						elem, ok, err := next(execVM)
						if !ok || err != nil {
							return nil, ok, err
						}
						keepVal, err := execVM.Apply(pred, elem)
						if err != nil {
							return nil, false, err
						}
						if bv, ok := runtime.Deref(keepVal).(runtime.BoolVal); ok && bv.V {
							return elem, true, nil
						}
					}
				}
			}), nil
		},
	}

	seqTake := &runtime.BuiltinVal{
		Name:  "Seq.take",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			limit, err := expectInt("Seq.take", args[0])
			if err != nil {
				return nil, err
			}
			srcIter, err := unwrapSeq(args[1])
			if err != nil {
				return nil, err
			}
			return wrapSeq(func(initVM *runtime.VM) SeqStep {
				next := srcIter(initVM)
				taken := int64(0)
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					if taken >= limit {
						return nil, false, nil
					}
					taken++
					return next(execVM)
				}
			}), nil
		},
	}

	seqEmpty := wrapSeq(func(_ *runtime.VM) SeqStep {
		return func(_ *runtime.VM) (runtime.Value, bool, error) {
			return nil, false, nil
		}
	})

	seqOfList := &runtime.BuiltinVal{
		Name:  "Seq.ofList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			srcIter, err := unwrapSeq(args[0])
			if err != nil {
				return nil, err
			}
			return wrapSeq(srcIter), nil
		},
	}

	seqSkip := &runtime.BuiltinVal{
		Name:  "Seq.skip",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			skipCount, err := expectInt("Seq.skip", args[0])
			if err != nil {
				return nil, err
			}
			srcIter, err := unwrapSeq(args[1])
			if err != nil {
				return nil, err
			}
			return wrapSeq(func(initVM *runtime.VM) SeqStep {
				next := srcIter(initVM)
				skipped := int64(0)
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					for skipped < skipCount {
						if err := checkSeqCtx(execVM); err != nil {
							return nil, false, err
						}
						skipped++
						_, ok, err := next(execVM)
						if !ok || err != nil {
							return nil, ok, err
						}
					}
					return next(execVM)
				}
			}), nil
		},
	}

	seqTakeWhile := &runtime.BuiltinVal{
		Name:  "Seq.takeWhile",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			srcIter, err := unwrapSeq(args[1])
			if err != nil {
				return nil, err
			}
			return wrapSeq(func(initVM *runtime.VM) SeqStep {
				next := srcIter(initVM)
				done := false
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					if done {
						return nil, false, nil
					}
					elem, ok, err := next(execVM)
					if !ok || err != nil {
						done = true
						return nil, ok, err
					}
					keepVal, err := execVM.Apply(pred, elem)
					if err != nil {
						done = true
						return nil, false, err
					}
					if bv, ok := runtime.Deref(keepVal).(runtime.BoolVal); ok && bv.V {
						return elem, true, nil
					}
					done = true
					return nil, false, nil
				}
			}), nil
		},
	}

	seqAppend := &runtime.BuiltinVal{
		Name:  "Seq.append",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			iterA, err := unwrapSeq(args[0])
			if err != nil {
				return nil, err
			}
			iterB, err := unwrapSeq(args[1])
			if err != nil {
				return nil, err
			}
			return wrapSeq(func(initVM *runtime.VM) SeqStep {
				nextA := iterA(initVM)
				var nextB SeqStep
				inB := false
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					if !inB {
						elem, ok, err := nextA(execVM)
						if err != nil {
							return nil, false, err
						}
						if ok {
							return elem, true, nil
						}
						inB = true
						nextB = iterB(execVM)
					}
					return nextB(execVM)
				}
			}), nil
		},
	}

	seqZip := &runtime.BuiltinVal{
		Name:  "Seq.zip",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			iterA, err := unwrapSeq(args[0])
			if err != nil {
				return nil, err
			}
			iterB, err := unwrapSeq(args[1])
			if err != nil {
				return nil, err
			}
			return wrapSeq(func(initVM *runtime.VM) SeqStep {
				nextA := iterA(initVM)
				nextB := iterB(initVM)
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					elemA, okA, errA := nextA(execVM)
					if !okA || errA != nil {
						return nil, okA, errA
					}
					elemB, okB, errB := nextB(execVM)
					if !okB || errB != nil {
						return nil, okB, errB
					}
					return runtime.TupleVal{Elems: []runtime.Value{runtime.Deref(elemA), runtime.Deref(elemB)}}, true, nil
				}
			}), nil
		},
	}

	seqFold := &runtime.BuiltinVal{
		Name:  "Seq.fold",
		Arity: 3,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			folder := runtime.Deref(args[0])
			state := runtime.Deref(args[1])
			srcIter, err := unwrapSeq(args[2])
			if err != nil {
				return nil, err
			}
			next := srcIter(execVM)
			for {
				if err := checkSeqCtx(execVM); err != nil {
					return nil, err
				}
				elem, ok, err := next(execVM)
				if err != nil {
					return nil, err
				}
				if !ok {
					break
				}
				state, err = execVM.Apply2(folder, state, elem)
				if err != nil {
					return nil, err
				}
				state = runtime.Deref(state)
			}
			return state, nil
		},
	}

	seqToList := &runtime.BuiltinVal{
		Name:  "Seq.toList",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			srcIter, err := unwrapSeq(args[0])
			if err != nil {
				return nil, err
			}
			next := srcIter(execVM)
			var sentinel runtime.ListVal
			tail := &sentinel
			for {
				if err := checkSeqCtx(execVM); err != nil {
					return nil, err
				}
				elem, ok, err := next(execVM)
				if err != nil {
					return nil, err
				}
				if !ok {
					break
				}
				node := &runtime.ListVal{Head: runtime.Deref(elem)}
				tail.Tail = node
				tail = node
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}

	seqSum := &runtime.BuiltinVal{
		Name:  "Seq.sum",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			srcIter, err := unwrapSeq(args[0])
			if err != nil {
				return nil, err
			}
			next := srcIter(execVM)
			var intTotal int64
			var floatTotal float64
			isFloat := false
			first := true
			for {
				if err := checkSeqCtx(execVM); err != nil {
					return nil, err
				}
				elem, ok, err := next(execVM)
				if err != nil {
					return nil, err
				}
				if !ok {
					break
				}
				dv := runtime.Deref(elem)
				if first {
					first = false
					if fv, ok := dv.(runtime.FloatVal); ok {
						isFloat = true
						floatTotal = fv.V
						continue
					}
				}
				if isFloat {
					fv, err := expectFloat("Seq.sum", dv)
					if err != nil {
						return nil, err
					}
					floatTotal += fv
				} else {
					iv, err := expectInt("Seq.sum", dv)
					if err != nil {
						return nil, err
					}
					intTotal += iv
				}
			}
			if isFloat {
				return runtime.FloatVal{V: floatTotal}, nil
			}
			return runtime.IntVal{V: intTotal}, nil
		},
	}

	seqSingleton := &runtime.BuiltinVal{
		Name:  "Seq.singleton",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			val := runtime.Deref(args[0])
			return wrapSeq(func(_ *runtime.VM) SeqStep {
				yielded := false
				return func(_ *runtime.VM) (runtime.Value, bool, error) {
					if yielded {
						return nil, false, nil
					}
					yielded = true
					return val, true, nil
				}
			}), nil
		},
	}

	seqDelay := &runtime.BuiltinVal{
		Name:  "Seq.delay",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			thunk := runtime.Deref(args[0])
			return wrapSeq(func(_ *runtime.VM) SeqStep {
				var innerNext SeqStep
				started := false
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					if !started {
						seqVal, err := execVM.Apply(thunk, runtime.Unit)
						if err != nil {
							return nil, false, err
						}
						iter, err := unwrapSeq(seqVal)
						if err != nil {
							return nil, false, err
						}
						innerNext = iter(execVM)
						started = true
					}
					return innerNext(execVM)
				}
			}), nil
		},
	}

	seqCollect := &runtime.BuiltinVal{
		Name:  "Seq.collect",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			srcIter, err := unwrapSeq(args[1])
			if err != nil {
				return nil, err
			}
			return wrapSeq(func(initVM *runtime.VM) SeqStep {
				outerNext := srcIter(initVM)
				var innerNext SeqStep
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					for {
						if err := checkSeqCtx(execVM); err != nil {
							return nil, false, err
						}
						if innerNext != nil {
							elem, ok, err := innerNext(execVM)
							if err != nil || ok {
								return elem, ok, err
							}
							innerNext = nil
						}
						outerElem, ok, err := outerNext(execVM)
						if err != nil || !ok {
							return nil, ok, err
						}
						subSeqVal, err := execVM.Apply(fn, outerElem)
						if err != nil {
							return nil, false, err
						}
						subIter, err := unwrapSeq(subSeqVal)
						if err != nil {
							return nil, false, err
						}
						innerNext = subIter(execVM)
					}
				}
			}), nil
		},
	}

	seqForTo := &runtime.BuiltinVal{
		Name:  "Seq.forTo",
		Arity: 4,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			start, err := expectInt("Seq.forTo", args[0])
			if err != nil {
				return nil, err
			}
			end, err := expectInt("Seq.forTo", args[1])
			if err != nil {
				return nil, err
			}
			step, err := expectInt("Seq.forTo", args[2])
			if err != nil {
				return nil, err
			}
			if step == 0 {
				return nil, fmt.Errorf("Seq.forTo: step cannot be 0")
			}
			fn := runtime.Deref(args[3])
			return wrapSeq(func(_ *runtime.VM) SeqStep {
				cur := start
				done := false
				var innerNext SeqStep
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					for {
						if err := checkSeqCtx(execVM); err != nil {
							return nil, false, err
						}
						if innerNext != nil {
							elem, ok, err := innerNext(execVM)
							if err != nil || ok {
								return elem, ok, err
							}
							innerNext = nil
						}
						if done || (step > 0 && cur > end) || (step < 0 && cur < end) {
							return nil, false, nil
						}
						i := cur
						if (step > 0 && cur > math.MaxInt64-step) || (step < 0 && cur < math.MinInt64-step) {
							done = true
						} else {
							cur += step
						}
						subSeqVal, err := execVM.Apply(fn, runtime.IntVal{V: i})
						if err != nil {
							return nil, false, err
						}
						subIter, err := unwrapSeq(subSeqVal)
						if err != nil {
							return nil, false, err
						}
						innerNext = subIter(execVM)
					}
				}
			}), nil
		},
	}

	seqWhileLoop := &runtime.BuiltinVal{
		Name:  "Seq.whileLoop",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			condFn := runtime.Deref(args[0])
			bodyFn := runtime.Deref(args[1])
			return wrapSeq(func(_ *runtime.VM) SeqStep {
				var innerNext SeqStep
				done := false
				return func(execVM *runtime.VM) (runtime.Value, bool, error) {
					for {
						if err := checkSeqCtx(execVM); err != nil {
							return nil, false, err
						}
						if innerNext != nil {
							elem, ok, err := innerNext(execVM)
							if err != nil || ok {
								return elem, ok, err
							}
							innerNext = nil
						}
						if done {
							return nil, false, nil
						}
						condVal, err := execVM.Apply(condFn, runtime.Unit)
						if err != nil {
							return nil, false, err
						}
						bv, ok := runtime.Deref(condVal).(runtime.BoolVal)
						if !ok || !bv.V {
							done = true
							return nil, false, nil
						}
						subSeqVal, err := execVM.Apply(bodyFn, runtime.Unit)
						if err != nil {
							return nil, false, err
						}
						subIter, err := unwrapSeq(subSeqVal)
						if err != nil {
							return nil, false, err
						}
						innerNext = subIter(execVM)
					}
				}
			}), nil
		},
	}

	defineModuleRecord(vm, "Seq", map[string]runtime.Value{
		"empty":        seqEmpty,
		"singleton":    seqSingleton,
		"ofList":       seqOfList,
		"ofSeq":        seqOfList,
		"delay":        seqDelay,
		"collect":      seqCollect,
		"forTo":        seqForTo,
		"whileLoop":    seqWhileLoop,
		"init":         seqInit,
		"initInfinite": seqInitInfinite,
		"map":          seqMap,
		"filter":       seqFilter,
		"take":         seqTake,
		"skip":         seqSkip,
		"takeWhile":    seqTakeWhile,
		"append":       seqAppend,
		"zip":          seqZip,
		"fold":         seqFold,
		"toList":       seqToList,
		"sum":          seqSum,
	})
}
