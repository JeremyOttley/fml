package stdlib

import (
	"fmt"
	"reflect"
	"time"

	"fml/internal/runtime"
	"fml/internal/token"
)

type chanSelectKind uint8

const (
	selectCaseRecv chanSelectKind = iota
	selectCaseRecvOpt
	selectCaseSend
	selectCaseTimeout
	selectCaseDefault
)

type chanSelectCase struct {
	kind      chanSelectKind
	ch        *runtime.ChanVal
	sendVal   runtime.Value
	timeoutMs int64
	handler   runtime.Value
}

var closedSignalCh = func() chan struct{} {
	ch := make(chan struct{})
	close(ch)
	return ch
}()

func unwrapChan(fnName string, v runtime.Value) (*runtime.ChanVal, error) {
	ch, ok := runtime.Deref(v).(*runtime.ChanVal)
	if !ok {
		return nil, fmt.Errorf("%s: expected Chan, got %v", fnName, v)
	}
	return ch, nil
}

func formatSelectCasePayload(any) string { return "<SelectCase>" }

func wrapSelectCase(sc *chanSelectCase) *runtime.NativeVal {
	return &runtime.NativeVal{
		Kind:    "SelectCase",
		Payload: sc,
		Format:  formatSelectCasePayload,
	}
}

func unwrapSelectCase(v runtime.Value) (*chanSelectCase, error) {
	nv, ok := runtime.Deref(v).(*runtime.NativeVal)
	if !ok || nv.Kind != "SelectCase" {
		return nil, fmt.Errorf("Chan.select: expected SelectCase, got %v", v)
	}
	sc, ok := nv.Payload.(*chanSelectCase)
	if !ok || sc == nil {
		return nil, fmt.Errorf("Chan.select: invalid SelectCase payload")
	}
	return sc, nil
}

func safeReflectSelect(cases []reflect.SelectCase) (chosen int, recv reflect.Value, recvOK bool, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("Chan.select: %w (%v)", runtime.ErrChanClosed, r)
		}
	}()
	chosen, recv, recvOK = reflect.Select(cases)
	return chosen, recv, recvOK, nil
}

func invokeSelectRecv(
	execVM *runtime.VM,
	sc *chanSelectCase,
	val runtime.Value,
	ok bool,
	someTag, noneTag token.StringID,
) (runtime.Value, error) {
	if sc.kind == selectCaseRecv {
		if !ok {
			return nil, fmt.Errorf("Chan.select: %w", runtime.ErrChanClosed)
		}
		if val == nil {
			val = runtime.Unit
		}
		return execVM.Apply(sc.handler, val)
	}
	if !ok {
		return execVM.Apply(sc.handler, runtime.ADTVal{Tag: noneTag, TagName: "None"})
	}
	if val == nil {
		val = runtime.Unit
	}
	return execVM.Apply(sc.handler, runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: val})
}

func selectSendSingleFast(
	execVM *runtime.VM,
	sendCase *chanSelectCase,
	timeoutCase *chanSelectCase,
	tImmCh <-chan struct{},
	tTimerCh <-chan time.Time,
	defCase *chanSelectCase,
	ctxDone <-chan struct{},
) (runtime.Value, error) {
	closedCh, ok := sendCase.ch.BeginSend()
	if !ok {
		if defCase != nil {
			return execVM.Apply(defCase.handler, runtime.Unit)
		}
		if timeoutCase != nil {
			select {
			case <-tImmCh:
				return execVM.Apply(timeoutCase.handler, runtime.Unit)
			case <-tTimerCh:
				return execVM.Apply(timeoutCase.handler, runtime.Unit)
			case <-ctxDone:
				return nil, runtime.ErrExecutionCancelled
			}
		}
		return nil, fmt.Errorf("Chan.select: %w", runtime.ErrChanClosed)
	}

	var outcome int // 0=sent, 1=timeout, 2=default, 3=ctx, 4=closed
	if defCase != nil {
		select {
		case sendCase.ch.Ch <- sendCase.sendVal:
			outcome = 0
		case <-closedCh:
			outcome = 4
		case <-tImmCh:
			outcome = 1
		case <-tTimerCh:
			outcome = 1
		case <-ctxDone:
			outcome = 3
		default:
			outcome = 2
		}
	} else {
		select {
		case sendCase.ch.Ch <- sendCase.sendVal:
			outcome = 0
		case <-closedCh:
			outcome = 4
		case <-tImmCh:
			outcome = 1
		case <-tTimerCh:
			outcome = 1
		case <-ctxDone:
			outcome = 3
		}
	}
	sendCase.ch.EndSend()

	switch outcome {
	case 0:
		return execVM.Apply(sendCase.handler, runtime.Unit)
	case 1:
		return execVM.Apply(timeoutCase.handler, runtime.Unit)
	case 2:
		return execVM.Apply(defCase.handler, runtime.Unit)
	case 3:
		return nil, runtime.ErrExecutionCancelled
	default:
		// Send channel closed concurrently; fall back to remaining default/timeout or error.
		if defCase != nil {
			return execVM.Apply(defCase.handler, runtime.Unit)
		}
		if timeoutCase != nil {
			select {
			case <-tImmCh:
				return execVM.Apply(timeoutCase.handler, runtime.Unit)
			case <-tTimerCh:
				return execVM.Apply(timeoutCase.handler, runtime.Unit)
			case <-ctxDone:
				return nil, runtime.ErrExecutionCancelled
			}
		}
		return nil, fmt.Errorf("Chan.select: %w", runtime.ErrChanClosed)
	}
}

// RegisterChannels binds first-class CSP channels and `reflect.Select` multiplexing
// under the `Chan` module into vm.
func RegisterChannels(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")
	chanCreate := &runtime.BuiltinVal{
		Name:  "Chan.create",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			arg := runtime.Deref(args[0])
			switch v := arg.(type) {
			case runtime.IntVal:
				return runtime.NewChanVal(int(v.V)), nil
			case runtime.UnitVal:
				return runtime.NewChanVal(0), nil
			default:
				return nil, fmt.Errorf("Chan.create: expected int buffer capacity or (), got %v", arg)
			}
		},
	}

	chanSend := &runtime.BuiltinVal{
		Name:  "Chan.send",
		Arity: 2,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.send", args[0])
			if err != nil {
				return nil, err
			}
			if err := ch.Send(execVM.Ctx, args[1]); err != nil {
				return nil, fmt.Errorf("Chan.send: %w", err)
			}
			return runtime.Unit, nil
		},
	}

	chanTrySend := &runtime.BuiltinVal{
		Name:  "Chan.trySend",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.trySend", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: ch.TrySend(args[1])}, nil
		},
	}

	chanReceive := &runtime.BuiltinVal{
		Name:  "Chan.receive",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.receive", args[0])
			if err != nil {
				return nil, err
			}
			val, ok, err := ch.Receive(execVM.Ctx)
			if err != nil {
				return nil, err
			}
			if !ok {
				return nil, fmt.Errorf("Chan.receive: %w", runtime.ErrChanClosed)
			}
			return val, nil
		},
	}

	chanReceiveOption := &runtime.BuiltinVal{
		Name:  "Chan.receiveOption",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.receiveOption", args[0])
			if err != nil {
				return nil, err
			}
			val, ok, err := ch.Receive(execVM.Ctx)
			if err != nil {
				return nil, err
			}
			if !ok {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: val}, nil
		},
	}

	chanTryReceive := &runtime.BuiltinVal{
		Name:  "Chan.tryReceive",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.tryReceive", args[0])
			if err != nil {
				return nil, err
			}
			val, ok := ch.TryReceive()
			if !ok {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: val}, nil
		},
	}

	chanClose := &runtime.BuiltinVal{
		Name:  "Chan.close",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.close", args[0])
			if err != nil {
				return nil, err
			}
			ch.Close()
			return runtime.Unit, nil
		},
	}

	chanIsClosed := &runtime.BuiltinVal{
		Name:  "Chan.isClosed",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.isClosed", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: ch.IsClosed()}, nil
		},
	}

	chanLen := &runtime.BuiltinVal{
		Name:  "Chan.len",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.len", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: int64(ch.Len())}, nil
		},
	}

	chanCap := &runtime.BuiltinVal{
		Name:  "Chan.cap",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.cap", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: int64(ch.Capacity)}, nil
		},
	}

	chanOnReceive := &runtime.BuiltinVal{
		Name:  "Chan.onReceive",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.onReceive", args[0])
			if err != nil {
				return nil, err
			}
			return wrapSelectCase(&chanSelectCase{
				kind:    selectCaseRecv,
				ch:      ch,
				handler: runtime.Deref(args[1]),
			}), nil
		},
	}

	chanOnReceiveOption := &runtime.BuiltinVal{
		Name:  "Chan.onReceiveOption",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.onReceiveOption", args[0])
			if err != nil {
				return nil, err
			}
			return wrapSelectCase(&chanSelectCase{
				kind:    selectCaseRecvOpt,
				ch:      ch,
				handler: runtime.Deref(args[1]),
			}), nil
		},
	}

	chanOnSend := &runtime.BuiltinVal{
		Name:  "Chan.onSend",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ch, err := unwrapChan("Chan.onSend", args[0])
			if err != nil {
				return nil, err
			}
			val := runtime.Deref(args[1])
			if val == nil {
				val = runtime.Unit
			}
			return wrapSelectCase(&chanSelectCase{
				kind:    selectCaseSend,
				ch:      ch,
				sendVal: val,
				handler: runtime.Deref(args[2]),
			}), nil
		},
	}

	chanOnTimeout := &runtime.BuiltinVal{
		Name:  "Chan.onTimeout",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			msVal, ok := runtime.Deref(args[0]).(runtime.IntVal)
			if !ok {
				return nil, fmt.Errorf("Chan.onTimeout: expected int milliseconds, got %v", args[0])
			}
			return wrapSelectCase(&chanSelectCase{
				kind:      selectCaseTimeout,
				timeoutMs: msVal.V,
				handler:   runtime.Deref(args[1]),
			}), nil
		},
	}

	chanOnDefault := &runtime.BuiltinVal{
		Name:  "Chan.onDefault",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return wrapSelectCase(&chanSelectCase{
				kind:    selectCaseDefault,
				handler: runtime.Deref(args[0]),
			}), nil
		},
	}

	chanSelect := &runtime.BuiltinVal{
		Name:  "Chan.select",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("Chan.select: expected List, got %v", args[0])
			}
			if lv == nil || lv.Empty {
				return nil, fmt.Errorf("Chan.select: case list cannot be empty")
			}

			var casesBuf [8]*chanSelectCase
			cases := casesBuf[:0]
			var timeoutChsBuf [8]<-chan time.Time
			var timeoutChs []<-chan time.Time
			var timersBuf [4]*time.Timer
			timers := timersBuf[:0]
			defer func() {
				for _, t := range timers {
					t.Stop()
				}
			}()

			var (
				recvCount    int
				sendCount    int
				timeoutCount int
				r0, r1       *chanSelectCase
				s0           *chanSelectCase
				tCase        *chanSelectCase
				defCase      *chanSelectCase
				tImmCh       <-chan struct{}
				tTimerCh     <-chan time.Time
			)

			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				sc, err := unwrapSelectCase(runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
				idx := len(cases)
				cases = append(cases, sc)
				switch sc.kind {
				case selectCaseRecv, selectCaseRecvOpt:
					if recvCount == 0 {
						r0 = sc
					} else if recvCount == 1 {
						r1 = sc
					}
					recvCount++
				case selectCaseSend:
					if sendCount == 0 {
						s0 = sc
					}
					sendCount++
				case selectCaseTimeout:
					var tc <-chan time.Time
					if sc.timeoutMs > 0 {
						tm := time.NewTimer(clampMillisToDuration(sc.timeoutMs))
						timers = append(timers, tm)
						tc = tm.C
					}
					if timeoutCount == 0 {
						tCase = sc
						if sc.timeoutMs <= 0 {
							tImmCh = closedSignalCh
						} else {
							tTimerCh = tc
						}
					}
					if timeoutChs == nil {
						if idx < len(timeoutChsBuf) {
							timeoutChs = timeoutChsBuf[:idx+1]
						} else {
							timeoutChs = make([]<-chan time.Time, idx+1)
						}
					} else if idx >= len(timeoutChs) {
						for len(timeoutChs) <= idx {
							timeoutChs = append(timeoutChs, nil)
						}
					}
					timeoutChs[idx] = tc
					timeoutCount++
				case selectCaseDefault:
					if defCase != nil {
						return nil, fmt.Errorf("Chan.select: multiple onDefault cases are not allowed")
					}
					defCase = sc
				}
			}

			ctxDone := vmCtxDone(execVM)

			// Fast path 1: <=2 receives + optional timeout + optional default (zero reflect.Select).
			if sendCount == 0 && recvCount <= 2 && timeoutCount <= 1 {
				var ch0, ch1 <-chan runtime.Value
				if r0 != nil {
					ch0 = r0.ch.Ch
				}
				if r1 != nil {
					ch1 = r1.ch.Ch
				}
				if defCase != nil {
					select {
					case val, ok := <-ch0:
						return invokeSelectRecv(execVM, r0, val, ok, someTag, noneTag)
					case val, ok := <-ch1:
						return invokeSelectRecv(execVM, r1, val, ok, someTag, noneTag)
					case <-tImmCh:
						return execVM.Apply(tCase.handler, runtime.Unit)
					case <-tTimerCh:
						return execVM.Apply(tCase.handler, runtime.Unit)
					case <-ctxDone:
						return nil, runtime.ErrExecutionCancelled
					default:
						return execVM.Apply(defCase.handler, runtime.Unit)
					}
				}
				select {
				case val, ok := <-ch0:
					return invokeSelectRecv(execVM, r0, val, ok, someTag, noneTag)
				case val, ok := <-ch1:
					return invokeSelectRecv(execVM, r1, val, ok, someTag, noneTag)
				case <-tImmCh:
					return execVM.Apply(tCase.handler, runtime.Unit)
				case <-tTimerCh:
					return execVM.Apply(tCase.handler, runtime.Unit)
				case <-ctxDone:
					return nil, runtime.ErrExecutionCancelled
				}
			}

			// Fast path 2: 1 send + optional timeout + optional default (zero reflect.Select).
			if sendCount == 1 && recvCount == 0 && timeoutCount <= 1 {
				return selectSendSingleFast(execVM, s0, tCase, tImmCh, tTimerCh, defCase, ctxDone)
			}

			// General fallback: hoist reflect.Select buffers outside the retry loop.
			var rCasesBuf [8]reflect.SelectCase
			var caseMapBuf [8]int
			var lockedChansBuf [4]*runtime.ChanVal
			var lockedClosedBuf [4]<-chan struct{}
			rCases := rCasesBuf[:0]
			caseMap := caseMapBuf[:0]
			lockedSendChans := lockedChansBuf[:0]
			lockedClosedChs := lockedClosedBuf[:0]
			var lockedMap map[*runtime.ChanVal]<-chan struct{}
			if sendCount > len(lockedChansBuf) {
				lockedMap = make(map[*runtime.ChanVal]<-chan struct{}, sendCount)
			}

			for {
				rCases = rCases[:0]
				caseMap = caseMap[:0]
				lockedSendChans = lockedSendChans[:0]
				lockedClosedChs = lockedClosedChs[:0]
				if lockedMap != nil {
					clear(lockedMap)
				}

				chosen, recv, recvOK, retry, err := func() (int, reflect.Value, bool, bool, error) {
					defer func() {
						for i, ch := range lockedSendChans {
							ch.EndSend()
							lockedSendChans[i] = nil
							lockedClosedChs[i] = nil
						}
					}()

					hasClosedSend := false
					for i, sc := range cases {
						switch sc.kind {
						case selectCaseRecv, selectCaseRecvOpt:
							rCases = append(rCases, reflect.SelectCase{
								Dir:  reflect.SelectRecv,
								Chan: reflect.ValueOf(sc.ch.Ch),
							})
							caseMap = append(caseMap, i)
						case selectCaseSend:
							alreadyLocked := false
							if lockedMap != nil {
								_, alreadyLocked = lockedMap[sc.ch]
							} else {
								for _, lch := range lockedSendChans {
									if lch == sc.ch {
										alreadyLocked = true
										break
									}
								}
							}
							if !alreadyLocked {
								closedCh, ok := sc.ch.BeginSend()
								if !ok {
									hasClosedSend = true
									continue
								}
								lockedSendChans = append(lockedSendChans, sc.ch)
								lockedClosedChs = append(lockedClosedChs, closedCh)
								if lockedMap != nil {
									lockedMap[sc.ch] = closedCh
								}
							}
							rCases = append(rCases, reflect.SelectCase{
								Dir:  reflect.SelectSend,
								Chan: reflect.ValueOf(sc.ch.Ch),
								Send: reflect.ValueOf(sc.sendVal),
							})
							caseMap = append(caseMap, i)
						case selectCaseTimeout:
							if sc.timeoutMs <= 0 {
								rCases = append(rCases, reflect.SelectCase{
									Dir:  reflect.SelectRecv,
									Chan: reflect.ValueOf(closedSignalCh),
								})
							} else {
								var tc <-chan time.Time
								if i < len(timeoutChs) {
									tc = timeoutChs[i]
								}
								rCases = append(rCases, reflect.SelectCase{
									Dir:  reflect.SelectRecv,
									Chan: reflect.ValueOf(tc),
								})
							}
							caseMap = append(caseMap, i)
						case selectCaseDefault:
							rCases = append(rCases, reflect.SelectCase{
								Dir: reflect.SelectDefault,
							})
							caseMap = append(caseMap, i)
						}
					}

					if len(caseMap) == 0 {
						if hasClosedSend {
							return -1, reflect.Value{}, false, false, fmt.Errorf("Chan.select: %w", runtime.ErrChanClosed)
						}
						return -1, reflect.Value{}, false, false, fmt.Errorf("Chan.select: no selectable cases")
					}

					closedStart := len(rCases)
					for _, closedCh := range lockedClosedChs {
						rCases = append(rCases, reflect.SelectCase{
							Dir:  reflect.SelectRecv,
							Chan: reflect.ValueOf(closedCh),
						})
					}
					closedEnd := len(rCases)

					ctxIdx := -1
					if ctxDone != nil {
						ctxIdx = len(rCases)
						rCases = append(rCases, reflect.SelectCase{
							Dir:  reflect.SelectRecv,
							Chan: reflect.ValueOf(ctxDone),
						})
					}

					chosenIdx, recvVal, ok, selErr := safeReflectSelect(rCases)
					if selErr != nil {
						return -1, reflect.Value{}, false, false, selErr
					}
					if ctxIdx >= 0 && chosenIdx == ctxIdx {
						return -1, reflect.Value{}, false, false, runtime.ErrExecutionCancelled
					}
					if chosenIdx >= closedStart && chosenIdx < closedEnd {
						// A send target closed concurrently; release locks and retry remaining cases.
						return -1, reflect.Value{}, false, true, nil
					}
					return caseMap[chosenIdx], recvVal, ok, false, nil
				}()
				if err != nil {
					return nil, err
				}
				if retry {
					continue
				}

				sc := cases[chosen]
				switch sc.kind {
				case selectCaseRecv, selectCaseRecvOpt:
					val, _ := recv.Interface().(runtime.Value)
					return invokeSelectRecv(execVM, sc, val, recvOK, someTag, noneTag)
				default:
					return execVM.Apply(sc.handler, runtime.Unit)
				}
			}
		},
	}

	defineModuleRecord(vm, "Chan", map[string]runtime.Value{
		"create":          chanCreate,
		"send":            chanSend,
		"trySend":         chanTrySend,
		"receive":         chanReceive,
		"receiveOption":   chanReceiveOption,
		"tryReceive":      chanTryReceive,
		"close":           chanClose,
		"isClosed":        chanIsClosed,
		"len":             chanLen,
		"cap":             chanCap,
		"onReceive":       chanOnReceive,
		"onReceiveOption": chanOnReceiveOption,
		"onSend":          chanOnSend,
		"onTimeout":       chanOnTimeout,
		"onDefault":       chanOnDefault,
		"select":          chanSelect,
	})
}
