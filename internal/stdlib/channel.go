package stdlib

import (
	"fmt"
	"reflect"
	"time"

	"fml/internal/runtime"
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
			rawCases, err := listToSlice(args[0])
			if err != nil {
				return nil, fmt.Errorf("Chan.select: %w", err)
			}
			if len(rawCases) == 0 {
				return nil, fmt.Errorf("Chan.select: case list cannot be empty")
			}

			cases := make([]*chanSelectCase, len(rawCases))
			timeoutChs := make([]<-chan time.Time, len(rawCases))
			var timers []*time.Timer
			defer func() {
				for _, t := range timers {
					t.Stop()
				}
			}()

			hasDefault := false
			for i, rc := range rawCases {
				sc, err := unwrapSelectCase(rc)
				if err != nil {
					return nil, err
				}
				cases[i] = sc
				switch sc.kind {
				case selectCaseTimeout:
					if sc.timeoutMs > 0 {
						tm := time.NewTimer(clampMillisToDuration(sc.timeoutMs))
						timers = append(timers, tm)
						timeoutChs[i] = tm.C
					}
				case selectCaseDefault:
					if hasDefault {
						return nil, fmt.Errorf("Chan.select: multiple onDefault cases are not allowed")
					}
					hasDefault = true
				}
			}

			for {
				chosen, recv, recvOK, retry, err := func() (int, reflect.Value, bool, bool, error) {
					rCases := make([]reflect.SelectCase, 0, len(cases)+2)
					caseMap := make([]int, 0, len(cases))
					var lockedSendChans []*runtime.ChanVal
					lockedSet := make(map[*runtime.ChanVal]<-chan struct{})
					defer func() {
						for _, ch := range lockedSendChans {
							ch.EndSend()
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
							if _, already := lockedSet[sc.ch]; !already {
								closedCh, ok := sc.ch.BeginSend()
								if !ok {
									hasClosedSend = true
									continue
								}
								lockedSet[sc.ch] = closedCh
								lockedSendChans = append(lockedSendChans, sc.ch)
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
								rCases = append(rCases, reflect.SelectCase{
									Dir:  reflect.SelectRecv,
									Chan: reflect.ValueOf(timeoutChs[i]),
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
					for _, ch := range lockedSendChans {
						rCases = append(rCases, reflect.SelectCase{
							Dir:  reflect.SelectRecv,
							Chan: reflect.ValueOf(lockedSet[ch]),
						})
					}
					closedEnd := len(rCases)

					ctxIdx := -1
					if execVM.Ctx != nil {
						ctxIdx = len(rCases)
						rCases = append(rCases, reflect.SelectCase{
							Dir:  reflect.SelectRecv,
							Chan: reflect.ValueOf(execVM.Ctx.Done()),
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
				case selectCaseRecv:
					if !recvOK {
						return nil, fmt.Errorf("Chan.select: %w", runtime.ErrChanClosed)
					}
					val, _ := recv.Interface().(runtime.Value)
					if val == nil {
						val = runtime.Unit
					}
					return execVM.Apply(sc.handler, val)
				case selectCaseRecvOpt:
					if !recvOK {
						return execVM.Apply(sc.handler, runtime.ADTVal{Tag: noneTag, TagName: "None"})
					}
					val, _ := recv.Interface().(runtime.Value)
					if val == nil {
						val = runtime.Unit
					}
					return execVM.Apply(sc.handler, runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: val})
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
