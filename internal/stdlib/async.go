package stdlib

import (
	"context"
	"fmt"
	"os"
	"sync"
	"time"

	"fml/internal/runtime"
)

// AsyncTask represents a lazy asynchronous workflow `func(vm *runtime.VM) (runtime.Value, error)`.
// An `async { ... }` block creates a thunk instead of starting a goroutine immediately.
// `Async.RunSynchronously` runs the thunk on the current goroutine. `Async.Parallel`
// runs thunks on separate goroutines with isolated VM snapshots and waits with a WaitGroup.
type AsyncTask func(vm *runtime.VM) (runtime.Value, error)

func formatAsyncPayload(any) string { return "<async>" }

func wrapAsync(task AsyncTask) *runtime.NativeVal {
	return &runtime.NativeVal{
		Kind:    "Async",
		Payload: task,
		Format:  formatAsyncPayload,
	}
}

func runAsyncVal(vm *runtime.VM, v runtime.Value) (runtime.Value, error) {
	v = runtime.DerefCell(v)
	if nv, ok := runtime.Deref(v).(*runtime.NativeVal); ok && nv.Kind == "Async" {
		if task, ok := nv.Payload.(AsyncTask); ok {
			return task(vm)
		}
	}
	return v, nil
}

func cloneVMForAsync(parentVM *runtime.VM) *runtime.VM {
	return parentVM.CloneForWorker()
}

// RegisterAsync registers the `async` and `task` computation expression builders
// as well as the `Async` concurrency module (`RunSynchronously`, `Parallel`,
// `Sleep`, `Start`, `Return`).
func RegisterAsync(vm *runtime.VM) {
	asyncBind := &runtime.BuiltinVal{
		Name:  "async.Bind",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m := runtime.Deref(args[0])
			cont := runtime.Deref(args[1])
			return wrapAsync(func(execVM *runtime.VM) (runtime.Value, error) {
				unwrapped, err := runAsyncVal(execVM, m)
				if err != nil {
					return nil, err
				}
				nextWorkflow, err := execVM.Apply(cont, unwrapped)
				if err != nil {
					return nil, err
				}
				return runAsyncVal(execVM, nextWorkflow)
			}), nil
		},
	}
	asyncReturn := &runtime.BuiltinVal{
		Name:  "async.Return",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			val := runtime.DerefCell(args[0])
			return wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
				return val, nil
			}), nil
		},
	}
	asyncReturnFrom := &runtime.BuiltinVal{
		Name:  "async.ReturnFrom",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m := runtime.DerefCell(args[0])
			return wrapAsync(func(execVM *runtime.VM) (runtime.Value, error) {
				return runAsyncVal(execVM, m)
			}), nil
		},
	}
	asyncZero := &runtime.BuiltinVal{
		Name:  "async.Zero",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return wrapAsync(func(_ *runtime.VM) (runtime.Value, error) {
				return runtime.Unit, nil
			}), nil
		},
	}
	asyncDelay := &runtime.BuiltinVal{
		Name:  "async.Delay",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			thunk := runtime.Deref(args[0])
			return wrapAsync(func(execVM *runtime.VM) (runtime.Value, error) {
				inner, err := execVM.Apply(thunk, runtime.Unit)
				if err != nil {
					return nil, err
				}
				return runAsyncVal(execVM, inner)
			}), nil
		},
	}

	builderMembers := map[string]runtime.Value{
		"Bind":       asyncBind,
		"Return":     asyncReturn,
		"ReturnFrom": asyncReturnFrom,
		"Zero":       asyncZero,
		"Delay":      asyncDelay,
	}
	defineModuleRecord(vm, "async", builderMembers)
	defineModuleRecord(vm, "task", builderMembers)

	runSync := &runtime.BuiltinVal{
		Name:  "Async.RunSynchronously",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runAsyncVal(execVM, args[0])
		},
	}
	parallel := &runtime.BuiltinVal{
		Name:  "Async.Parallel",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			tasks, err := listToSlice(args[0])
			if err != nil {
				return nil, err
			}
			return wrapAsync(func(execVM *runtime.VM) (runtime.Value, error) {
				if len(tasks) == 0 {
					return runtime.EmptyList, nil
				}
				parentCtx := execVM.Ctx
				if parentCtx == nil {
					parentCtx = context.Background()
				}
				groupCtx, cancelGroup := context.WithCancel(parentCtx)
				defer cancelGroup()

				results := make([]runtime.Value, len(tasks))
				workers := make([]*runtime.VM, len(tasks))
				for i := range tasks {
					workers[i] = cloneVMForAsync(execVM)
					workers[i].Ctx = groupCtx
				}
				var firstErrOnce sync.Once
				var firstErr error
				recordErr := func(e error) {
					firstErrOnce.Do(func() {
						firstErr = e
					})
					cancelGroup()
				}
				var wg sync.WaitGroup
				wg.Add(len(tasks))
				for i, tVal := range tasks {
					go func(idx int, wVM *runtime.VM, taskVal runtime.Value) {
						defer wg.Done()
						defer func() {
							if r := recover(); r != nil {
								recordErr(fmt.Errorf("Async.Parallel: panic: %v", r))
							}
						}()
						res, err := runAsyncVal(wVM, taskVal)
						if err != nil {
							recordErr(err)
							return
						}
						results[idx] = res
					}(i, workers[i], tVal)
				}
				wg.Wait()
				if firstErr != nil {
					return nil, firstErr
				}
				return runtime.SliceToList(results), nil
			}), nil
		},
	}
	sleep := &runtime.BuiltinVal{
		Name:  "Async.Sleep",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ms, err := expectInt("Async.Sleep", args[0])
			if err != nil {
				return nil, err
			}
			return wrapAsync(func(execVM *runtime.VM) (runtime.Value, error) {
				if ms > 0 {
					d := clampMillisToDuration(ms)
					if execVM.Ctx != nil {
						timer := time.NewTimer(d)
						defer timer.Stop()
						select {
						case <-timer.C:
						case <-execVM.Ctx.Done():
							return nil, runtime.ErrExecutionCancelled
						}
					} else {
						time.Sleep(d)
					}
				}
				return runtime.Unit, nil
			}), nil
		},
	}
	startBg := &runtime.BuiltinVal{
		Name:  "Async.Start",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			taskVal := runtime.Deref(args[0])
			bgVM := cloneVMForAsync(execVM)
			go func() {
				defer func() {
					if r := recover(); r != nil {
						fmt.Fprintf(os.Stderr, "Async.Start: recovered panic: %v\n", r)
					}
				}()
				if _, err := runAsyncVal(bgVM, taskVal); err != nil {
					fmt.Fprintf(os.Stderr, "Async.Start: background task error: %v\n", err)
				}
			}()
			return runtime.Unit, nil
		},
	}

	defineModuleRecord(vm, "Async", map[string]runtime.Value{
		"RunSynchronously": runSync,
		"Parallel":         parallel,
		"Sleep":            sleep,
		"Start":            startBg,
		"Return":           asyncReturn,
	})
}
