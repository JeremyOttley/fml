package stdlib

import (
	"fmt"

	"fml/internal/runtime"
)

// RegisterLazy binds the `Lazy` module for deferred single-evaluation computations.
func RegisterLazy(vm *runtime.VM) {
	lazyCreate := &runtime.BuiltinVal{
		Name:  "Lazy.create",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.NewLazyVal(args[0]), nil
		},
	}

	lazyOfValue := &runtime.BuiltinVal{
		Name:  "Lazy.ofValue",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.NewLazyEvaluated(args[0]), nil
		},
	}

	lazyForce := &runtime.BuiltinVal{
		Name:  "Lazy.force",
		Arity: 1,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.LazyVal)
			if !ok {
				return nil, fmt.Errorf("Lazy.force: expected Lazy, got %v", args[0])
			}
			return lv.Force(vm)
		},
	}

	lazyIsValueCreated := &runtime.BuiltinVal{
		Name:  "Lazy.isValueCreated",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.LazyVal)
			if !ok {
				return nil, fmt.Errorf("Lazy.isValueCreated: expected Lazy, got %v", args[0])
			}
			return runtime.BoolVal{V: lv.IsValueCreated()}, nil
		},
	}

	lazyMap := &runtime.BuiltinVal{
		Name:  "Lazy.map",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.LazyVal)
			if !ok {
				return nil, fmt.Errorf("Lazy.map: expected Lazy, got %v", args[1])
			}
			thunk := &runtime.BuiltinVal{
				Name:  "Lazy.map#thunk",
				Arity: 1,
				Fn: func(vm *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
					v, err := lv.Force(vm)
					if err != nil {
						return nil, err
					}
					return vm.Apply(fn, v)
				},
			}
			return runtime.NewLazyVal(thunk), nil
		},
	}

	lazyBind := &runtime.BuiltinVal{
		Name:  "Lazy.bind",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.LazyVal)
			if !ok {
				return nil, fmt.Errorf("Lazy.bind: expected Lazy, got %v", args[1])
			}
			thunk := &runtime.BuiltinVal{
				Name:  "Lazy.bind#thunk",
				Arity: 1,
				Fn: func(vm *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
					v, err := lv.Force(vm)
					if err != nil {
						return nil, err
					}
					next, err := vm.Apply(fn, v)
					if err != nil {
						return nil, err
					}
					nextLazy, ok := runtime.Deref(next).(*runtime.LazyVal)
					if !ok {
						return nil, fmt.Errorf("Lazy.bind: callback must return Lazy, got %v", next)
					}
					return nextLazy.Force(vm)
				},
			}
			return runtime.NewLazyVal(thunk), nil
		},
	}

	defineModuleRecord(vm, "Lazy", map[string]runtime.Value{
		"create":         lazyCreate,
		"ofValue":        lazyOfValue,
		"force":          lazyForce,
		"value":          lazyForce,
		"isValueCreated": lazyIsValueCreated,
		"map":            lazyMap,
		"bind":           lazyBind,
	})
}
