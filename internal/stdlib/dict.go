package stdlib

import (
	"fmt"

	"fml/internal/runtime"
)

func unwrapDict(fnName string, v runtime.Value) (*runtime.DictVal, error) {
	d, ok := runtime.Deref(v).(*runtime.DictVal)
	if !ok {
		return nil, fmt.Errorf("%s: expected Dict, got %v", fnName, v)
	}
	return d, nil
}

// RegisterDict binds the mutable O(1) amortized hash dictionary `Dict` module into vm.
func RegisterDict(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")
	dictCreate := &runtime.BuiltinVal{
		Name:  "Dict.create",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			arg := runtime.Deref(args[0])
			switch v := arg.(type) {
			case runtime.IntVal:
				return runtime.NewDictVal(int(v.V)), nil
			case runtime.UnitVal:
				return runtime.NewDictVal(0), nil
			default:
				return nil, fmt.Errorf("Dict.create: expected int capacity or (), got %v", arg)
			}
		},
	}

	dictAdd := &runtime.BuiltinVal{
		Name:  "Dict.add",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.add", args[0])
			if err != nil {
				return nil, err
			}
			d.Set(args[1], args[2])
			return runtime.Unit, nil
		},
	}

	dictSet := &runtime.BuiltinVal{
		Name:  "Dict.set",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.set", args[0])
			if err != nil {
				return nil, err
			}
			d.Set(args[1], args[2])
			return runtime.Unit, nil
		},
	}

	dictTryFind := &runtime.BuiltinVal{
		Name:  "Dict.tryFind",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.tryFind", args[0])
			if err != nil {
				return nil, err
			}
			val, ok := d.Get(args[1])
			if !ok {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: val}, nil
		},
	}

	dictGet := &runtime.BuiltinVal{
		Name:  "Dict.get",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.get", args[0])
			if err != nil {
				return nil, err
			}
			k := runtime.Deref(args[1])
			val, ok := d.Get(k)
			if !ok {
				return nil, fmt.Errorf("Dict.get: key %v not found", k)
			}
			return val, nil
		},
	}

	dictRemove := &runtime.BuiltinVal{
		Name:  "Dict.remove",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.remove", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: d.Remove(args[1])}, nil
		},
	}

	dictContainsKey := &runtime.BuiltinVal{
		Name:  "Dict.containsKey",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.containsKey", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: d.ContainsKey(args[1])}, nil
		},
	}

	dictCount := &runtime.BuiltinVal{
		Name:  "Dict.count",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.count", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: int64(d.Count())}, nil
		},
	}

	dictClear := &runtime.BuiltinVal{
		Name:  "Dict.clear",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.clear", args[0])
			if err != nil {
				return nil, err
			}
			d.Clear()
			return runtime.Unit, nil
		},
	}

	dictKeys := &runtime.BuiltinVal{
		Name:  "Dict.keys",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.keys", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.SliceToList(d.Keys()), nil
		},
	}

	dictValues := &runtime.BuiltinVal{
		Name:  "Dict.values",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.values", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.SliceToList(d.Values()), nil
		},
	}

	dictToList := &runtime.BuiltinVal{
		Name:  "Dict.toList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.toList", args[0])
			if err != nil {
				return nil, err
			}
			entries := d.Entries()
			pairs := make([]runtime.Value, len(entries))
			for i, e := range entries {
				pairs[i] = runtime.TupleVal{Elems: []runtime.Value{e.Key, e.Val}}
			}
			return runtime.SliceToList(pairs), nil
		},
	}

	dictOfList := &runtime.BuiltinVal{
		Name:  "Dict.ofList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			elems, err := listToSlice(args[0])
			if err != nil {
				return nil, fmt.Errorf("Dict.ofList: %w", err)
			}
			d := runtime.NewDictVal(len(elems))
			for _, elem := range elems {
				tup, ok := runtime.Deref(elem).(runtime.TupleVal)
				if !ok || len(tup.Elems) != 2 {
					return nil, fmt.Errorf("Dict.ofList: expected (key, value) 2-tuple, got %v", elem)
				}
				d.Set(tup.Elems[0], tup.Elems[1])
			}
			return d, nil
		},
	}

	dictToMap := &runtime.BuiltinVal{
		Name:  "Dict.toMap",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDict("Dict.toMap", args[0])
			if err != nil {
				return nil, err
			}
			var root *AVLNode
			for _, e := range d.Entries() {
				root = AVLInsert(root, e.Key, e.Val)
			}
			return wrapMap(root), nil
		},
	}

	defineModuleRecord(vm, "Dict", map[string]runtime.Value{
		"create":      dictCreate,
		"add":         dictAdd,
		"set":         dictSet,
		"tryFind":     dictTryFind,
		"get":         dictGet,
		"remove":      dictRemove,
		"containsKey": dictContainsKey,
		"count":       dictCount,
		"clear":       dictClear,
		"keys":        dictKeys,
		"values":      dictValues,
		"toList":      dictToList,
		"ofList":      dictOfList,
		"toMap":       dictToMap,
	})
}
