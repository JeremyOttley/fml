package stdlib

import (
	"fmt"

	"fml/internal/runtime"
)

func unwrapStringBuilder(fnName string, v runtime.Value) (*runtime.StringBuilderVal, error) {
	sb, ok := runtime.Deref(v).(*runtime.StringBuilderVal)
	if !ok {
		return nil, fmt.Errorf("%s: expected StringBuilder, got %v", fnName, v)
	}
	return sb, nil
}

// RegisterStringBuilder binds the mutable `StringBuilder` module into vm.
func RegisterStringBuilder(vm *runtime.VM) {
	sbCreate := &runtime.BuiltinVal{
		Name:  "StringBuilder.create",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			arg := runtime.Deref(args[0])
			switch v := arg.(type) {
			case runtime.UnitVal:
				return runtime.NewStringBuilderVal(0), nil
			case runtime.IntVal:
				return runtime.NewStringBuilderVal(int(v.V)), nil
			default:
				return nil, fmt.Errorf("StringBuilder.create: expected () or int capacity, got %v", arg)
			}
		},
	}

	sbAppend := &runtime.BuiltinVal{
		Name:  "StringBuilder.append",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sb, err := unwrapStringBuilder("StringBuilder.append", args[0])
			if err != nil {
				return nil, err
			}
			val := runtime.Deref(args[1])
			if sv, ok := val.(runtime.StringVal); ok {
				sb.Append(sv.V)
			} else {
				sb.Append(val.String())
			}
			return runtime.Unit, nil
		},
	}

	sbAppendLine := &runtime.BuiltinVal{
		Name:  "StringBuilder.appendLine",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sb, err := unwrapStringBuilder("StringBuilder.appendLine", args[0])
			if err != nil {
				return nil, err
			}
			val := runtime.Deref(args[1])
			if sv, ok := val.(runtime.StringVal); ok {
				sb.AppendLine(sv.V)
			} else {
				sb.AppendLine(val.String())
			}
			return runtime.Unit, nil
		},
	}

	sbClear := &runtime.BuiltinVal{
		Name:  "StringBuilder.clear",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sb, err := unwrapStringBuilder("StringBuilder.clear", args[0])
			if err != nil {
				return nil, err
			}
			sb.Clear()
			return runtime.Unit, nil
		},
	}

	sbLength := &runtime.BuiltinVal{
		Name:  "StringBuilder.length",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sb, err := unwrapStringBuilder("StringBuilder.length", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: int64(sb.RuneLen())}, nil
		},
	}

	sbToString := &runtime.BuiltinVal{
		Name:  "StringBuilder.toString",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sb, err := unwrapStringBuilder("StringBuilder.toString", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: sb.ToString()}, nil
		},
	}

	defineModuleRecord(vm, "StringBuilder", map[string]runtime.Value{
		"create":     sbCreate,
		"append":     sbAppend,
		"appendLine": sbAppendLine,
		"clear":      sbClear,
		"length":     sbLength,
		"toString":   sbToString,
	})
}
