package stdlib

import (
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"fmt"
	"math"
	"os"
	"regexp"
	"sort"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"fml/internal/runtime"
)

const (
	maxStringRepeatBytes int64 = 64 << 20
	maxRandomBytes       int64 = 16 << 20
	maxSleepMillis       int64 = math.MaxInt64 / int64(time.Millisecond)
)

func clampMillisToDuration(ms int64) time.Duration {
	if ms <= 0 {
		return 0
	}
	if ms > maxSleepMillis {
		return time.Duration(math.MaxInt64)
	}
	return time.Duration(ms) * time.Millisecond
}

type valueKeyIndex struct {
	ints    map[int64]int
	strings map[string]int
	floats  map[uint64]int
	bools   [2]int // index+1, 0 means unset
	unitIdx int    // index+1, 0 means unset
	other   map[uint64][]int
	keys    []runtime.Value
}

func newValueKeyIndex(hint int) *valueKeyIndex {
	return &valueKeyIndex{keys: make([]runtime.Value, 0, hint)}
}

const (
	fnvOffset64 uint64 = 14695981039346656037
	fnvPrime64  uint64 = 1099511628211
)

func fnvAddByte(h uint64, b byte) uint64 {
	h ^= uint64(b)
	h *= fnvPrime64
	return h
}

func fnvAddU64(h uint64, tag byte, u uint64) uint64 {
	h = fnvAddByte(h, tag)
	h = fnvAddByte(h, byte(u))
	h = fnvAddByte(h, byte(u>>8))
	h = fnvAddByte(h, byte(u>>16))
	h = fnvAddByte(h, byte(u>>24))
	h = fnvAddByte(h, byte(u>>32))
	h = fnvAddByte(h, byte(u>>40))
	h = fnvAddByte(h, byte(u>>48))
	h = fnvAddByte(h, byte(u>>56))
	return h
}

func fnvAddString(h uint64, s string) uint64 {
	for i := 0; i < len(s); i++ {
		h ^= uint64(s[i])
		h *= fnvPrime64
	}
	return h
}

func hashRuntimeVal(v runtime.Value) uint64 {
	return hashRuntimeValInto(fnvOffset64, v, 0)
}

func hashRuntimeValInto(h uint64, v runtime.Value, depth int) uint64 {
	v = runtime.Deref(v)
	if depth > 16 {
		return fnvAddByte(h, 'D')
	}
	switch tv := v.(type) {
	case runtime.UnitVal:
		return fnvAddByte(h, 'U')
	case runtime.BoolVal:
		h = fnvAddByte(h, 'B')
		if tv.V {
			return fnvAddByte(h, 1)
		}
		return fnvAddByte(h, 0)
	case runtime.IntVal:
		return fnvAddU64(h, 'I', uint64(tv.V))
	case runtime.FloatVal:
		f := tv.V
		if f == 0 {
			f = 0
		}
		return fnvAddU64(h, 'F', math.Float64bits(f))
	case runtime.StringVal:
		h = fnvAddU64(h, 'S', uint64(len(tv.V)))
		return fnvAddString(h, tv.V)
	case runtime.TupleVal:
		h = fnvAddU64(h, 'T', uint64(len(tv.Elems)))
		for _, e := range tv.Elems {
			h = hashRuntimeValInto(h, e, depth+1)
		}
		return h
	case *runtime.ListVal:
		h = fnvAddByte(h, 'L')
		curr := tv
		for curr != nil && !curr.Empty {
			h = hashRuntimeValInto(h, curr.Head, depth+1)
			curr = curr.Tail
		}
		return fnvAddByte(h, 0)
	case runtime.ADTVal:
		h = fnvAddU64(h, 'A', uint64(len(tv.TagName)))
		h = fnvAddString(h, tv.TagName)
		if tv.Payload != nil {
			h = hashRuntimeValInto(h, tv.Payload, depth+1)
		}
		return h
	default:
		s := v.String()
		h = fnvAddU64(h, 'X', uint64(len(s)))
		return fnvAddString(h, s)
	}
}

func (idx *valueKeyIndex) lookupOrInsert(key runtime.Value) (pos int, existed bool) {
	key = runtime.Deref(key)
	switch tv := key.(type) {
	case runtime.IntVal:
		if idx.ints == nil {
			idx.ints = make(map[int64]int)
		}
		if p, ok := idx.ints[tv.V]; ok {
			return p, true
		}
		p := len(idx.keys)
		idx.keys = append(idx.keys, key)
		idx.ints[tv.V] = p
		return p, false
	case runtime.StringVal:
		if idx.strings == nil {
			idx.strings = make(map[string]int)
		}
		if p, ok := idx.strings[tv.V]; ok {
			return p, true
		}
		p := len(idx.keys)
		idx.keys = append(idx.keys, key)
		idx.strings[tv.V] = p
		return p, false
	case runtime.BoolVal:
		slot := 0
		if tv.V {
			slot = 1
		}
		if idx.bools[slot] != 0 {
			return idx.bools[slot] - 1, true
		}
		p := len(idx.keys)
		idx.keys = append(idx.keys, key)
		idx.bools[slot] = p + 1
		return p, false
	case runtime.UnitVal:
		if idx.unitIdx != 0 {
			return idx.unitIdx - 1, true
		}
		p := len(idx.keys)
		idx.keys = append(idx.keys, key)
		idx.unitIdx = p + 1
		return p, false
	case runtime.FloatVal:
		f := tv.V
		if f == 0 {
			f = 0
		}
		bits := math.Float64bits(f)
		if idx.floats == nil {
			idx.floats = make(map[uint64]int)
		}
		if p, ok := idx.floats[bits]; ok {
			return p, true
		}
		p := len(idx.keys)
		idx.keys = append(idx.keys, key)
		idx.floats[bits] = p
		return p, false
	default:
		if idx.other == nil {
			idx.other = make(map[uint64][]int)
		}
		h := hashRuntimeVal(key)
		for _, p := range idx.other[h] {
			if runtime.CompareValues(idx.keys[p], key) == 0 {
				return p, true
			}
		}
		p := len(idx.keys)
		idx.keys = append(idx.keys, key)
		idx.other[h] = append(idx.other[h], p)
		return p, false
	}
}

// RegisterCombinators binds the `List`, `Array`, `String`, `Option`, `Result`,
// `Regex`, `Math`, `Time`, `Sys`, `Crypto`, and `Test` modules into vm.
// List combinators convert singly-linked lists to contiguous slices, loop over
// the slice, and rebuild the result list.
func RegisterCombinators(vm *runtime.VM) {
	registerListModule(vm)
	registerArrayModule(vm)
	registerStringModule(vm)
	registerOptionModule(vm)
	registerResultModule(vm)
	registerRegexModule(vm)
	registerMathModule(vm)
	registerTimeModule(vm)
	registerSysModule(vm)
	registerCryptoModule(vm)
	registerTestModule(vm)
	registerSliceHelper(vm)
	RegisterLazy(vm)
	RegisterSystems(vm)
	RegisterDataStructs(vm)
}

func clampInclusiveSliceBounds(n int64, hasStart bool, start int64, hasEnd bool, end int64) (int64, int64, bool) {
	if n <= 0 {
		return 0, 0, false
	}
	if !hasStart {
		start = 0
	} else if start < 0 {
		start = 0
	}
	if !hasEnd {
		end = n - 1
	} else if end >= n {
		end = n - 1
	}
	if start > end || start >= n || end < 0 {
		return 0, 0, false
	}
	return start, end, true
}

func sliceStringInclusive(s string, hasStart bool, start int64, hasEnd bool, end int64) string {
	if len(s) == 0 {
		return ""
	}
	// Fast path: check if ASCII; if non-ASCII encountered, count runes.
	ascii := true
	for i := 0; i < len(s); i++ {
		if s[i] >= utf8.RuneSelf {
			ascii = false
			break
		}
	}
	if ascii {
		lo, hi, ok := clampInclusiveSliceBounds(int64(len(s)), hasStart, start, hasEnd, end)
		if !ok {
			return ""
		}
		return s[lo : hi+1]
	}
	runeCount := int64(utf8.RuneCountInString(s))
	lo, hi, ok := clampInclusiveSliceBounds(runeCount, hasStart, start, hasEnd, end)
	if !ok {
		return ""
	}
	byteStart := 0
	var rIdx int64
	for rIdx < lo && byteStart < len(s) {
		_, sz := utf8.DecodeRuneInString(s[byteStart:])
		byteStart += sz
		rIdx++
	}
	byteEnd := byteStart
	for rIdx <= hi && byteEnd < len(s) {
		_, sz := utf8.DecodeRuneInString(s[byteEnd:])
		byteEnd += sz
		rIdx++
	}
	return s[byteStart:byteEnd]
}

func sliceArrayInclusive(av *runtime.ArrayVal, hasStart bool, start int64, hasEnd bool, end int64) *runtime.ArrayVal {
	lo, hi, ok := clampInclusiveSliceBounds(int64(len(av.Elems)), hasStart, start, hasEnd, end)
	if !ok {
		return &runtime.ArrayVal{Elems: nil}
	}
	count := int(hi - lo + 1)
	out := make([]runtime.Value, count)
	copy(out, av.Elems[lo:hi+1])
	return &runtime.ArrayVal{Elems: out}
}

func sliceListInclusive(lv *runtime.ListVal, hasStart bool, start int64, hasEnd bool, end int64) *runtime.ListVal {
	var n int64
	for cur := lv; cur != nil && !cur.Empty; cur = cur.Tail {
		n++
	}
	lo, hi, ok := clampInclusiveSliceBounds(n, hasStart, start, hasEnd, end)
	if !ok {
		return runtime.EmptyList
	}
	cur := lv
	for i := int64(0); i < lo; i++ {
		cur = cur.Tail
	}
	count := int(hi - lo + 1)
	slab := make([]runtime.ListVal, count)
	for i := 0; i < count; i++ {
		slab[i].Head = runtime.Deref(cur.Head)
		if i+1 < count {
			slab[i].Tail = &slab[i+1]
		} else {
			slab[i].Tail = runtime.EmptyList
		}
		cur = cur.Tail
	}
	return &slab[0]
}

func registerSliceHelper(vm *runtime.VM) {
	sliceFn := &runtime.BuiltinVal{
		Name:  "__slice",
		Arity: 5,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			hasStartVal, ok := runtime.Deref(args[0]).(runtime.BoolVal)
			if !ok {
				return nil, fmt.Errorf("__slice: expected bool for hasStart, got %v", args[0])
			}
			hasStart := hasStartVal.V
			start, err := expectInt("__slice", args[1])
			if err != nil {
				return nil, err
			}
			hasEndVal, ok := runtime.Deref(args[2]).(runtime.BoolVal)
			if !ok {
				return nil, fmt.Errorf("__slice: expected bool for hasEnd, got %v", args[2])
			}
			hasEnd := hasEndVal.V
			end, err := expectInt("__slice", args[3])
			if err != nil {
				return nil, err
			}
			switch v := runtime.Deref(args[4]).(type) {
			case runtime.StringVal:
				return runtime.StringVal{V: sliceStringInclusive(v.V, hasStart, start, hasEnd, end)}, nil
			case *runtime.ArrayVal:
				return sliceArrayInclusive(v, hasStart, start, hasEnd, end), nil
			case *runtime.ListVal:
				return sliceListInclusive(v, hasStart, start, hasEnd, end), nil
			case *runtime.BytesVal:
				return sliceBytesInclusive(v, hasStart, start, hasEnd, end), nil
			default:
				return nil, fmt.Errorf("cannot slice value of type %T", v)
			}
		},
	}
	vm.DefineGlobal("__slice", sliceFn)
}

func listToSlice(v runtime.Value) ([]runtime.Value, error) {
	lv, ok := runtime.Deref(v).(*runtime.ListVal)
	if !ok {
		return nil, fmt.Errorf("expected List, got %v", v)
	}
	var out []runtime.Value
	for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
		out = append(out, runtime.Deref(curr.Head))
	}
	return out, nil
}

func registerListModule(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")
	listIsEmpty := &runtime.BuiltinVal{
		Name:  "List.isEmpty",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			return runtime.BoolVal{V: !ok || lv == nil || lv.Empty}, nil
		},
	}
	listLength := &runtime.BuiltinVal{
		Name:  "List.length",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[0])
			}
			var n int64
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				n++
			}
			return runtime.IntVal{V: n}, nil
		},
	}
	listHead := &runtime.BuiltinVal{
		Name:  "List.head",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok || lv == nil || lv.Empty {
				return nil, fmt.Errorf("List.head: empty list")
			}
			return runtime.Deref(lv.Head), nil
		},
	}
	listTail := &runtime.BuiltinVal{
		Name:  "List.tail",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok || lv == nil || lv.Empty {
				return nil, fmt.Errorf("List.tail: empty list")
			}
			if lv.Tail == nil {
				return runtime.EmptyList, nil
			}
			return lv.Tail, nil
		},
	}
	listRev := &runtime.BuiltinVal{
		Name:  "List.rev",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[0])
			}
			acc := runtime.EmptyList
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				acc = &runtime.ListVal{Head: runtime.Deref(curr.Head), Tail: acc}
			}
			return acc, nil
		},
	}
	listMap := &runtime.BuiltinVal{
		Name:  "List.map",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			if lv == nil || lv.Empty {
				return runtime.EmptyList, nil
			}
			var sentinel runtime.ListVal
			tail := &sentinel
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				v, err := vm.Apply(fn, runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
				node := &runtime.ListVal{Head: v}
				tail.Tail = node
				tail = node
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}
	listFilter := &runtime.BuiltinVal{
		Name:  "List.filter",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			var sentinel runtime.ListVal
			tail := &sentinel
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				elem := runtime.Deref(curr.Head)
				res, err := vm.Apply(pred, elem)
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					node := &runtime.ListVal{Head: elem}
					tail.Tail = node
					tail = node
				}
			}
			if sentinel.Tail == nil {
				return runtime.EmptyList, nil
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}
	listFold := &runtime.BuiltinVal{
		Name:  "List.fold",
		Arity: 3,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			folder := runtime.Deref(args[0])
			state := runtime.Deref(args[1])
			lv, ok := runtime.Deref(args[2]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[2])
			}
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				var err error
				state, err = vm.Apply2(folder, state, runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
			}
			return state, nil
		},
	}
	listReduce := &runtime.BuiltinVal{
		Name:  "List.reduce",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			reducer := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			if lv == nil || lv.Empty {
				return nil, fmt.Errorf("List.reduce: empty list")
			}
			state := runtime.Deref(lv.Head)
			for curr := lv.Tail; curr != nil && !curr.Empty; curr = curr.Tail {
				var err error
				state, err = vm.Apply2(reducer, state, runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
			}
			return state, nil
		},
	}
	listSortBy := &runtime.BuiltinVal{
		Name:  "List.sortBy",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			proj := runtime.Deref(args[0])
			items, err := listToSlice(args[1])
			if err != nil {
				return nil, err
			}
			keys := make([]runtime.Value, len(items))
			for i, elem := range items {
				k, err := vm.Apply(proj, elem)
				if err != nil {
					return nil, err
				}
				keys[i] = runtime.Deref(k)
			}
			indices := make([]int, len(items))
			for i := range indices {
				indices[i] = i
			}
			sort.SliceStable(indices, func(i, j int) bool {
				return runtime.CompareValues(keys[indices[i]], keys[indices[j]]) < 0
			})
			sorted := make([]runtime.Value, len(items))
			for i, idx := range indices {
				sorted[i] = items[idx]
			}
			return runtime.SliceToList(sorted), nil
		},
	}
	listSum := &runtime.BuiltinVal{
		Name:  "List.sum",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[0])
			}
			if lv == nil || lv.Empty {
				return runtime.IntVal{V: 0}, nil
			}
			if _, isFloat := runtime.Deref(lv.Head).(runtime.FloatVal); isFloat {
				var sum float64
				for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
					v, err := expectFloat("List.sum", runtime.Deref(curr.Head))
					if err != nil {
						return nil, err
					}
					sum += v
				}
				return runtime.FloatVal{V: sum}, nil
			}
			var sum int64
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				v, err := expectInt("List.sum", runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
				sum += v
			}
			return runtime.IntVal{V: sum}, nil
		},
	}
	listTryFind := &runtime.BuiltinVal{
		Name:  "List.tryFind",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				elem := runtime.Deref(curr.Head)
				res, err := vm.Apply(pred, elem)
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: elem}, nil
				}
			}
			return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
		},
	}
	listExists := &runtime.BuiltinVal{
		Name:  "List.exists",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				res, err := vm.Apply(pred, runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					return runtime.BoolVal{V: true}, nil
				}
			}
			return runtime.BoolVal{V: false}, nil
		},
	}
	listForall := &runtime.BuiltinVal{
		Name:  "List.forall",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				res, err := vm.Apply(pred, runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); !ok || !bv.V {
					return runtime.BoolVal{V: false}, nil
				}
			}
			return runtime.BoolVal{V: true}, nil
		},
	}
	listZip := &runtime.BuiltinVal{
		Name:  "List.zip",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv1, ok1 := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok1 {
				return nil, fmt.Errorf("expected List, got %v", args[0])
			}
			lv2, ok2 := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok2 {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			var sentinel runtime.ListVal
			tail := &sentinel
			c1, c2 := lv1, lv2
			for c1 != nil && !c1.Empty && c2 != nil && !c2.Empty {
				node := &runtime.ListVal{
					Head: runtime.TupleVal{Elems: []runtime.Value{runtime.Deref(c1.Head), runtime.Deref(c2.Head)}},
				}
				tail.Tail = node
				tail = node
				c1 = c1.Tail
				c2 = c2.Tail
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}
	listPartition := &runtime.BuiltinVal{
		Name:  "List.partition",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			var trueSent, falseSent runtime.ListVal
			trueTail := &trueSent
			falseTail := &falseSent
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				elem := runtime.Deref(curr.Head)
				res, err := vm.Apply(pred, elem)
				if err != nil {
					return nil, err
				}
				node := &runtime.ListVal{Head: elem}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					trueTail.Tail = node
					trueTail = node
				} else {
					falseTail.Tail = node
					falseTail = node
				}
			}
			trueTail.Tail = runtime.EmptyList
			falseTail.Tail = runtime.EmptyList
			return runtime.TupleVal{Elems: []runtime.Value{
				trueSent.Tail,
				falseSent.Tail,
			}}, nil
		},
	}
	listChoose := &runtime.BuiltinVal{
		Name:  "List.choose",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			chooser := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			var sentinel runtime.ListVal
			tail := &sentinel
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				res, err := vm.Apply(chooser, runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
				if adt, ok := runtime.Deref(res).(runtime.ADTVal); ok && adt.TagName == "Some" {
					node := &runtime.ListVal{Head: runtime.Deref(adt.Payload)}
					tail.Tail = node
					tail = node
				}
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}
	listCollect := &runtime.BuiltinVal{
		Name:  "List.collect",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			mapper := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			var sentinel runtime.ListVal
			tail := &sentinel
			var slab []runtime.ListVal
			slabIdx := 0
			const collectSlabSize = 32
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				subListVal, err := vm.Apply(mapper, runtime.Deref(curr.Head))
				if err != nil {
					return nil, err
				}
				subLV, ok := runtime.Deref(subListVal).(*runtime.ListVal)
				if !ok {
					return nil, fmt.Errorf("expected List, got %v", subListVal)
				}
				for sub := subLV; sub != nil && !sub.Empty; sub = sub.Tail {
					if slabIdx >= len(slab) {
						slab = make([]runtime.ListVal, collectSlabSize)
						slabIdx = 0
					}
					node := &slab[slabIdx]
					slabIdx++
					node.Head = runtime.Deref(sub.Head)
					tail.Tail = node
					tail = node
				}
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}
	listInit := &runtime.BuiltinVal{
		Name:  "List.init",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			countI64, err := expectInt("List.init", args[0])
			if err != nil {
				return nil, err
			}
			count := int(countI64)
			fn := runtime.Deref(args[1])
			if count <= 0 {
				return runtime.EmptyList, nil
			}
			var sentinel runtime.ListVal
			tail := &sentinel
			for i := 0; i < count; i++ {
				v, err := vm.Apply(fn, runtime.IntVal{V: int64(i)})
				if err != nil {
					return nil, err
				}
				node := &runtime.ListVal{Head: runtime.Deref(v)}
				tail.Tail = node
				tail = node
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}
	listDistinct := &runtime.BuiltinVal{
		Name:  "List.distinct",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[0])
			}
			if lv == nil || lv.Empty {
				return runtime.EmptyList, nil
			}
			idx := newValueKeyIndex(8)
			var sentinel runtime.ListVal
			tail := &sentinel
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				elem := runtime.Deref(curr.Head)
				if _, existed := idx.lookupOrInsert(elem); !existed {
					node := &runtime.ListVal{Head: elem}
					tail.Tail = node
					tail = node
				}
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}
	listDistinctBy := &runtime.BuiltinVal{
		Name:  "List.distinctBy",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			proj := runtime.Deref(args[0])
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			if lv == nil || lv.Empty {
				return runtime.EmptyList, nil
			}
			idx := newValueKeyIndex(8)
			var sentinel runtime.ListVal
			tail := &sentinel
			for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
				elem := runtime.Deref(curr.Head)
				kv, err := vm.Apply(proj, elem)
				if err != nil {
					return nil, err
				}
				key := runtime.Deref(kv)
				if _, existed := idx.lookupOrInsert(key); !existed {
					node := &runtime.ListVal{Head: elem}
					tail.Tail = node
					tail = node
				}
			}
			tail.Tail = runtime.EmptyList
			return sentinel.Tail, nil
		},
	}
	listGroupBy := &runtime.BuiltinVal{
		Name:  "List.groupBy",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			proj := runtime.Deref(args[0])
			items, err := listToSlice(args[1])
			if err != nil {
				return nil, err
			}
			idx := newValueKeyIndex(len(items))
			var groups [][]runtime.Value
			for _, elem := range items {
				kv, err := vm.Apply(proj, elem)
				if err != nil {
					return nil, err
				}
				key := runtime.Deref(kv)
				pos, existed := idx.lookupOrInsert(key)
				if existed {
					groups[pos] = append(groups[pos], elem)
				} else {
					groups = append(groups, []runtime.Value{elem})
				}
			}
			out := make([]runtime.Value, len(idx.keys))
			for i, k := range idx.keys {
				out[i] = runtime.TupleVal{Elems: []runtime.Value{k, runtime.SliceToList(groups[i])}}
			}
			return runtime.SliceToList(out), nil
		},
	}
	listChunkBySize := &runtime.BuiltinVal{
		Name:  "List.chunkBySize",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sizeI64, err := expectInt("List.chunkBySize", args[0])
			if err != nil {
				return nil, err
			}
			size := int(sizeI64)
			if size <= 0 {
				return nil, fmt.Errorf("List.chunkBySize: size must be positive, got %d", size)
			}
			lv, ok := runtime.Deref(args[1]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("expected List, got %v", args[1])
			}
			var outerSent runtime.ListVal
			outerTail := &outerSent
			curr := lv
			for curr != nil && !curr.Empty {
				var chunkSent runtime.ListVal
				chunkTail := &chunkSent
				for k := 0; k < size && curr != nil && !curr.Empty; k++ {
					node := &runtime.ListVal{Head: runtime.Deref(curr.Head)}
					chunkTail.Tail = node
					chunkTail = node
					curr = curr.Tail
				}
				chunkTail.Tail = runtime.EmptyList
				outerNode := &runtime.ListVal{Head: chunkSent.Tail}
				outerTail.Tail = outerNode
				outerTail = outerNode
			}
			outerTail.Tail = runtime.EmptyList
			return outerSent.Tail, nil
		},
	}
	listWindowed := &runtime.BuiltinVal{
		Name:  "List.windowed",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sizeI64, err := expectInt("List.windowed", args[0])
			if err != nil {
				return nil, err
			}
			size := int(sizeI64)
			if size <= 0 {
				return nil, fmt.Errorf("List.windowed: size must be positive, got %d", size)
			}
			items, err := listToSlice(args[1])
			if err != nil {
				return nil, err
			}
			if size > len(items) {
				return runtime.EmptyList, nil
			}
			numWindows := len(items) - size + 1
			windows := make([]runtime.Value, numWindows)
			for i := 0; i < numWindows; i++ {
				windows[i] = runtime.SliceToList(items[i : i+size])
			}
			return runtime.SliceToList(windows), nil
		},
	}

	listRangeStep := &runtime.BuiltinVal{
		Name:  "List.rangeStep",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			start, err := expectInt("List.rangeStep", args[0])
			if err != nil {
				return nil, err
			}
			step, err := expectInt("List.rangeStep", args[1])
			if err != nil {
				return nil, err
			}
			stop, err := expectInt("List.rangeStep", args[2])
			if err != nil {
				return nil, err
			}
			count, err := rangeStepCount(start, step, stop)
			if err != nil {
				return nil, err
			}
			if count == 0 {
				return runtime.EmptyList, nil
			}
			slab := make([]runtime.ListVal, count)
			v := start
			for i := 0; i < count; i++ {
				slab[i].Head = runtime.IntVal{V: v}
				if i+1 < count {
					slab[i].Tail = &slab[i+1]
					v += step
				} else {
					slab[i].Tail = runtime.EmptyList
				}
			}
			return &slab[0], nil
		},
	}

	listSlice := &runtime.BuiltinVal{
		Name:  "List.slice",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			start, err := expectInt("List.slice", args[0])
			if err != nil {
				return nil, err
			}
			end, err := expectInt("List.slice", args[1])
			if err != nil {
				return nil, err
			}
			lv, ok := runtime.Deref(args[2]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("List.slice: expected List, got %v", args[2])
			}
			return sliceListInclusive(lv, true, start, true, end), nil
		},
	}

	defineModuleRecord(vm, "List", map[string]runtime.Value{
		"empty":       runtime.EmptyList,
		"isEmpty":     listIsEmpty,
		"length":      listLength,
		"head":        listHead,
		"tail":        listTail,
		"rev":         listRev,
		"map":         listMap,
		"filter":      listFilter,
		"fold":        listFold,
		"reduce":      listReduce,
		"sortBy":      listSortBy,
		"sum":         listSum,
		"tryFind":     listTryFind,
		"exists":      listExists,
		"forall":      listForall,
		"zip":         listZip,
		"partition":   listPartition,
		"choose":      listChoose,
		"collect":     listCollect,
		"init":        listInit,
		"distinct":    listDistinct,
		"distinctBy":  listDistinctBy,
		"groupBy":     listGroupBy,
		"chunkBySize": listChunkBySize,
		"windowed":    listWindowed,
		"rangeStep":   listRangeStep,
		"slice":       listSlice,
	})
}

func rangeStepCount(start, step, stop int64) (int, error) {
	if step == 0 {
		return 0, fmt.Errorf("range step cannot be 0")
	}
	var span, ustep uint64
	if step > 0 {
		if start > stop {
			return 0, nil
		}
		span = uint64(stop) - uint64(start)
		ustep = uint64(step)
	} else {
		if start < stop {
			return 0, nil
		}
		span = uint64(start) - uint64(stop)
		ustep = uint64(-step)
	}
	n := span/ustep + 1
	if n > math.MaxInt32 {
		return 0, fmt.Errorf("range length %d exceeds limit", n)
	}
	return int(n), nil
}

func registerArrayModule(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")
	arrLength := &runtime.BuiltinVal{
		Name:  "Array.length",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			av, ok := runtime.Deref(args[0]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.length: expected Array, got %v", args[0])
			}
			return runtime.IntVal{V: int64(av.Len())}, nil
		},
	}
	arrGet := &runtime.BuiltinVal{
		Name:  "Array.get",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			av, ok := runtime.Deref(args[0]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.get: expected Array, got %v", args[0])
			}
			idxI64, err := expectInt("Array.get", args[1])
			if err != nil {
				return nil, err
			}
			idx := int(idxI64)
			elem, valid := av.Get(idx)
			if !valid {
				return nil, fmt.Errorf("Array.get: index %d out of bounds [0, %d)", idx, av.Len())
			}
			return runtime.Deref(elem), nil
		},
	}
	arrSet := &runtime.BuiltinVal{
		Name:  "Array.set",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			av, ok := runtime.Deref(args[0]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.set: expected Array, got %v", args[0])
			}
			idxI64, err := expectInt("Array.set", args[1])
			if err != nil {
				return nil, err
			}
			idx := int(idxI64)
			if !av.Set(idx, runtime.Deref(args[2])) {
				return nil, fmt.Errorf("Array.set: index %d out of bounds [0, %d)", idx, av.Len())
			}
			return runtime.Unit, nil
		},
	}
	arrMap := &runtime.BuiltinVal{
		Name:  "Array.map",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			av, ok := runtime.Deref(args[1]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.map: expected Array, got %v", args[1])
			}
			n := av.Len()
			out := make([]runtime.Value, n)
			for i := 0; i < n; i++ {
				elem, _ := av.Get(i)
				v, err := vm.Apply(fn, runtime.Deref(elem))
				if err != nil {
					return nil, err
				}
				out[i] = v
			}
			return &runtime.ArrayVal{Elems: out}, nil
		},
	}
	arrFilter := &runtime.BuiltinVal{
		Name:  "Array.filter",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			av, ok := runtime.Deref(args[1]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.filter: expected Array, got %v", args[1])
			}
			n := av.Len()
			var kept []runtime.Value
			for i := 0; i < n; i++ {
				elem, _ := av.Get(i)
				v := runtime.Deref(elem)
				res, err := vm.Apply(pred, v)
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					kept = append(kept, v)
				}
			}
			return &runtime.ArrayVal{Elems: kept}, nil
		},
	}
	arrFold := &runtime.BuiltinVal{
		Name:  "Array.fold",
		Arity: 3,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			folder := runtime.Deref(args[0])
			state := runtime.Deref(args[1])
			av, ok := runtime.Deref(args[2]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.fold: expected Array, got %v", args[2])
			}
			n := av.Len()
			for i := 0; i < n; i++ {
				elem, _ := av.Get(i)
				var err error
				state, err = vm.Apply2(folder, state, runtime.Deref(elem))
				if err != nil {
					return nil, err
				}
			}
			return state, nil
		},
	}
	arrOfList := &runtime.BuiltinVal{
		Name:  "Array.ofList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			items, err := listToSlice(args[0])
			if err != nil {
				return nil, err
			}
			return &runtime.ArrayVal{Elems: items}, nil
		},
	}
	arrToList := &runtime.BuiltinVal{
		Name:  "Array.toList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			av, ok := runtime.Deref(args[0]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.toList: expected Array, got %v", args[0])
			}
			res := runtime.EmptyList
			for i := av.Len() - 1; i >= 0; i-- {
				elem, _ := av.Get(i)
				res = &runtime.ListVal{Head: elem, Tail: res}
			}
			return res, nil
		},
	}
	arrInit := &runtime.BuiltinVal{
		Name:  "Array.init",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			countI64, err := expectInt("Array.init", args[0])
			if err != nil {
				return nil, err
			}
			count := int(countI64)
			fn := runtime.Deref(args[1])
			if count <= 0 {
				return &runtime.ArrayVal{Elems: nil}, nil
			}
			out := make([]runtime.Value, count)
			for i := 0; i < count; i++ {
				v, err := vm.Apply(fn, runtime.IntVal{V: int64(i)})
				if err != nil {
					return nil, err
				}
				out[i] = runtime.Deref(v)
			}
			return &runtime.ArrayVal{Elems: out}, nil
		},
	}
	arrFind := &runtime.BuiltinVal{
		Name:  "Array.find",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			av, ok := runtime.Deref(args[1]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.find: expected Array, got %v", args[1])
			}
			n := av.Len()
			for i := 0; i < n; i++ {
				elem, _ := av.Get(i)
				v := runtime.Deref(elem)
				res, err := vm.Apply(pred, v)
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					return v, nil
				}
			}
			return nil, fmt.Errorf("Array.find: no element matching predicate")
		},
	}
	arrTryFind := &runtime.BuiltinVal{
		Name:  "Array.tryFind",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			av, ok := runtime.Deref(args[1]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.tryFind: expected Array, got %v", args[1])
			}
			n := av.Len()
			for i := 0; i < n; i++ {
				elem, _ := av.Get(i)
				v := runtime.Deref(elem)
				res, err := vm.Apply(pred, v)
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: v}, nil
				}
			}
			return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
		},
	}
	arrExists := &runtime.BuiltinVal{
		Name:  "Array.exists",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			av, ok := runtime.Deref(args[1]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.exists: expected Array, got %v", args[1])
			}
			n := av.Len()
			for i := 0; i < n; i++ {
				elem, _ := av.Get(i)
				res, err := vm.Apply(pred, runtime.Deref(elem))
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					return runtime.BoolVal{V: true}, nil
				}
			}
			return runtime.BoolVal{V: false}, nil
		},
	}
	arrForall := &runtime.BuiltinVal{
		Name:  "Array.forall",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			av, ok := runtime.Deref(args[1]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.forall: expected Array, got %v", args[1])
			}
			n := av.Len()
			for i := 0; i < n; i++ {
				elem, _ := av.Get(i)
				res, err := vm.Apply(pred, runtime.Deref(elem))
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); !ok || !bv.V {
					return runtime.BoolVal{V: false}, nil
				}
			}
			return runtime.BoolVal{V: true}, nil
		},
	}
	arrSort := &runtime.BuiltinVal{
		Name:  "Array.sort",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			av, ok := runtime.Deref(args[0]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.sort: expected Array, got %v", args[0])
			}
			sorted := av.Snapshot()
			for i, elem := range sorted {
				sorted[i] = runtime.Deref(elem)
			}
			sort.SliceStable(sorted, func(i, j int) bool {
				return runtime.CompareValues(sorted[i], sorted[j]) < 0
			})
			return &runtime.ArrayVal{Elems: sorted}, nil
		},
	}
	arrSortBy := &runtime.BuiltinVal{
		Name:  "Array.sortBy",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			proj := runtime.Deref(args[0])
			av, ok := runtime.Deref(args[1]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.sortBy: expected Array, got %v", args[1])
			}
			elems := av.Snapshot()
			keys := make([]runtime.Value, len(elems))
			for i, elem := range elems {
				k, err := vm.Apply(proj, runtime.Deref(elem))
				if err != nil {
					return nil, err
				}
				keys[i] = runtime.Deref(k)
			}
			indices := make([]int, len(elems))
			for i := range indices {
				indices[i] = i
			}
			sort.SliceStable(indices, func(i, j int) bool {
				return runtime.CompareValues(keys[indices[i]], keys[indices[j]]) < 0
			})
			sorted := make([]runtime.Value, len(elems))
			for i, idx := range indices {
				sorted[i] = runtime.Deref(elems[idx])
			}
			return &runtime.ArrayVal{Elems: sorted}, nil
		},
	}
	arrRev := &runtime.BuiltinVal{
		Name:  "Array.rev",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			av, ok := runtime.Deref(args[0]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.rev: expected Array, got %v", args[0])
			}
			n := av.Len()
			out := make([]runtime.Value, n)
			for i := 0; i < n; i++ {
				elem, _ := av.Get(n - 1 - i)
				out[i] = runtime.Deref(elem)
			}
			return &runtime.ArrayVal{Elems: out}, nil
		},
	}
	arrAppend := &runtime.BuiltinVal{
		Name:  "Array.append",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			av1, ok1 := runtime.Deref(args[0]).(*runtime.ArrayVal)
			av2, ok2 := runtime.Deref(args[1]).(*runtime.ArrayVal)
			if !ok1 || !ok2 {
				return nil, fmt.Errorf("Array.append: expected two Arrays")
			}
			n1 := av1.Len()
			n2 := av2.Len()
			out := make([]runtime.Value, n1+n2)
			for i := 0; i < n1; i++ {
				elem, _ := av1.Get(i)
				out[i] = runtime.Deref(elem)
			}
			for i := 0; i < n2; i++ {
				elem, _ := av2.Get(i)
				out[n1+i] = runtime.Deref(elem)
			}
			return &runtime.ArrayVal{Elems: out}, nil
		},
	}
	arrSub := &runtime.BuiltinVal{
		Name:  "Array.sub",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			av, ok := runtime.Deref(args[0]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.sub: expected Array, got %v", args[0])
			}
			startI64, err := expectInt("Array.sub", args[1])
			if err != nil {
				return nil, err
			}
			countI64, err := expectInt("Array.sub", args[2])
			if err != nil {
				return nil, err
			}
			n := av.Len()
			if startI64 < 0 || countI64 < 0 || startI64 > int64(n) || countI64 > int64(n)-startI64 {
				return nil, fmt.Errorf("Array.sub: range [%d, +%d) out of bounds [0, %d)", startI64, countI64, n)
			}
			start := int(startI64)
			count := int(countI64)
			if count == 0 {
				return &runtime.ArrayVal{}, nil
			}
			out := make([]runtime.Value, count)
			for i := 0; i < count; i++ {
				elem, _ := av.Get(start + i)
				out[i] = runtime.Deref(elem)
			}
			return &runtime.ArrayVal{Elems: out}, nil
		},
	}

	arrRangeStep := &runtime.BuiltinVal{
		Name:  "Array.rangeStep",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			start, err := expectInt("Array.rangeStep", args[0])
			if err != nil {
				return nil, err
			}
			step, err := expectInt("Array.rangeStep", args[1])
			if err != nil {
				return nil, err
			}
			stop, err := expectInt("Array.rangeStep", args[2])
			if err != nil {
				return nil, err
			}
			count, err := rangeStepCount(start, step, stop)
			if err != nil {
				return nil, err
			}
			if count == 0 {
				return &runtime.ArrayVal{Elems: nil}, nil
			}
			out := make([]runtime.Value, count)
			v := start
			for i := 0; i < count; i++ {
				out[i] = runtime.IntVal{V: v}
				if i+1 < count {
					v += step
				}
			}
			return &runtime.ArrayVal{Elems: out}, nil
		},
	}

	arrSlice := &runtime.BuiltinVal{
		Name:  "Array.slice",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			start, err := expectInt("Array.slice", args[0])
			if err != nil {
				return nil, err
			}
			end, err := expectInt("Array.slice", args[1])
			if err != nil {
				return nil, err
			}
			av, ok := runtime.Deref(args[2]).(*runtime.ArrayVal)
			if !ok {
				return nil, fmt.Errorf("Array.slice: expected Array, got %v", args[2])
			}
			return sliceArrayInclusive(av, true, start, true, end), nil
		},
	}

	defineModuleRecord(vm, "Array", map[string]runtime.Value{
		"length":    arrLength,
		"get":       arrGet,
		"set":       arrSet,
		"map":       arrMap,
		"filter":    arrFilter,
		"fold":      arrFold,
		"ofList":    arrOfList,
		"toList":    arrToList,
		"init":      arrInit,
		"find":      arrFind,
		"tryFind":   arrTryFind,
		"exists":    arrExists,
		"forall":    arrForall,
		"sort":      arrSort,
		"sortBy":    arrSortBy,
		"rev":       arrRev,
		"append":    arrAppend,
		"sub":       arrSub,
		"rangeStep": arrRangeStep,
		"slice":     arrSlice,
	})
}

func substringRunes(s string, startI64, lengthI64 int64) string {
	if startI64 < 0 {
		startI64 = 0
	}
	if lengthI64 <= 0 || len(s) == 0 || startI64 >= int64(len(s)) {
		return ""
	}
	i := 0
	var rIdx int64
	for rIdx < startI64 && i < len(s) {
		if s[i] < utf8.RuneSelf {
			i++
		} else {
			_, sz := utf8.DecodeRuneInString(s[i:])
			i += sz
		}
		rIdx++
	}
	if i >= len(s) {
		return ""
	}
	startByte := i
	rem := lengthI64
	hasInvalidUTF8 := false
	for rem > 0 && i < len(s) {
		if s[i] < utf8.RuneSelf {
			i++
		} else {
			r, sz := utf8.DecodeRuneInString(s[i:])
			if r == utf8.RuneError && sz == 1 {
				hasInvalidUTF8 = true
			}
			i += sz
		}
		rem--
	}
	sub := s[startByte:i]
	if hasInvalidUTF8 {
		return string([]rune(sub))
	}
	return sub
}

func splitLinesToList(s string, trimTrailingNewline bool) *runtime.ListVal {
	if trimTrailingNewline && len(s) > 0 && s[len(s)-1] == '\n' {
		s = s[:len(s)-1]
		if len(s) > 0 && s[len(s)-1] == '\r' {
			s = s[:len(s)-1]
		}
	}
	if len(s) == 0 {
		return runtime.EmptyList
	}
	var sentinel runtime.ListVal
	tail := &sentinel
	for {
		nl := strings.IndexByte(s, '\n')
		if nl < 0 {
			node := &runtime.ListVal{Head: runtime.StringVal{V: s}}
			tail.Tail = node
			tail = node
			break
		}
		line := s[:nl]
		if len(line) > 0 && line[len(line)-1] == '\r' {
			line = line[:len(line)-1]
		}
		node := &runtime.ListVal{Head: runtime.StringVal{V: line}}
		tail.Tail = node
		tail = node
		s = s[nl+1:]
	}
	tail.Tail = runtime.EmptyList
	return sentinel.Tail
}

func registerStringModule(vm *runtime.VM) {
	strLength := &runtime.BuiltinVal{
		Name:  "String.length",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("String.length", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: int64(utf8.RuneCountInString(s))}, nil
		},
	}
	strTrim := &runtime.BuiltinVal{
		Name:  "String.trim",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("String.trim", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: strings.TrimSpace(s)}, nil
		},
	}
	strSplit := &runtime.BuiltinVal{
		Name:  "String.split",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sep, err := expectString("String.split", args[0])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.split", args[1])
			if err != nil {
				return nil, err
			}
			parts := strings.Split(s, sep)
			vals := make([]runtime.Value, len(parts))
			for i, p := range parts {
				vals[i] = runtime.StringVal{V: p}
			}
			return runtime.SliceToList(vals), nil
		},
	}
	strJoin := &runtime.BuiltinVal{
		Name:  "String.join",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sep, err := expectString("String.join", args[0])
			if err != nil {
				return nil, err
			}
			items, err := listToSlice(args[1])
			if err != nil {
				return nil, err
			}
			parts := make([]string, len(items))
			for i, it := range items {
				parts[i] = it.String()
			}
			return runtime.StringVal{V: strings.Join(parts, sep)}, nil
		},
	}
	strContains := &runtime.BuiltinVal{
		Name:  "String.contains",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sub, err := expectString("String.contains", args[0])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.contains", args[1])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: strings.Contains(s, sub)}, nil
		},
	}
	strToUpper := &runtime.BuiltinVal{
		Name:  "String.toUpper",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("String.toUpper", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: strings.ToUpper(s)}, nil
		},
	}
	strToLower := &runtime.BuiltinVal{
		Name:  "String.toLower",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("String.toLower", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: strings.ToLower(s)}, nil
		},
	}
	strStartsWith := &runtime.BuiltinVal{
		Name:  "String.startsWith",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			prefix, err := expectString("String.startsWith", args[0])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.startsWith", args[1])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: strings.HasPrefix(s, prefix)}, nil
		},
	}
	strEndsWith := &runtime.BuiltinVal{
		Name:  "String.endsWith",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			suffix, err := expectString("String.endsWith", args[0])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.endsWith", args[1])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: strings.HasSuffix(s, suffix)}, nil
		},
	}
	strReplace := &runtime.BuiltinVal{
		Name:  "String.replace",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			oldSub, err := expectString("String.replace", args[0])
			if err != nil {
				return nil, err
			}
			newSub, err := expectString("String.replace", args[1])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.replace", args[2])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: strings.ReplaceAll(s, oldSub, newSub)}, nil
		},
	}
	strIndexOf := &runtime.BuiltinVal{
		Name:  "String.indexOf",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sub, err := expectString("String.indexOf", args[0])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.indexOf", args[1])
			if err != nil {
				return nil, err
			}
			idx := strings.Index(s, sub)
			if idx < 0 {
				return runtime.IntVal{V: -1}, nil
			}
			return runtime.IntVal{V: int64(utf8.RuneCountInString(s[:idx]))}, nil
		},
	}
	strSubstring := &runtime.BuiltinVal{
		Name:  "String.substring",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			startI64, err := expectInt("String.substring", args[0])
			if err != nil {
				return nil, err
			}
			lengthI64, err := expectInt("String.substring", args[1])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.substring", args[2])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: substringRunes(s, startI64, lengthI64)}, nil
		},
	}
	strIsEmpty := &runtime.BuiltinVal{
		Name:  "String.isEmpty",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("String.isEmpty", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: len(s) == 0}, nil
		},
	}
	strLastIndexOf := &runtime.BuiltinVal{
		Name:  "String.lastIndexOf",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sub, err := expectString("String.lastIndexOf", args[0])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.lastIndexOf", args[1])
			if err != nil {
				return nil, err
			}
			idx := strings.LastIndex(s, sub)
			if idx < 0 {
				return runtime.IntVal{V: -1}, nil
			}
			return runtime.IntVal{V: int64(utf8.RuneCountInString(s[:idx]))}, nil
		},
	}
	strRepeat := &runtime.BuiltinVal{
		Name:  "String.repeat",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			countI64, err := expectInt("String.repeat", args[0])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.repeat", args[1])
			if err != nil {
				return nil, err
			}
			if countI64 <= 0 || len(s) == 0 {
				return runtime.StringVal{V: ""}, nil
			}
			if countI64 > maxStringRepeatBytes/int64(len(s)) {
				return nil, fmt.Errorf("String.repeat: resulting length exceeds maximum (%d bytes)", maxStringRepeatBytes)
			}
			return runtime.StringVal{V: strings.Repeat(s, int(countI64))}, nil
		},
	}
	strPadLeft := &runtime.BuiltinVal{
		Name:  "String.padLeft",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			widthI64, err := expectInt("String.padLeft", args[0])
			if err != nil {
				return nil, err
			}
			padStr, err := expectString("String.padLeft", args[1])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.padLeft", args[2])
			if err != nil {
				return nil, err
			}
			runeLen := int64(utf8.RuneCountInString(s))
			if runeLen >= widthI64 {
				return runtime.StringVal{V: s}, nil
			}
			if padStr == "" {
				padStr = " "
			}
			padUnit := string([]rune(padStr)[0])
			padCount := widthI64 - runeLen
			if padCount > maxStringRepeatBytes/int64(len(padUnit)) || padCount*int64(len(padUnit)) > maxStringRepeatBytes-int64(len(s)) {
				return nil, fmt.Errorf("String.padLeft: resulting length exceeds maximum (%d bytes)", maxStringRepeatBytes)
			}
			return runtime.StringVal{V: strings.Repeat(padUnit, int(padCount)) + s}, nil
		},
	}
	strPadRight := &runtime.BuiltinVal{
		Name:  "String.padRight",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			widthI64, err := expectInt("String.padRight", args[0])
			if err != nil {
				return nil, err
			}
			padStr, err := expectString("String.padRight", args[1])
			if err != nil {
				return nil, err
			}
			s, err := expectString("String.padRight", args[2])
			if err != nil {
				return nil, err
			}
			runeLen := int64(utf8.RuneCountInString(s))
			if runeLen >= widthI64 {
				return runtime.StringVal{V: s}, nil
			}
			if padStr == "" {
				padStr = " "
			}
			padUnit := string([]rune(padStr)[0])
			padCount := widthI64 - runeLen
			if padCount > maxStringRepeatBytes/int64(len(padUnit)) || padCount*int64(len(padUnit)) > maxStringRepeatBytes-int64(len(s)) {
				return nil, fmt.Errorf("String.padRight: resulting length exceeds maximum (%d bytes)", maxStringRepeatBytes)
			}
			return runtime.StringVal{V: s + strings.Repeat(padUnit, int(padCount))}, nil
		},
	}
	strLines := &runtime.BuiltinVal{
		Name:  "String.lines",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			raw, err := expectString("String.lines", args[0])
			if err != nil {
				return nil, err
			}
			return splitLinesToList(raw, false), nil
		},
	}
	strRev := &runtime.BuiltinVal{
		Name:  "String.rev",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			raw, err := expectString("String.rev", args[0])
			if err != nil {
				return nil, err
			}
			runes := []rune(raw)
			for i, j := 0, len(runes)-1; i < j; i, j = i+1, j-1 {
				runes[i], runes[j] = runes[j], runes[i]
			}
			return runtime.StringVal{V: string(runes)}, nil
		},
	}
	strForall := &runtime.BuiltinVal{
		Name:  "String.forall",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			s, err := expectString("String.forall", args[1])
			if err != nil {
				return nil, err
			}
			for _, r := range s {
				res, err := vm.Apply(pred, runtime.StringVal{V: string(r)})
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); !ok || !bv.V {
					return runtime.BoolVal{V: false}, nil
				}
			}
			return runtime.BoolVal{V: true}, nil
		},
	}
	strExists := &runtime.BuiltinVal{
		Name:  "String.exists",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			s, err := expectString("String.exists", args[1])
			if err != nil {
				return nil, err
			}
			for _, r := range s {
				res, err := vm.Apply(pred, runtime.StringVal{V: string(r)})
				if err != nil {
					return nil, err
				}
				if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
					return runtime.BoolVal{V: true}, nil
				}
			}
			return runtime.BoolVal{V: false}, nil
		},
	}

	strSlice := &runtime.BuiltinVal{
		Name:  "String.slice",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			start, err := expectInt("String.slice", args[0])
			if err != nil {
				return nil, err
			}
			end, err := expectInt("String.slice", args[1])
			if err != nil {
				return nil, err
			}
			sv, err := expectString("String.slice", args[2])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: sliceStringInclusive(sv, true, start, true, end)}, nil
		},
	}

	defineModuleRecord(vm, "String", map[string]runtime.Value{
		"length":      strLength,
		"isEmpty":     strIsEmpty,
		"trim":        strTrim,
		"split":       strSplit,
		"join":        strJoin,
		"contains":    strContains,
		"toUpper":     strToUpper,
		"toLower":     strToLower,
		"startsWith":  strStartsWith,
		"endsWith":    strEndsWith,
		"replace":     strReplace,
		"indexOf":     strIndexOf,
		"lastIndexOf": strLastIndexOf,
		"substring":   strSubstring,
		"slice":       strSlice,
		"repeat":      strRepeat,
		"padLeft":     strPadLeft,
		"padRight":    strPadRight,
		"lines":       strLines,
		"rev":         strRev,
		"forall":      strForall,
		"exists":      strExists,
	})
}

func registerOptionModule(vm *runtime.VM) {
	someID := vm.Prog.Strings.InternString("Some")
	noneID := vm.Prog.Strings.InternString("None")
	okID := vm.Prog.Strings.InternString("Ok")
	errID := vm.Prog.Strings.InternString("Error")

	optIsSome := &runtime.BuiltinVal{
		Name:  "Option.isSome",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			adt, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			return runtime.BoolVal{V: ok && (adt.Tag == someID || adt.TagName == "Some")}, nil
		},
	}
	optIsNone := &runtime.BuiltinVal{
		Name:  "Option.isNone",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			adt, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			return runtime.BoolVal{V: !ok || adt.Tag == noneID || adt.TagName == "None"}, nil
		},
	}
	optDefaultValue := &runtime.BuiltinVal{
		Name:  "Option.defaultValue",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			def := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == noneID || adt.TagName == "None" {
				return def, nil
			}
			return runtime.Deref(adt.Payload), nil
		},
	}
	optGet := &runtime.BuiltinVal{
		Name:  "Option.get",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			adt, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			if !ok || adt.Tag == noneID || adt.TagName == "None" {
				return nil, fmt.Errorf("Option.get: option value was None")
			}
			return runtime.Deref(adt.Payload), nil
		},
	}
	optMap := &runtime.BuiltinVal{
		Name:  "Option.map",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == noneID || adt.TagName == "None" {
				return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
			}
			mapped, err := vm.Apply(fn, runtime.Deref(adt.Payload))
			if err != nil {
				return nil, err
			}
			return runtime.ADTVal{Tag: someID, TagName: "Some", Payload: mapped}, nil
		},
	}
	optBind := &runtime.BuiltinVal{
		Name:  "Option.bind",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == noneID || adt.TagName == "None" {
				return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
			}
			return vm.Apply(fn, runtime.Deref(adt.Payload))
		},
	}
	optFilter := &runtime.BuiltinVal{
		Name:  "Option.filter",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == noneID || adt.TagName == "None" {
				return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
			}
			payload := runtime.Deref(adt.Payload)
			keep, err := vm.Apply(pred, payload)
			if err != nil {
				return nil, err
			}
			if bv, ok := runtime.Deref(keep).(runtime.BoolVal); ok && bv.V {
				return adt, nil
			}
			return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
		},
	}
	optOrElse := &runtime.BuiltinVal{
		Name:  "Option.orElse",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fallback := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == noneID || adt.TagName == "None" {
				return fallback, nil
			}
			return adt, nil
		},
	}
	optToList := &runtime.BuiltinVal{
		Name:  "Option.toList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			adt, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			if !ok || adt.Tag == noneID || adt.TagName == "None" {
				return runtime.EmptyList, nil
			}
			return runtime.SliceToList([]runtime.Value{runtime.Deref(adt.Payload)}), nil
		},
	}
	optToResult := &runtime.BuiltinVal{
		Name:  "Option.toResult",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			errVal := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == noneID || adt.TagName == "None" {
				return runtime.ADTVal{Tag: errID, TagName: "Error", Payload: errVal}, nil
			}
			return runtime.ADTVal{Tag: okID, TagName: "Ok", Payload: runtime.Deref(adt.Payload)}, nil
		},
	}

	defineModuleRecord(vm, "Option", map[string]runtime.Value{
		"isSome":       optIsSome,
		"isNone":       optIsNone,
		"defaultValue": optDefaultValue,
		"get":          optGet,
		"map":          optMap,
		"bind":         optBind,
		"filter":       optFilter,
		"orElse":       optOrElse,
		"toList":       optToList,
		"toResult":     optToResult,
	})
}

func registerResultModule(vm *runtime.VM) {
	okID := vm.Prog.Strings.InternString("Ok")
	errID := vm.Prog.Strings.InternString("Error")
	someID := vm.Prog.Strings.InternString("Some")
	noneID := vm.Prog.Strings.InternString("None")

	resIsOk := &runtime.BuiltinVal{
		Name:  "Result.isOk",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			adt, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			return runtime.BoolVal{V: ok && (adt.Tag == okID || adt.TagName == "Ok")}, nil
		},
	}
	resIsError := &runtime.BuiltinVal{
		Name:  "Result.isError",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			adt, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			return runtime.BoolVal{V: ok && (adt.Tag == errID || adt.TagName == "Error")}, nil
		},
	}
	resDefaultValue := &runtime.BuiltinVal{
		Name:  "Result.defaultValue",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			def := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == errID || adt.TagName == "Error" {
				return def, nil
			}
			return runtime.Deref(adt.Payload), nil
		},
	}
	resMap := &runtime.BuiltinVal{
		Name:  "Result.map",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == errID || adt.TagName == "Error" {
				return adt, nil
			}
			mapped, err := vm.Apply(fn, runtime.Deref(adt.Payload))
			if err != nil {
				return nil, err
			}
			return runtime.ADTVal{Tag: okID, TagName: "Ok", Payload: mapped}, nil
		},
	}
	resMapError := &runtime.BuiltinVal{
		Name:  "Result.mapError",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == okID || adt.TagName == "Ok" {
				return adt, nil
			}
			mappedErr, err := vm.Apply(fn, runtime.Deref(adt.Payload))
			if err != nil {
				return nil, err
			}
			return runtime.ADTVal{Tag: errID, TagName: "Error", Payload: mappedErr}, nil
		},
	}
	resBind := &runtime.BuiltinVal{
		Name:  "Result.bind",
		Arity: 2,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == errID || adt.TagName == "Error" {
				return adt, nil
			}
			return vm.Apply(fn, runtime.Deref(adt.Payload))
		},
	}
	resToOption := &runtime.BuiltinVal{
		Name:  "Result.toOption",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			adt, ok := runtime.Deref(args[0]).(runtime.ADTVal)
			if !ok || adt.Tag == errID || adt.TagName == "Error" {
				return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someID, TagName: "Some", Payload: runtime.Deref(adt.Payload)}, nil
		},
	}
	resOrElse := &runtime.BuiltinVal{
		Name:  "Result.orElse",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fallback := runtime.Deref(args[0])
			adt, ok := runtime.Deref(args[1]).(runtime.ADTVal)
			if !ok || adt.Tag == errID || adt.TagName == "Error" {
				return fallback, nil
			}
			return adt, nil
		},
	}

	defineModuleRecord(vm, "Result", map[string]runtime.Value{
		"isOk":         resIsOk,
		"isError":      resIsError,
		"defaultValue": resDefaultValue,
		"map":          resMap,
		"mapError":     resMapError,
		"bind":         resBind,
		"toOption":     resToOption,
		"orElse":       resOrElse,
	})
}

func registerTestModule(vm *runtime.VM) {
	testAssert := &runtime.BuiltinVal{
		Name:  "Test.assert",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			label := runtime.Deref(args[0]).String()
			bv, ok := runtime.Deref(args[1]).(runtime.BoolVal)
			if !ok || !bv.V {
				return nil, fmt.Errorf("assertion failed [%s]", label)
			}
			return runtime.Unit, nil
		},
	}

	testAssertEq := &runtime.BuiltinVal{
		Name:  "Test.assertEq",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			label := runtime.Deref(args[0]).String()
			expected := runtime.Deref(args[1])
			actual := runtime.Deref(args[2])
			if !runtime.ValuesEqual(expected, actual) {
				return nil, fmt.Errorf("assertion failed [%s]: expected %s, got %s", label, expected.String(), actual.String())
			}
			return runtime.Unit, nil
		},
	}

	testForall := &runtime.BuiltinVal{
		Name:  "Test.forall",
		Arity: 3,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			label := runtime.Deref(args[0]).String()
			inputs, err := listToSlice(args[1])
			if err != nil {
				return nil, fmt.Errorf("Test.forall [%s]: %w", label, err)
			}
			pred := runtime.Deref(args[2])
			for i, sample := range inputs {
				res, err := vm.Apply(pred, sample)
				if err != nil {
					return nil, fmt.Errorf("property [%s] error on sample #%d (%s): %w", label, i, sample.String(), err)
				}
				bv, ok := runtime.Deref(res).(runtime.BoolVal)
				if !ok || !bv.V {
					return nil, fmt.Errorf("property [%s] falsified at sample #%d (counterexample: %s)", label, i, sample.String())
				}
			}
			return runtime.Unit, nil
		},
	}

	defineModuleRecord(vm, "Test", map[string]runtime.Value{
		"assert":   testAssert,
		"assertEq": testAssertEq,
		"forall":   testForall,
	})
}

const maxRegexCacheEntries = 1024

var (
	regexCacheMu sync.RWMutex
	regexCache   = make(map[string]*regexp.Regexp)
)

func regexCacheLen() int {
	regexCacheMu.RLock()
	n := len(regexCache)
	regexCacheMu.RUnlock()
	return n
}

func compileCachedRegex(pattern string) (*regexp.Regexp, error) {
	regexCacheMu.RLock()
	cached, ok := regexCache[pattern]
	regexCacheMu.RUnlock()
	if ok {
		return cached, nil
	}
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil, fmt.Errorf("invalid regex %q: %w", pattern, err)
	}
	regexCacheMu.Lock()
	if len(regexCache) >= maxRegexCacheEntries {
		clear(regexCache)
	}
	regexCache[pattern] = re
	regexCacheMu.Unlock()
	return re, nil
}

func registerRegexModule(vm *runtime.VM) {
	someID := vm.Prog.Strings.InternString("Some")
	noneID := vm.Prog.Strings.InternString("None")

	reIsMatch := &runtime.BuiltinVal{
		Name:  "Regex.isMatch",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pat, err := expectString("Regex.isMatch", args[0])
			if err != nil {
				return nil, err
			}
			input, err := expectString("Regex.isMatch", args[1])
			if err != nil {
				return nil, err
			}
			re, err := compileCachedRegex(pat)
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: re.MatchString(input)}, nil
		},
	}

	reFind := &runtime.BuiltinVal{
		Name:  "Regex.find",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pat, err := expectString("Regex.find", args[0])
			if err != nil {
				return nil, err
			}
			input, err := expectString("Regex.find", args[1])
			if err != nil {
				return nil, err
			}
			re, err := compileCachedRegex(pat)
			if err != nil {
				return nil, err
			}
			loc := re.FindStringIndex(input)
			if loc == nil {
				return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
			}
			return runtime.ADTVal{
				Tag:     someID,
				TagName: "Some",
				Payload: runtime.StringVal{V: input[loc[0]:loc[1]]},
			}, nil
		},
	}

	reFindAll := &runtime.BuiltinVal{
		Name:  "Regex.findAll",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pat, err := expectString("Regex.findAll", args[0])
			if err != nil {
				return nil, err
			}
			input, err := expectString("Regex.findAll", args[1])
			if err != nil {
				return nil, err
			}
			re, err := compileCachedRegex(pat)
			if err != nil {
				return nil, err
			}
			matches := re.FindAllString(input, -1)
			vals := make([]runtime.Value, len(matches))
			for i, m := range matches {
				vals[i] = runtime.StringVal{V: m}
			}
			return runtime.SliceToList(vals), nil
		},
	}

	reReplace := &runtime.BuiltinVal{
		Name:  "Regex.replace",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pat, err := expectString("Regex.replace", args[0])
			if err != nil {
				return nil, err
			}
			repl, err := expectString("Regex.replace", args[1])
			if err != nil {
				return nil, err
			}
			input, err := expectString("Regex.replace", args[2])
			if err != nil {
				return nil, err
			}
			re, err := compileCachedRegex(pat)
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: re.ReplaceAllString(input, repl)}, nil
		},
	}

	reSplit := &runtime.BuiltinVal{
		Name:  "Regex.split",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pat, err := expectString("Regex.split", args[0])
			if err != nil {
				return nil, err
			}
			input, err := expectString("Regex.split", args[1])
			if err != nil {
				return nil, err
			}
			re, err := compileCachedRegex(pat)
			if err != nil {
				return nil, err
			}
			parts := re.Split(input, -1)
			vals := make([]runtime.Value, len(parts))
			for i, p := range parts {
				vals[i] = runtime.StringVal{V: p}
			}
			return runtime.SliceToList(vals), nil
		},
	}

	reGroups := &runtime.BuiltinVal{
		Name:  "Regex.groups",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pat, err := expectString("Regex.groups", args[0])
			if err != nil {
				return nil, err
			}
			input, err := expectString("Regex.groups", args[1])
			if err != nil {
				return nil, err
			}
			re, err := compileCachedRegex(pat)
			if err != nil {
				return nil, err
			}
			sub := re.FindStringSubmatch(input)
			if sub == nil {
				return runtime.ADTVal{Tag: noneID, TagName: "None"}, nil
			}
			vals := make([]runtime.Value, 0, max(0, len(sub)-1))
			for i := 1; i < len(sub); i++ {
				vals = append(vals, runtime.StringVal{V: sub[i]})
			}
			return runtime.ADTVal{
				Tag:     someID,
				TagName: "Some",
				Payload: runtime.SliceToList(vals),
			}, nil
		},
	}

	defineModuleRecord(vm, "Regex", map[string]runtime.Value{
		"isMatch": reIsMatch,
		"find":    reFind,
		"findAll": reFindAll,
		"replace": reReplace,
		"split":   reSplit,
		"groups":  reGroups,
	})
}

func asFloat(v runtime.Value) float64 {
	switch nv := runtime.Deref(v).(type) {
	case runtime.FloatVal:
		return nv.V
	case runtime.IntVal:
		return float64(nv.V)
	default:
		return 0
	}
}

func registerMathModule(vm *runtime.VM) {
	mathAbs := &runtime.BuiltinVal{
		Name:  "Math.abs",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			switch nv := runtime.Deref(args[0]).(type) {
			case runtime.IntVal:
				if nv.V == math.MinInt64 {
					return nil, fmt.Errorf("Math.abs: integer overflow for MinInt64")
				}
				if nv.V < 0 {
					return runtime.IntVal{V: -nv.V}, nil
				}
				return nv, nil
			case runtime.FloatVal:
				return runtime.FloatVal{V: math.Abs(nv.V)}, nil
			default:
				return nil, fmt.Errorf("Math.abs requires int or float")
			}
		},
	}

	mathMin := &runtime.BuiltinVal{
		Name:  "Math.min",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			a := runtime.Deref(args[0])
			b := runtime.Deref(args[1])
			if runtime.CompareValues(a, b) <= 0 {
				return a, nil
			}
			return b, nil
		},
	}

	mathMax := &runtime.BuiltinVal{
		Name:  "Math.max",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			a := runtime.Deref(args[0])
			b := runtime.Deref(args[1])
			if runtime.CompareValues(a, b) >= 0 {
				return a, nil
			}
			return b, nil
		},
	}

	mathSqrt := &runtime.BuiltinVal{
		Name:  "Math.sqrt",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.FloatVal{V: math.Sqrt(asFloat(args[0]))}, nil
		},
	}

	mathPow := &runtime.BuiltinVal{
		Name:  "Math.pow",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.FloatVal{V: math.Pow(asFloat(args[0]), asFloat(args[1]))}, nil
		},
	}

	mathSin := &runtime.BuiltinVal{
		Name:  "Math.sin",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.FloatVal{V: math.Sin(asFloat(args[0]))}, nil
		},
	}

	mathCos := &runtime.BuiltinVal{
		Name:  "Math.cos",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.FloatVal{V: math.Cos(asFloat(args[0]))}, nil
		},
	}

	mathFloor := &runtime.BuiltinVal{
		Name:  "Math.floor",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.FloatVal{V: math.Floor(asFloat(args[0]))}, nil
		},
	}

	mathCeil := &runtime.BuiltinVal{
		Name:  "Math.ceil",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.FloatVal{V: math.Ceil(asFloat(args[0]))}, nil
		},
	}

	mathRound := &runtime.BuiltinVal{
		Name:  "Math.round",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.FloatVal{V: math.Round(asFloat(args[0]))}, nil
		},
	}

	defineModuleRecord(vm, "Math", map[string]runtime.Value{
		"pi":    runtime.FloatVal{V: math.Pi},
		"abs":   mathAbs,
		"min":   mathMin,
		"max":   mathMax,
		"sqrt":  mathSqrt,
		"pow":   mathPow,
		"sin":   mathSin,
		"cos":   mathCos,
		"floor": mathFloor,
		"ceil":  mathCeil,
		"round": mathRound,
	})
}

func registerTimeModule(vm *runtime.VM) {
	okTag := vm.Prog.Strings.InternString("Ok")
	errTag := vm.Prog.Strings.InternString("Error")

	timeNowUnixMs := &runtime.BuiltinVal{
		Name:  "Time.nowUnixMs",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.IntVal{V: time.Now().UnixMilli()}, nil
		},
	}

	timeNowMs := &runtime.BuiltinVal{
		Name:  "Time.nowMs",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.IntVal{V: time.Now().UnixMilli()}, nil
		},
	}

	timeNowIso := &runtime.BuiltinVal{
		Name:  "Time.nowIso",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.StringVal{V: time.Now().UTC().Format(time.RFC3339)}, nil
		},
	}

	timeSleepMs := &runtime.BuiltinVal{
		Name:  "Time.sleepMs",
		Arity: 1,
		Fn: func(execVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ms, err := expectInt("Time.sleepMs", args[0])
			if err != nil {
				return nil, err
			}
			if ms > 0 {
				d := clampMillisToDuration(ms)
				if execVM != nil && execVM.Ctx != nil {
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
		},
	}

	timeMeasureMs := &runtime.BuiltinVal{
		Name:  "Time.measureMs",
		Arity: 1,
		Fn: func(vm *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			thunk := runtime.Deref(args[0])
			start := time.Now()
			res, err := vm.Apply(thunk, runtime.Unit)
			if err != nil {
				return nil, err
			}
			elapsed := time.Since(start).Milliseconds()
			return runtime.TupleVal{Elems: []runtime.Value{res, runtime.IntVal{V: elapsed}}}, nil
		},
	}

	timeParseIso := &runtime.BuiltinVal{
		Name:  "Time.parseIso",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sv, ok := runtime.Deref(args[0]).(runtime.StringVal)
			if !ok {
				return nil, fmt.Errorf("Time.parseIso expects string")
			}
			parsed, err := time.Parse(time.RFC3339Nano, sv.V)
			if err != nil {
				parsed, err = time.Parse(time.RFC3339, sv.V)
			}
			if err != nil {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: err.Error()},
				}, nil
			}
			return runtime.ADTVal{
				Tag:     okTag,
				TagName: "Ok",
				Payload: runtime.IntVal{V: parsed.UnixMilli()},
			}, nil
		},
	}

	timeFormatIso := &runtime.BuiltinVal{
		Name:  "Time.formatIso",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			iv, ok := runtime.Deref(args[0]).(runtime.IntVal)
			if !ok {
				return nil, fmt.Errorf("Time.formatIso expects int milliseconds")
			}
			return runtime.StringVal{V: time.UnixMilli(iv.V).UTC().Format(time.RFC3339)}, nil
		},
	}

	defineModuleRecord(vm, "Time", map[string]runtime.Value{
		"nowUnixMs": timeNowUnixMs,
		"nowMs":     timeNowMs,
		"nowIso":    timeNowIso,
		"sleepMs":   timeSleepMs,
		"measureMs": timeMeasureMs,
		"parseIso":  timeParseIso,
		"formatIso": timeFormatIso,
	})
}

func registerSysModule(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")

	sysArgs := &runtime.BuiltinVal{
		Name:  "Sys.args",
		Arity: 1,
		Fn: func(vm *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			raw := os.Args
			if vm != nil && vm.Args != nil {
				raw = vm.Args
			}
			elems := make([]runtime.Value, len(raw))
			for i, a := range raw {
				elems[i] = runtime.StringVal{V: a}
			}
			return runtime.SliceToList(elems), nil
		},
	}

	sysGetenv := &runtime.BuiltinVal{
		Name:  "Sys.getenv",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			key := runtime.Deref(args[0]).String()
			if val, ok := os.LookupEnv(key); ok {
				return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: runtime.StringVal{V: val}}, nil
			}
			return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
		},
	}

	sysSetenv := &runtime.BuiltinVal{
		Name:  "Sys.setenv",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			key := runtime.Deref(args[0]).String()
			val := runtime.Deref(args[1]).String()
			if err := os.Setenv(key, val); err != nil {
				return nil, err
			}
			return runtime.Unit, nil
		},
	}

	sysCwd := &runtime.BuiltinVal{
		Name:  "Sys.cwd",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			wd, err := os.Getwd()
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: wd}, nil
		},
	}

	sysFileExists := &runtime.BuiltinVal{
		Name:  "Sys.fileExists",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path := runtime.Deref(args[0]).String()
			_, err := os.Stat(path)
			return runtime.BoolVal{V: err == nil}, nil
		},
	}

	defineModuleRecord(vm, "Sys", map[string]runtime.Value{
		"args":       sysArgs,
		"getenv":     sysGetenv,
		"setenv":     sysSetenv,
		"cwd":        sysCwd,
		"fileExists": sysFileExists,
	})
}

func registerCryptoModule(vm *runtime.VM) {
	okTag := vm.Prog.Strings.InternString("Ok")
	errTag := vm.Prog.Strings.InternString("Error")

	cryptoSha256 := &runtime.BuiltinVal{
		Name:  "Crypto.sha256",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			msg := runtime.Deref(args[0]).String()
			sum := sha256.Sum256([]byte(msg))
			return runtime.StringVal{V: hex.EncodeToString(sum[:])}, nil
		},
	}

	cryptoHmacSha256 := &runtime.BuiltinVal{
		Name:  "Crypto.hmacSha256",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			key := runtime.Deref(args[0]).String()
			msg := runtime.Deref(args[1]).String()
			mac := hmac.New(sha256.New, []byte(key))
			mac.Write([]byte(msg))
			return runtime.StringVal{V: hex.EncodeToString(mac.Sum(nil))}, nil
		},
	}

	cryptoBase64Encode := &runtime.BuiltinVal{
		Name:  "Crypto.base64Encode",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			msg := runtime.Deref(args[0]).String()
			return runtime.StringVal{V: base64.StdEncoding.EncodeToString([]byte(msg))}, nil
		},
	}

	cryptoBase64Decode := &runtime.BuiltinVal{
		Name:  "Crypto.base64Decode",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			encoded := runtime.Deref(args[0]).String()
			decoded, err := base64.StdEncoding.DecodeString(encoded)
			if err != nil {
				return runtime.ADTVal{Tag: errTag, TagName: "Error", Payload: runtime.StringVal{V: err.Error()}}, nil
			}
			return runtime.ADTVal{Tag: okTag, TagName: "Ok", Payload: runtime.StringVal{V: string(decoded)}}, nil
		},
	}

	cryptoUuid4 := &runtime.BuiltinVal{
		Name:  "Crypto.uuid4",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			var b [16]byte
			if _, err := rand.Read(b[:]); err != nil {
				return nil, err
			}
			b[6] = (b[6] & 0x0f) | 0x40
			b[8] = (b[8] & 0x3f) | 0x80
			uuid := fmt.Sprintf("%08x-%04x-%04x-%04x-%012x",
				b[0:4], b[4:6], b[6:8], b[8:10], b[10:16])
			return runtime.StringVal{V: uuid}, nil
		},
	}

	cryptoRandomBytesHex := &runtime.BuiltinVal{
		Name:  "Crypto.randomBytesHex",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			nI64, err := expectInt("Crypto.randomBytesHex", args[0])
			if err != nil {
				return nil, err
			}
			if nI64 <= 0 {
				return runtime.StringVal{V: ""}, nil
			}
			if nI64 > maxRandomBytes {
				return nil, fmt.Errorf("Crypto.randomBytesHex: requested %d bytes exceeds maximum (%d bytes)", nI64, maxRandomBytes)
			}
			buf := make([]byte, int(nI64))
			if _, err := rand.Read(buf); err != nil {
				return nil, err
			}
			return runtime.StringVal{V: hex.EncodeToString(buf)}, nil
		},
	}

	cryptoConstantTimeEq := &runtime.BuiltinVal{
		Name:  "Crypto.constantTimeEq",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			a := runtime.Deref(args[0]).String()
			b := runtime.Deref(args[1]).String()
			return runtime.BoolVal{V: hmac.Equal([]byte(a), []byte(b))}, nil
		},
	}

	defineModuleRecord(vm, "Crypto", map[string]runtime.Value{
		"sha256":         cryptoSha256,
		"hmacSha256":     cryptoHmacSha256,
		"base64Encode":   cryptoBase64Encode,
		"base64Decode":   cryptoBase64Decode,
		"uuid4":          cryptoUuid4,
		"randomBytesHex": cryptoRandomBytesHex,
		"constantTimeEq": cryptoConstantTimeEq,
	})
}
