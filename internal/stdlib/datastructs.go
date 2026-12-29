package stdlib

import (
	"bytes"
	"encoding/base64"
	"encoding/hex"
	"fmt"
	"strings"

	"fml/internal/runtime"
)

// RegisterDataStructs binds the `Bytes`, `Deque`, and `PriorityQueue` modules.
func RegisterDataStructs(vm *runtime.VM) {
	registerBytesModule(vm)
	registerDequeModule(vm)
	registerPriorityQueueModule(vm)
}

func sliceBytesInclusive(bv *runtime.BytesVal, hasStart bool, start int64, hasEnd bool, end int64) *runtime.BytesVal {
	lo, hi, ok := clampInclusiveSliceBounds(int64(len(bv.Data)), hasStart, start, hasEnd, end)
	if !ok {
		return runtime.EmptyBytes
	}
	return runtime.NewBytesVal(bv.Data[lo : hi+1])
}

func expectBytes(fnName string, v runtime.Value) (*runtime.BytesVal, error) {
	bv, ok := runtime.Deref(v).(*runtime.BytesVal)
	if !ok {
		return nil, fmt.Errorf("%s: expected Bytes, got %v", fnName, v)
	}
	return bv, nil
}

func registerBytesModule(vm *runtime.VM) {
	okTag := vm.Prog.Strings.InternString("Ok")
	errTag := vm.Prog.Strings.InternString("Error")
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")

	bytesOfString := &runtime.BuiltinVal{
		Name:  "Bytes.ofString",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("Bytes.ofString", args[0])
			if err != nil {
				return nil, err
			}
			if len(s) == 0 {
				return runtime.EmptyBytes, nil
			}
			return &runtime.BytesVal{Data: []byte(s)}, nil
		},
	}

	bytesToString := &runtime.BuiltinVal{
		Name:  "Bytes.toString",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			bv, err := expectBytes("Bytes.toString", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: string(bv.Data)}, nil
		},
	}

	bytesOfList := &runtime.BuiltinVal{
		Name:  "Bytes.ofList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("Bytes.ofList: expected int list, got %v", args[0])
			}
			var buf []byte
			for cur := lv; cur != nil && !cur.Empty; cur = cur.Tail {
				n, err := expectInt("Bytes.ofList", cur.Head)
				if err != nil {
					return nil, err
				}
				if n < 0 || n > 255 {
					return makeErr(okTag, errTag, fmt.Sprintf("Bytes.ofList: byte value %d out of range [0, 255]", n)), nil
				}
				buf = append(buf, byte(n))
			}
			if len(buf) == 0 {
				return makeOk(okTag, errTag, runtime.EmptyBytes), nil
			}
			return makeOk(okTag, errTag, &runtime.BytesVal{Data: buf}), nil
		},
	}

	bytesToList := &runtime.BuiltinVal{
		Name:  "Bytes.toList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			bv, err := expectBytes("Bytes.toList", args[0])
			if err != nil {
				return nil, err
			}
			n := len(bv.Data)
			if n == 0 {
				return runtime.EmptyList, nil
			}
			slab := make([]runtime.ListVal, n)
			for i, b := range bv.Data {
				slab[i].Head = runtime.IntVal{V: int64(b)}
				if i+1 < n {
					slab[i].Tail = &slab[i+1]
				} else {
					slab[i].Tail = runtime.EmptyList
				}
			}
			return &slab[0], nil
		},
	}

	bytesLength := &runtime.BuiltinVal{
		Name:  "Bytes.length",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			bv, err := expectBytes("Bytes.length", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: int64(len(bv.Data))}, nil
		},
	}

	bytesIsEmpty := &runtime.BuiltinVal{
		Name:  "Bytes.isEmpty",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			bv, err := expectBytes("Bytes.isEmpty", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: len(bv.Data) == 0}, nil
		},
	}

	bytesGet := &runtime.BuiltinVal{
		Name:  "Bytes.get",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			idx, err := expectInt("Bytes.get", args[0])
			if err != nil {
				return nil, err
			}
			bv, err := expectBytes("Bytes.get", args[1])
			if err != nil {
				return nil, err
			}
			if idx < 0 || idx >= int64(len(bv.Data)) {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: runtime.IntVal{V: int64(bv.Data[idx])}}, nil
		},
	}

	bytesSlice := &runtime.BuiltinVal{
		Name:  "Bytes.slice",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			start, err := expectInt("Bytes.slice", args[0])
			if err != nil {
				return nil, err
			}
			end, err := expectInt("Bytes.slice", args[1])
			if err != nil {
				return nil, err
			}
			bv, err := expectBytes("Bytes.slice", args[2])
			if err != nil {
				return nil, err
			}
			return sliceBytesInclusive(bv, true, start, true, end), nil
		},
	}

	bytesAppend := &runtime.BuiltinVal{
		Name:  "Bytes.append",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			a, err := expectBytes("Bytes.append", args[0])
			if err != nil {
				return nil, err
			}
			b, err := expectBytes("Bytes.append", args[1])
			if err != nil {
				return nil, err
			}
			if len(a.Data) == 0 {
				return b, nil
			}
			if len(b.Data) == 0 {
				return a, nil
			}
			out := make([]byte, len(a.Data)+len(b.Data))
			copy(out, a.Data)
			copy(out[len(a.Data):], b.Data)
			return &runtime.BytesVal{Data: out}, nil
		},
	}

	bytesConcat := &runtime.BuiltinVal{
		Name:  "Bytes.concat",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("Bytes.concat: expected Bytes list, got %v", args[0])
			}
			var chunks [][]byte
			total := 0
			for cur := lv; cur != nil && !cur.Empty; cur = cur.Tail {
				bv, err := expectBytes("Bytes.concat", cur.Head)
				if err != nil {
					return nil, err
				}
				if len(bv.Data) > 0 {
					chunks = append(chunks, bv.Data)
					total += len(bv.Data)
				}
			}
			if total == 0 {
				return runtime.EmptyBytes, nil
			}
			out := make([]byte, total)
			off := 0
			for _, ch := range chunks {
				copy(out[off:], ch)
				off += len(ch)
			}
			return &runtime.BytesVal{Data: out}, nil
		},
	}

	bytesToHex := &runtime.BuiltinVal{
		Name:  "Bytes.toHex",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			bv, err := expectBytes("Bytes.toHex", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: hex.EncodeToString(bv.Data)}, nil
		},
	}

	bytesFromHex := &runtime.BuiltinVal{
		Name:  "Bytes.fromHex",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("Bytes.fromHex", args[0])
			if err != nil {
				return nil, err
			}
			dec, err := hex.DecodeString(s)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			if len(dec) == 0 {
				return makeOk(okTag, errTag, runtime.EmptyBytes), nil
			}
			return makeOk(okTag, errTag, &runtime.BytesVal{Data: dec}), nil
		},
	}

	bytesToBase64 := &runtime.BuiltinVal{
		Name:  "Bytes.toBase64",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			bv, err := expectBytes("Bytes.toBase64", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: base64.StdEncoding.EncodeToString(bv.Data)}, nil
		},
	}

	bytesFromBase64 := &runtime.BuiltinVal{
		Name:  "Bytes.fromBase64",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("Bytes.fromBase64", args[0])
			if err != nil {
				return nil, err
			}
			dec, err := base64.StdEncoding.DecodeString(s)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			if len(dec) == 0 {
				return makeOk(okTag, errTag, runtime.EmptyBytes), nil
			}
			return makeOk(okTag, errTag, &runtime.BytesVal{Data: dec}), nil
		},
	}

	bytesEqual := &runtime.BuiltinVal{
		Name:  "Bytes.equal",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			a, err := expectBytes("Bytes.equal", args[0])
			if err != nil {
				return nil, err
			}
			b, err := expectBytes("Bytes.equal", args[1])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: bytes.Equal(a.Data, b.Data)}, nil
		},
	}

	defineModuleRecord(vm, "Bytes", map[string]runtime.Value{
		"empty":      runtime.EmptyBytes,
		"ofString":   bytesOfString,
		"toString":   bytesToString,
		"ofList":     bytesOfList,
		"toList":     bytesToList,
		"length":     bytesLength,
		"isEmpty":    bytesIsEmpty,
		"get":        bytesGet,
		"slice":      bytesSlice,
		"append":     bytesAppend,
		"concat":     bytesConcat,
		"toHex":      bytesToHex,
		"fromHex":    bytesFromHex,
		"toBase64":   bytesToBase64,
		"fromBase64": bytesFromBase64,
		"equal":      bytesEqual,
	})
}

// persistentDeque implements an immutable Okasaki banker's two-list double-ended queue
// with amortized O(1) pushFront, pushBack, popFront, popBack, peekFront, peekBack.
type persistentDeque struct {
	front *runtime.ListVal
	fLen  int
	rear  *runtime.ListVal
	rLen  int
}

var emptyDequeVal = &persistentDeque{
	front: runtime.EmptyList,
	rear:  runtime.EmptyList,
}

func reverseListSlice(xs []runtime.Value) *runtime.ListVal {
	if len(xs) == 0 {
		return runtime.EmptyList
	}
	slab := make([]runtime.ListVal, len(xs))
	for i := range xs {
		slab[i].Head = xs[len(xs)-1-i]
		if i+1 < len(xs) {
			slab[i].Tail = &slab[i+1]
		} else {
			slab[i].Tail = runtime.EmptyList
		}
	}
	return &slab[0]
}

func sliceToListDirect(xs []runtime.Value) *runtime.ListVal {
	if len(xs) == 0 {
		return runtime.EmptyList
	}
	slab := make([]runtime.ListVal, len(xs))
	for i, v := range xs {
		slab[i].Head = v
		if i+1 < len(xs) {
			slab[i].Tail = &slab[i+1]
		} else {
			slab[i].Tail = runtime.EmptyList
		}
	}
	return &slab[0]
}

func (d *persistentDeque) totalLen() int {
	return d.fLen + d.rLen
}

func (d *persistentDeque) rebalance() *persistentDeque {
	if d.fLen == 0 && d.rLen > 1 {
		elems := make([]runtime.Value, 0, d.rLen)
		for cur := d.rear; cur != nil && !cur.Empty; cur = cur.Tail {
			elems = append(elems, cur.Head)
		}
		mid := len(elems) / 2
		// rear keeps first `mid` elements; front gets reversed remaining elements.
		newRear := sliceToListDirect(elems[:mid])
		newFront := reverseListSlice(elems[mid:])
		return &persistentDeque{
			front: newFront,
			fLen:  len(elems) - mid,
			rear:  newRear,
			rLen:  mid,
		}
	}
	if d.rLen == 0 && d.fLen > 1 {
		elems := make([]runtime.Value, 0, d.fLen)
		for cur := d.front; cur != nil && !cur.Empty; cur = cur.Tail {
			elems = append(elems, cur.Head)
		}
		mid := len(elems) / 2
		newFront := sliceToListDirect(elems[:mid])
		newRear := reverseListSlice(elems[mid:])
		return &persistentDeque{
			front: newFront,
			fLen:  mid,
			rear:  newRear,
			rLen:  len(elems) - mid,
		}
	}
	return d
}

func (d *persistentDeque) pushFront(v runtime.Value) *persistentDeque {
	return (&persistentDeque{
		front: &runtime.ListVal{Head: runtime.Deref(v), Tail: d.front},
		fLen:  d.fLen + 1,
		rear:  d.rear,
		rLen:  d.rLen,
	}).rebalance()
}

func (d *persistentDeque) pushBack(v runtime.Value) *persistentDeque {
	return (&persistentDeque{
		front: d.front,
		fLen:  d.fLen,
		rear:  &runtime.ListVal{Head: runtime.Deref(v), Tail: d.rear},
		rLen:  d.rLen + 1,
	}).rebalance()
}

func (d *persistentDeque) popFront() (runtime.Value, *persistentDeque, bool) {
	if d.fLen == 0 {
		if d.rLen == 0 {
			return nil, d, false
		}
		// Single element sits in rear.
		return d.rear.Head, emptyDequeVal, true
	}
	next := (&persistentDeque{
		front: d.front.Tail,
		fLen:  d.fLen - 1,
		rear:  d.rear,
		rLen:  d.rLen,
	}).rebalance()
	return d.front.Head, next, true
}

func (d *persistentDeque) popBack() (runtime.Value, *persistentDeque, bool) {
	if d.rLen == 0 {
		if d.fLen == 0 {
			return nil, d, false
		}
		// Single element sits in front.
		return d.front.Head, emptyDequeVal, true
	}
	next := (&persistentDeque{
		front: d.front,
		fLen:  d.fLen,
		rear:  d.rear.Tail,
		rLen:  d.rLen - 1,
	}).rebalance()
	return d.rear.Head, next, true
}

func (d *persistentDeque) toSlice() []runtime.Value {
	n := d.totalLen()
	if n == 0 {
		return nil
	}
	out := make([]runtime.Value, n)
	i := 0
	for cur := d.front; cur != nil && !cur.Empty; cur = cur.Tail {
		out[i] = cur.Head
		i++
	}
	// Rear is stored in reverse order.
	j := n - 1
	for cur := d.rear; cur != nil && !cur.Empty; cur = cur.Tail {
		out[j] = cur.Head
		j--
	}
	return out
}

func formatDeque(p any) string {
	d := p.(*persistentDeque)
	elems := d.toSlice()
	var sb strings.Builder
	sb.WriteString("deque[")
	for i, e := range elems {
		if i > 0 {
			sb.WriteString("; ")
		}
		sb.WriteString(e.String())
	}
	sb.WriteByte(']')
	return sb.String()
}

func wrapDeque(d *persistentDeque) *runtime.NativeVal {
	return &runtime.NativeVal{
		Kind:    "Deque",
		Payload: d,
		Format:  formatDeque,
	}
}

func expectDeque(fnName string, v runtime.Value) (*persistentDeque, error) {
	nv, ok := runtime.Deref(v).(*runtime.NativeVal)
	if !ok || nv.Kind != "Deque" {
		return nil, fmt.Errorf("%s: expected Deque, got %v", fnName, v)
	}
	return nv.Payload.(*persistentDeque), nil
}

func registerDequeModule(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")

	dqIsEmpty := &runtime.BuiltinVal{
		Name:  "Deque.isEmpty",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.isEmpty", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: d.totalLen() == 0}, nil
		},
	}

	dqLength := &runtime.BuiltinVal{
		Name:  "Deque.length",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.length", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: int64(d.totalLen())}, nil
		},
	}

	dqPushFront := &runtime.BuiltinVal{
		Name:  "Deque.pushFront",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.pushFront", args[1])
			if err != nil {
				return nil, err
			}
			return wrapDeque(d.pushFront(args[0])), nil
		},
	}

	dqPushBack := &runtime.BuiltinVal{
		Name:  "Deque.pushBack",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.pushBack", args[1])
			if err != nil {
				return nil, err
			}
			return wrapDeque(d.pushBack(args[0])), nil
		},
	}

	dqPeekFront := &runtime.BuiltinVal{
		Name:  "Deque.peekFront",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.peekFront", args[0])
			if err != nil {
				return nil, err
			}
			v, _, ok := d.popFront()
			if !ok {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: v}, nil
		},
	}

	dqPeekBack := &runtime.BuiltinVal{
		Name:  "Deque.peekBack",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.peekBack", args[0])
			if err != nil {
				return nil, err
			}
			v, _, ok := d.popBack()
			if !ok {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: v}, nil
		},
	}

	dqPopFront := &runtime.BuiltinVal{
		Name:  "Deque.popFront",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.popFront", args[0])
			if err != nil {
				return nil, err
			}
			v, rest, ok := d.popFront()
			if !ok {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			pair := runtime.TupleVal{Elems: []runtime.Value{v, wrapDeque(rest)}}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: pair}, nil
		},
	}

	dqPopBack := &runtime.BuiltinVal{
		Name:  "Deque.popBack",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.popBack", args[0])
			if err != nil {
				return nil, err
			}
			v, rest, ok := d.popBack()
			if !ok {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			pair := runtime.TupleVal{Elems: []runtime.Value{v, wrapDeque(rest)}}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: pair}, nil
		},
	}

	dqOfList := &runtime.BuiltinVal{
		Name:  "Deque.ofList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			elems, err := listToSlice(args[0])
			if err != nil {
				return nil, fmt.Errorf("Deque.ofList: %w", err)
			}
			if len(elems) == 0 {
				return wrapDeque(emptyDequeVal), nil
			}
			mid := (len(elems) + 1) / 2
			d := &persistentDeque{
				front: sliceToListDirect(elems[:mid]),
				fLen:  mid,
				rear:  reverseListSlice(elems[mid:]),
				rLen:  len(elems) - mid,
			}
			return wrapDeque(d), nil
		},
	}

	dqToList := &runtime.BuiltinVal{
		Name:  "Deque.toList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.toList", args[0])
			if err != nil {
				return nil, err
			}
			return sliceToListDirect(d.toSlice()), nil
		},
	}

	dqRev := &runtime.BuiltinVal{
		Name:  "Deque.rev",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := expectDeque("Deque.rev", args[0])
			if err != nil {
				return nil, err
			}
			return wrapDeque(&persistentDeque{
				front: d.rear,
				fLen:  d.rLen,
				rear:  d.front,
				rLen:  d.fLen,
			}), nil
		},
	}

	defineModuleRecord(vm, "Deque", map[string]runtime.Value{
		"empty":     wrapDeque(emptyDequeVal),
		"isEmpty":   dqIsEmpty,
		"length":    dqLength,
		"pushFront": dqPushFront,
		"pushBack":  dqPushBack,
		"peekFront": dqPeekFront,
		"peekBack":  dqPeekBack,
		"popFront":  dqPopFront,
		"popBack":   dqPopBack,
		"ofList":    dqOfList,
		"toList":    dqToList,
		"rev":       dqRev,
	})
}

// leftistNode implements a purely functional persistent min-heap priority queue
// with O(1) peek/length/isEmpty and O(log n) push/pop/merge.
type leftistNode struct {
	elem  runtime.Value
	rank  int
	size  int
	left  *leftistNode
	right *leftistNode
}

func leftistRank(n *leftistNode) int {
	if n == nil {
		return 0
	}
	return n.rank
}

func leftistSize(n *leftistNode) int {
	if n == nil {
		return 0
	}
	return n.size
}

func makeLeftist(elem runtime.Value, a, b *leftistNode) *leftistNode {
	if leftistRank(a) >= leftistRank(b) {
		return &leftistNode{
			elem:  elem,
			rank:  leftistRank(b) + 1,
			size:  1 + leftistSize(a) + leftistSize(b),
			left:  a,
			right: b,
		}
	}
	return &leftistNode{
		elem:  elem,
		rank:  leftistRank(a) + 1,
		size:  1 + leftistSize(a) + leftistSize(b),
		left:  b,
		right: a,
	}
}

func mergeLeftist(a, b *leftistNode) *leftistNode {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	if runtime.CompareValues(a.elem, b.elem) <= 0 {
		return makeLeftist(a.elem, a.left, mergeLeftist(a.right, b))
	}
	return makeLeftist(b.elem, b.left, mergeLeftist(a, b.right))
}

func leftistToSortedSlice(root *leftistNode) []runtime.Value {
	n := leftistSize(root)
	if n == 0 {
		return nil
	}
	out := make([]runtime.Value, 0, n)
	cur := root
	for cur != nil {
		out = append(out, cur.elem)
		cur = mergeLeftist(cur.left, cur.right)
	}
	return out
}

func formatPQ(p any) string {
	root := p.(*leftistNode)
	return fmt.Sprintf("pq(len=%d)", leftistSize(root))
}

func wrapPQ(root *leftistNode) *runtime.NativeVal {
	return &runtime.NativeVal{
		Kind:    "PriorityQueue",
		Payload: root,
		Format:  formatPQ,
	}
}

func expectPQ(fnName string, v runtime.Value) (*leftistNode, error) {
	nv, ok := runtime.Deref(v).(*runtime.NativeVal)
	if !ok || nv.Kind != "PriorityQueue" {
		return nil, fmt.Errorf("%s: expected PriorityQueue, got %v", fnName, v)
	}
	if nv.Payload == nil {
		return nil, nil
	}
	return nv.Payload.(*leftistNode), nil
}

func registerPriorityQueueModule(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")

	pqIsEmpty := &runtime.BuiltinVal{
		Name:  "PriorityQueue.isEmpty",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			root, err := expectPQ("PriorityQueue.isEmpty", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: root == nil}, nil
		},
	}

	pqLength := &runtime.BuiltinVal{
		Name:  "PriorityQueue.length",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			root, err := expectPQ("PriorityQueue.length", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: int64(leftistSize(root))}, nil
		},
	}

	pqPush := &runtime.BuiltinVal{
		Name:  "PriorityQueue.push",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			root, err := expectPQ("PriorityQueue.push", args[1])
			if err != nil {
				return nil, err
			}
			node := &leftistNode{elem: runtime.Deref(args[0]), rank: 1, size: 1}
			return wrapPQ(mergeLeftist(node, root)), nil
		},
	}

	pqPeek := &runtime.BuiltinVal{
		Name:  "PriorityQueue.peek",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			root, err := expectPQ("PriorityQueue.peek", args[0])
			if err != nil {
				return nil, err
			}
			if root == nil {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: root.elem}, nil
		},
	}

	pqPop := &runtime.BuiltinVal{
		Name:  "PriorityQueue.pop",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			root, err := expectPQ("PriorityQueue.pop", args[0])
			if err != nil {
				return nil, err
			}
			if root == nil {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			rest := mergeLeftist(root.left, root.right)
			pair := runtime.TupleVal{Elems: []runtime.Value{root.elem, wrapPQ(rest)}}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: pair}, nil
		},
	}

	pqMerge := &runtime.BuiltinVal{
		Name:  "PriorityQueue.merge",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			a, err := expectPQ("PriorityQueue.merge", args[0])
			if err != nil {
				return nil, err
			}
			b, err := expectPQ("PriorityQueue.merge", args[1])
			if err != nil {
				return nil, err
			}
			return wrapPQ(mergeLeftist(a, b)), nil
		},
	}

	pqOfList := &runtime.BuiltinVal{
		Name:  "PriorityQueue.ofList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			elems, err := listToSlice(args[0])
			if err != nil {
				return nil, fmt.Errorf("PriorityQueue.ofList: %w", err)
			}
			if len(elems) == 0 {
				return wrapPQ(nil), nil
			}
			// Bottom-up pairwise merge builds a leftist heap in O(n).
			queue := make([]*leftistNode, len(elems))
			for i, e := range elems {
				queue[i] = &leftistNode{elem: e, rank: 1, size: 1}
			}
			for len(queue) > 1 {
				next := make([]*leftistNode, 0, (len(queue)+1)/2)
				for i := 0; i < len(queue); i += 2 {
					if i+1 < len(queue) {
						next = append(next, mergeLeftist(queue[i], queue[i+1]))
					} else {
						next = append(next, queue[i])
					}
				}
				queue = next
			}
			return wrapPQ(queue[0]), nil
		},
	}

	pqToList := &runtime.BuiltinVal{
		Name:  "PriorityQueue.toList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			root, err := expectPQ("PriorityQueue.toList", args[0])
			if err != nil {
				return nil, err
			}
			return sliceToListDirect(leftistToSortedSlice(root)), nil
		},
	}

	defineModuleRecord(vm, "PriorityQueue", map[string]runtime.Value{
		"empty":   wrapPQ(nil),
		"isEmpty": pqIsEmpty,
		"length":  pqLength,
		"push":    pqPush,
		"peek":    pqPeek,
		"pop":     pqPop,
		"merge":   pqMerge,
		"ofList":  pqOfList,
		"toList":  pqToList,
	})
}
