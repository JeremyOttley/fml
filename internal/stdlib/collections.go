// Package stdlib implements the standard library for FML.
// It provides persistent AVL Map and Set collections with sync.Pool, lazy Seq
// generators, and Wadler Format pretty-printing. It also provides Mailbox
// actors on Go goroutines and channels, plus native HTTP, JSON, and File I/O.
package stdlib

import (
	"fmt"
	"sync"

	"fml/internal/runtime"
)

// AVLNode represents an immutable node in a persistent AVL Map or Set tree.
// Pooling nodes with sync.Pool and balancing tree height keeps lookups O(log N).
type AVLNode struct {
	Key    runtime.Value
	Val    runtime.Value
	Height int8
	Size   int32
	Left   *AVLNode
	Right  *AVLNode
}

var avlNodePool = sync.Pool{
	New: func() any {
		return &AVLNode{}
	},
}

func nodeSize(n *AVLNode) int32 {
	if n == nil {
		return 0
	}
	return n.Size
}

// AcquireAVLNode fetches a clean AVLNode from the global sync.Pool.
func AcquireAVLNode(k, v runtime.Value, left, right *AVLNode) *AVLNode {
	n := avlNodePool.Get().(*AVLNode)
	n.Key = k
	n.Val = v
	n.Left = left
	n.Right = right
	n.Height = 1 + maxHeight(nodeHeight(left), nodeHeight(right))
	n.Size = 1 + nodeSize(left) + nodeSize(right)
	return n
}

// ReleaseAVLNode returns an unshared AVLNode to the global sync.Pool.
func ReleaseAVLNode(n *AVLNode) {
	if n == nil {
		return
	}
	n.Key = nil
	n.Val = nil
	n.Left = nil
	n.Right = nil
	n.Height = 0
	n.Size = 0
	avlNodePool.Put(n)
}

func nodeHeight(n *AVLNode) int8 {
	if n == nil {
		return 0
	}
	return n.Height
}

func maxHeight(a, b int8) int8 {
	if a > b {
		return a
	}
	return b
}

func balanceFactor(n *AVLNode) int8 {
	if n == nil {
		return 0
	}
	return nodeHeight(n.Left) - nodeHeight(n.Right)
}

// newBalancedAVLNode constructs a height-balanced persistent AVLNode for
// (k, v, left, right) without allocating transient intermediate nodes during
// single or double rotations. Existing child subtrees are never mutated.
func newBalancedAVLNode(k, v runtime.Value, left, right *AVLNode) *AVLNode {
	bf := nodeHeight(left) - nodeHeight(right)
	if bf > 1 {
		if balanceFactor(left) < 0 {
			// LR double rotation.
			lr := left.Right
			newL := AcquireAVLNode(left.Key, left.Val, left.Left, lr.Left)
			newR := AcquireAVLNode(k, v, lr.Right, right)
			return AcquireAVLNode(lr.Key, lr.Val, newL, newR)
		}
		// LL single right rotation.
		newR := AcquireAVLNode(k, v, left.Right, right)
		return AcquireAVLNode(left.Key, left.Val, left.Left, newR)
	}
	if bf < -1 {
		if balanceFactor(right) > 0 {
			// RL double rotation.
			rl := right.Left
			newL := AcquireAVLNode(k, v, left, rl.Left)
			newR := AcquireAVLNode(right.Key, right.Val, rl.Right, right.Right)
			return AcquireAVLNode(rl.Key, rl.Val, newL, newR)
		}
		// RR single left rotation.
		newL := AcquireAVLNode(k, v, left, right.Left)
		return AcquireAVLNode(right.Key, right.Val, newL, right.Right)
	}
	return AcquireAVLNode(k, v, left, right)
}

// AVLInsert returns a new persistent AVL tree with (k, v) inserted or updated,
// leaving the original tree root completely unmodified.
func AVLInsert(root *AVLNode, k, v runtime.Value) *AVLNode {
	if root == nil {
		return AcquireAVLNode(k, v, nil, nil)
	}
	cmp := runtime.CompareValues(k, root.Key)
	if cmp == 0 {
		return AcquireAVLNode(k, v, root.Left, root.Right)
	}
	if cmp < 0 {
		newLeft := AVLInsert(root.Left, k, v)
		return newBalancedAVLNode(root.Key, root.Val, newLeft, root.Right)
	}
	newRight := AVLInsert(root.Right, k, v)
	return newBalancedAVLNode(root.Key, root.Val, root.Left, newRight)
}

func avlInsertIfAbsent(root *AVLNode, k, v runtime.Value) *AVLNode {
	if root == nil {
		return AcquireAVLNode(k, v, nil, nil)
	}
	cmp := runtime.CompareValues(k, root.Key)
	if cmp == 0 {
		return root
	}
	if cmp < 0 {
		newLeft := avlInsertIfAbsent(root.Left, k, v)
		if newLeft == root.Left {
			return root
		}
		return newBalancedAVLNode(root.Key, root.Val, newLeft, root.Right)
	}
	newRight := avlInsertIfAbsent(root.Right, k, v)
	if newRight == root.Right {
		return root
	}
	return newBalancedAVLNode(root.Key, root.Val, root.Left, newRight)
}

func avlFindNode(root *AVLNode, k runtime.Value) *AVLNode {
	curr := root
	for curr != nil {
		cmp := runtime.CompareValues(k, curr.Key)
		if cmp == 0 {
			return curr
		}
		if cmp < 0 {
			curr = curr.Left
		} else {
			curr = curr.Right
		}
	}
	return nil
}

// AVLFind searches for key k in root in O(log N) time.
func AVLFind(root *AVLNode, k runtime.Value) (runtime.Value, bool) {
	if n := avlFindNode(root, k); n != nil {
		return n.Val, true
	}
	return nil, false
}

func avlMinNode(n *AVLNode) *AVLNode {
	curr := n
	for curr != nil && curr.Left != nil {
		curr = curr.Left
	}
	return curr
}

func avlMaxNode(n *AVLNode) *AVLNode {
	curr := n
	for curr != nil && curr.Right != nil {
		curr = curr.Right
	}
	return curr
}

func avlDeleteMin(n *AVLNode) (*AVLNode, *AVLNode) {
	if n.Left == nil {
		return n, n.Right
	}
	minNode, newLeft := avlDeleteMin(n.Left)
	return minNode, newBalancedAVLNode(n.Key, n.Val, newLeft, n.Right)
}

// AVLDelete returns a new persistent AVL tree with key k removed in O(log N)
// time, leaving the original tree root unmodified.
func AVLDelete(root *AVLNode, k runtime.Value) *AVLNode {
	if root == nil {
		return nil
	}
	cmp := runtime.CompareValues(k, root.Key)
	if cmp < 0 {
		newLeft := AVLDelete(root.Left, k)
		if newLeft == root.Left {
			return root
		}
		return newBalancedAVLNode(root.Key, root.Val, newLeft, root.Right)
	}
	if cmp > 0 {
		newRight := AVLDelete(root.Right, k)
		if newRight == root.Right {
			return root
		}
		return newBalancedAVLNode(root.Key, root.Val, root.Left, newRight)
	}
	if root.Left == nil {
		return root.Right
	}
	if root.Right == nil {
		return root.Left
	}
	succ, newRight := avlDeleteMin(root.Right)
	return newBalancedAVLNode(succ.Key, succ.Val, root.Left, newRight)
}

// AVLInOrder appends all nodes of root in ascending key order into out.
func AVLInOrder(root *AVLNode, out *[]*AVLNode) {
	if root == nil {
		return
	}
	need := len(*out) + int(root.Size)
	if cap(*out) < need {
		grown := make([]*AVLNode, len(*out), need)
		copy(grown, *out)
		*out = grown
	}
	avlInOrderAppend(root, out)
}

func avlInOrderAppend(root *AVLNode, out *[]*AVLNode) {
	if root == nil {
		return
	}
	avlInOrderAppend(root.Left, out)
	*out = append(*out, root)
	avlInOrderAppend(root.Right, out)
}

func avlFillInOrder(n *AVLNode, dst []*AVLNode, idx int) int {
	if n == nil {
		return idx
	}
	idx = avlFillInOrder(n.Left, dst, idx)
	dst[idx] = n
	return avlFillInOrder(n.Right, dst, idx+1)
}

// avlBuildFromSortedNodes builds a minimally-tall, balanced persistent AVL tree
// in O(N) time with zero comparisons and zero rotations from a strictly
// ascending slice of nodes.
func avlBuildFromSortedNodes(nodes []*AVLNode) *AVLNode {
	n := len(nodes)
	if n == 0 {
		return nil
	}
	mid := n / 2
	src := nodes[mid]
	left := avlBuildFromSortedNodes(nodes[:mid])
	right := avlBuildFromSortedNodes(nodes[mid+1:])
	return AcquireAVLNode(src.Key, src.Val, left, right)
}

func avlBuildFromSortedKeys(keys []runtime.Value) *AVLNode {
	n := len(keys)
	if n == 0 {
		return nil
	}
	mid := n / 2
	left := avlBuildFromSortedKeys(keys[:mid])
	right := avlBuildFromSortedKeys(keys[mid+1:])
	return AcquireAVLNode(keys[mid], runtime.Unit, left, right)
}

func avlKeysToList(n *AVLNode, tail *runtime.ListVal) *runtime.ListVal {
	if n == nil {
		return tail
	}
	tail = avlKeysToList(n.Right, tail)
	tail = &runtime.ListVal{Head: n.Key, Tail: tail}
	return avlKeysToList(n.Left, tail)
}

func avlValuesToList(n *AVLNode, tail *runtime.ListVal) *runtime.ListVal {
	if n == nil {
		return tail
	}
	tail = avlValuesToList(n.Right, tail)
	tail = &runtime.ListVal{Head: n.Val, Tail: tail}
	return avlValuesToList(n.Left, tail)
}

func avlPairsToList(n *AVLNode, tail *runtime.ListVal) *runtime.ListVal {
	if n == nil {
		return tail
	}
	tail = avlPairsToList(n.Right, tail)
	tail = &runtime.ListVal{
		Head: runtime.TupleVal{Elems: []runtime.Value{n.Key, n.Val}},
		Tail: tail,
	}
	return avlPairsToList(n.Left, tail)
}

func avlMapValues(v *runtime.VM, fn runtime.Value, n *AVLNode) (*AVLNode, error) {
	if n == nil {
		return nil, nil
	}
	left, err := avlMapValues(v, fn, n.Left)
	if err != nil {
		return nil, err
	}
	mappedVal, err := v.Apply2(fn, n.Key, n.Val)
	if err != nil {
		return nil, err
	}
	right, err := avlMapValues(v, fn, n.Right)
	if err != nil {
		return nil, err
	}
	return AcquireAVLNode(n.Key, runtime.Deref(mappedVal), left, right), nil
}

func avlFilterMapCollect(v *runtime.VM, pred runtime.Value, n *AVLNode, kept []*AVLNode) ([]*AVLNode, error) {
	if n == nil {
		return kept, nil
	}
	var err error
	kept, err = avlFilterMapCollect(v, pred, n.Left, kept)
	if err != nil {
		return nil, err
	}
	keepVal, err := v.Apply2(pred, n.Key, n.Val)
	if err != nil {
		return nil, err
	}
	if bv, ok := runtime.Deref(keepVal).(runtime.BoolVal); ok && bv.V {
		kept = append(kept, n)
	}
	return avlFilterMapCollect(v, pred, n.Right, kept)
}

func avlPartitionMapCollect(v *runtime.VM, pred runtime.Value, n *AVLNode, yes, no []*AVLNode) ([]*AVLNode, []*AVLNode, error) {
	if n == nil {
		return yes, no, nil
	}
	var err error
	yes, no, err = avlPartitionMapCollect(v, pred, n.Left, yes, no)
	if err != nil {
		return nil, nil, err
	}
	res, err := v.Apply2(pred, n.Key, n.Val)
	if err != nil {
		return nil, nil, err
	}
	if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
		yes = append(yes, n)
	} else {
		no = append(no, n)
	}
	return avlPartitionMapCollect(v, pred, n.Right, yes, no)
}

func avlFoldMap(v *runtime.VM, folder, state runtime.Value, n *AVLNode, foldArgs *[3]runtime.Value) (runtime.Value, error) {
	if n == nil {
		return state, nil
	}
	var err error
	state, err = avlFoldMap(v, folder, state, n.Left, foldArgs)
	if err != nil {
		return nil, err
	}
	foldArgs[0] = state
	foldArgs[1] = n.Key
	foldArgs[2] = n.Val
	state, err = v.ApplyN(folder, foldArgs[:])
	if err != nil {
		return nil, err
	}
	return avlFoldMap(v, folder, state, n.Right, foldArgs)
}

func avlExistsMap(v *runtime.VM, pred runtime.Value, n *AVLNode) (bool, error) {
	if n == nil {
		return false, nil
	}
	found, err := avlExistsMap(v, pred, n.Left)
	if err != nil || found {
		return found, err
	}
	res, err := v.Apply2(pred, n.Key, n.Val)
	if err != nil {
		return false, err
	}
	if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
		return true, nil
	}
	return avlExistsMap(v, pred, n.Right)
}

func avlForallMap(v *runtime.VM, pred runtime.Value, n *AVLNode) (bool, error) {
	if n == nil {
		return true, nil
	}
	okAll, err := avlForallMap(v, pred, n.Left)
	if err != nil || !okAll {
		return okAll, err
	}
	res, err := v.Apply2(pred, n.Key, n.Val)
	if err != nil {
		return false, err
	}
	if bv, ok := runtime.Deref(res).(runtime.BoolVal); !ok || !bv.V {
		return false, nil
	}
	return avlForallMap(v, pred, n.Right)
}

func avlFindKeyMap(v *runtime.VM, pred runtime.Value, n *AVLNode) (runtime.Value, bool, error) {
	if n == nil {
		return nil, false, nil
	}
	k, found, err := avlFindKeyMap(v, pred, n.Left)
	if err != nil || found {
		return k, found, err
	}
	res, err := v.Apply2(pred, n.Key, n.Val)
	if err != nil {
		return nil, false, err
	}
	if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
		return n.Key, true, nil
	}
	return avlFindKeyMap(v, pred, n.Right)
}

func avlInsertAllSet(dst, src *AVLNode) *AVLNode {
	if src == nil {
		return dst
	}
	dst = avlInsertAllSet(dst, src.Left)
	dst = AVLInsert(dst, src.Key, runtime.Unit)
	return avlInsertAllSet(dst, src.Right)
}

func avlInsertAllSetIfAbsent(dst, src *AVLNode) *AVLNode {
	if src == nil {
		return dst
	}
	dst = avlInsertAllSetIfAbsent(dst, src.Left)
	dst = avlInsertIfAbsent(dst, src.Key, runtime.Unit)
	return avlInsertAllSetIfAbsent(dst, src.Right)
}

func avlDeleteAllSet(dst, src *AVLNode) *AVLNode {
	if src == nil || dst == nil {
		return dst
	}
	dst = avlDeleteAllSet(dst, src.Left)
	dst = AVLDelete(dst, src.Key)
	return avlDeleteAllSet(dst, src.Right)
}

func avlIntersectProbeLeft(s1, s2 *AVLNode, kept []*AVLNode) []*AVLNode {
	if s1 == nil {
		return kept
	}
	kept = avlIntersectProbeLeft(s1.Left, s2, kept)
	if avlFindNode(s2, s1.Key) != nil {
		kept = append(kept, s1)
	}
	return avlIntersectProbeLeft(s1.Right, s2, kept)
}

func avlIntersectProbeRight(s1, s2 *AVLNode, kept []*AVLNode) []*AVLNode {
	if s2 == nil {
		return kept
	}
	kept = avlIntersectProbeRight(s1, s2.Left, kept)
	if hit := avlFindNode(s1, s2.Key); hit != nil {
		kept = append(kept, hit)
	}
	return avlIntersectProbeRight(s1, s2.Right, kept)
}

func avlSetUnion(s1, s2 *AVLNode) *AVLNode {
	if s1 == nil {
		return s2
	}
	if s2 == nil || s1 == s2 {
		return s1
	}
	c1 := int(s1.Size)
	c2 := int(s2.Size)
	if c2*16 < c1 {
		return avlInsertAllSet(s1, s2)
	}
	if c1*16 < c2 {
		return avlInsertAllSetIfAbsent(s2, s1)
	}
	buf := make([]*AVLNode, c1+c2)
	n1 := buf[:c1]
	n2 := buf[c1:]
	avlFillInOrder(s1, n1, 0)
	avlFillInOrder(s2, n2, 0)
	merged := make([]*AVLNode, 0, c1+c2)
	i, j := 0, 0
	for i < c1 && j < c2 {
		cmp := runtime.CompareValues(n1[i].Key, n2[j].Key)
		if cmp < 0 {
			merged = append(merged, n1[i])
			i++
		} else if cmp > 0 {
			merged = append(merged, n2[j])
			j++
		} else {
			merged = append(merged, n2[j])
			i++
			j++
		}
	}
	if i < c1 {
		merged = append(merged, n1[i:]...)
	}
	if j < c2 {
		merged = append(merged, n2[j:]...)
	}
	return avlBuildFromSortedNodes(merged)
}

func avlSetIntersect(s1, s2 *AVLNode) *AVLNode {
	if s1 == nil || s2 == nil {
		return nil
	}
	if s1 == s2 {
		return s1
	}
	c1 := int(s1.Size)
	c2 := int(s2.Size)
	if c1*16 < c2 {
		kept := avlIntersectProbeLeft(s1, s2, make([]*AVLNode, 0, c1))
		if len(kept) == c1 {
			return s1
		}
		return avlBuildFromSortedNodes(kept)
	}
	if c2*16 < c1 {
		kept := avlIntersectProbeRight(s1, s2, make([]*AVLNode, 0, c2))
		return avlBuildFromSortedNodes(kept)
	}
	buf := make([]*AVLNode, c1+c2)
	n1 := buf[:c1]
	n2 := buf[c1:]
	avlFillInOrder(s1, n1, 0)
	avlFillInOrder(s2, n2, 0)
	i, j, w := 0, 0, 0
	for i < c1 && j < c2 {
		cmp := runtime.CompareValues(n1[i].Key, n2[j].Key)
		if cmp < 0 {
			i++
		} else if cmp > 0 {
			j++
		} else {
			n1[w] = n1[i]
			w++
			i++
			j++
		}
	}
	if w == 0 {
		return nil
	}
	if w == c1 {
		return s1
	}
	return avlBuildFromSortedNodes(n1[:w])
}

func avlSetDiff(s1, s2 *AVLNode) *AVLNode {
	if s1 == nil || s1 == s2 {
		return nil
	}
	if s2 == nil {
		return s1
	}
	c1 := int(s1.Size)
	c2 := int(s2.Size)
	if c2*16 < c1 {
		return avlDeleteAllSet(s1, s2)
	}
	buf := make([]*AVLNode, c1+c2)
	n1 := buf[:c1]
	n2 := buf[c1:]
	avlFillInOrder(s1, n1, 0)
	avlFillInOrder(s2, n2, 0)
	i, j, w := 0, 0, 0
	for i < c1 && j < c2 {
		cmp := runtime.CompareValues(n1[i].Key, n2[j].Key)
		if cmp < 0 {
			n1[w] = n1[i]
			w++
			i++
		} else if cmp > 0 {
			j++
		} else {
			i++
			j++
		}
	}
	if i < c1 {
		w += copy(n1[w:], n1[i:])
	}
	if w == 0 {
		return nil
	}
	if w == c1 {
		return s1
	}
	return avlBuildFromSortedNodes(n1[:w])
}

func avlIsSubset(sub, super *AVLNode) bool {
	if sub == nil || sub == super {
		return true
	}
	if super == nil || sub.Size > super.Size {
		return false
	}
	return avlIsSubsetWalk(sub, super)
}

func avlIsSubsetWalk(sub, super *AVLNode) bool {
	if sub == nil {
		return true
	}
	if avlFindNode(super, sub.Key) == nil {
		return false
	}
	return avlIsSubsetWalk(sub.Left, super) && avlIsSubsetWalk(sub.Right, super)
}

func avlMapSetCollect(v *runtime.VM, fn runtime.Value, n *AVLNode, sorted *[]runtime.Value, fallback *bool, res **AVLNode) error {
	if n == nil {
		return nil
	}
	if err := avlMapSetCollect(v, fn, n.Left, sorted, fallback, res); err != nil {
		return err
	}
	mapped, err := v.Apply(fn, n.Key)
	if err != nil {
		return err
	}
	k := runtime.Deref(mapped)
	if *fallback {
		*res = AVLInsert(*res, k, runtime.Unit)
	} else {
		s := *sorted
		if len(s) == 0 {
			*sorted = append(s, k)
		} else {
			cmp := runtime.CompareValues(s[len(s)-1], k)
			if cmp < 0 {
				*sorted = append(s, k)
			} else if cmp == 0 {
				s[len(s)-1] = k
			} else {
				*fallback = true
				*res = AVLInsert(avlBuildFromSortedKeys(s), k, runtime.Unit)
			}
		}
	}
	return avlMapSetCollect(v, fn, n.Right, sorted, fallback, res)
}

func avlFilterSetCollect(v *runtime.VM, pred runtime.Value, n *AVLNode, kept []*AVLNode) ([]*AVLNode, error) {
	if n == nil {
		return kept, nil
	}
	var err error
	kept, err = avlFilterSetCollect(v, pred, n.Left, kept)
	if err != nil {
		return nil, err
	}
	keep, err := v.Apply(pred, n.Key)
	if err != nil {
		return nil, err
	}
	if bv, ok := runtime.Deref(keep).(runtime.BoolVal); ok && bv.V {
		kept = append(kept, n)
	}
	return avlFilterSetCollect(v, pred, n.Right, kept)
}

func avlPartitionSetCollect(v *runtime.VM, pred runtime.Value, n *AVLNode, yes, no []*AVLNode) ([]*AVLNode, []*AVLNode, error) {
	if n == nil {
		return yes, no, nil
	}
	var err error
	yes, no, err = avlPartitionSetCollect(v, pred, n.Left, yes, no)
	if err != nil {
		return nil, nil, err
	}
	res, err := v.Apply(pred, n.Key)
	if err != nil {
		return nil, nil, err
	}
	if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
		yes = append(yes, n)
	} else {
		no = append(no, n)
	}
	return avlPartitionSetCollect(v, pred, n.Right, yes, no)
}

func avlFoldSet(v *runtime.VM, folder, state runtime.Value, n *AVLNode) (runtime.Value, error) {
	if n == nil {
		return state, nil
	}
	var err error
	state, err = avlFoldSet(v, folder, state, n.Left)
	if err != nil {
		return nil, err
	}
	state, err = v.Apply2(folder, state, n.Key)
	if err != nil {
		return nil, err
	}
	return avlFoldSet(v, folder, state, n.Right)
}

func avlExistsSet(v *runtime.VM, pred runtime.Value, n *AVLNode) (bool, error) {
	if n == nil {
		return false, nil
	}
	found, err := avlExistsSet(v, pred, n.Left)
	if err != nil || found {
		return found, err
	}
	res, err := v.Apply(pred, n.Key)
	if err != nil {
		return false, err
	}
	if bv, ok := runtime.Deref(res).(runtime.BoolVal); ok && bv.V {
		return true, nil
	}
	return avlExistsSet(v, pred, n.Right)
}

func avlForallSet(v *runtime.VM, pred runtime.Value, n *AVLNode) (bool, error) {
	if n == nil {
		return true, nil
	}
	okAll, err := avlForallSet(v, pred, n.Left)
	if err != nil || !okAll {
		return okAll, err
	}
	res, err := v.Apply(pred, n.Key)
	if err != nil {
		return false, err
	}
	if bv, ok := runtime.Deref(res).(runtime.BoolVal); !ok || !bv.V {
		return false, nil
	}
	return avlForallSet(v, pred, n.Right)
}

// AVLCount returns the total number of entries in root in O(1) time.
func AVLCount(root *AVLNode) int64 {
	if root == nil {
		return 0
	}
	return int64(root.Size)
}

func formatMapPayload(p any) string {
	root, _ := p.(*AVLNode)
	return fmt.Sprintf("map[count=%d]", AVLCount(root))
}

func formatSetPayload(p any) string {
	root, _ := p.(*AVLNode)
	return fmt.Sprintf("set[count=%d]", AVLCount(root))
}

func wrapMap(root *AVLNode) *runtime.NativeVal {
	return &runtime.NativeVal{
		Kind:    "Map",
		Payload: root,
		Format:  formatMapPayload,
	}
}

func wrapSet(root *AVLNode) *runtime.NativeVal {
	return &runtime.NativeVal{
		Kind:    "Set",
		Payload: root,
		Format:  formatSetPayload,
	}
}

func unwrapAVLKind(fnName, kind string, v runtime.Value) (*AVLNode, error) {
	dv := runtime.Deref(v)
	nv, ok := dv.(*runtime.NativeVal)
	if !ok || nv.Kind != kind {
		return nil, fmt.Errorf("%s: expected %s, got %v", fnName, kind, dv)
	}
	if nv.Payload == nil {
		return nil, nil
	}
	node, ok := nv.Payload.(*AVLNode)
	if !ok {
		return nil, fmt.Errorf("%s: invalid %s payload", fnName, kind)
	}
	return node, nil
}

func unwrapMap(fnName string, v runtime.Value) (*AVLNode, error) {
	return unwrapAVLKind(fnName, "Map", v)
}

func unwrapSet(fnName string, v runtime.Value) (*AVLNode, error) {
	return unwrapAVLKind(fnName, "Set", v)
}

// RegisterCollections binds persistent `Map` and `Set` modules into vm.
func RegisterCollections(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")
	emptyMap := wrapMap(nil)
	mapAdd := &runtime.BuiltinVal{
		Name:  "Map.add",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			k := runtime.Deref(args[0])
			v := runtime.Deref(args[1])
			m, err := unwrapMap("Map.add", args[2])
			if err != nil {
				return nil, err
			}
			return wrapMap(AVLInsert(m, k, v)), nil
		},
	}
	mapFind := &runtime.BuiltinVal{
		Name:  "Map.find",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			k := runtime.Deref(args[0])
			m, err := unwrapMap("Map.find", args[1])
			if err != nil {
				return nil, err
			}
			val, ok := AVLFind(m, k)
			if !ok {
				return nil, fmt.Errorf("Map.find: key %v not found", k)
			}
			return val, nil
		},
	}
	mapTryFind := &runtime.BuiltinVal{
		Name:  "Map.tryFind",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			k := runtime.Deref(args[0])
			m, err := unwrapMap("Map.tryFind", args[1])
			if err != nil {
				return nil, err
			}
			val, ok := AVLFind(m, k)
			if !ok {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: val}, nil
		},
	}
	mapContainsKey := &runtime.BuiltinVal{
		Name:  "Map.containsKey",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			k := runtime.Deref(args[0])
			m, err := unwrapMap("Map.containsKey", args[1])
			if err != nil {
				return nil, err
			}
			_, ok := AVLFind(m, k)
			return runtime.BoolVal{V: ok}, nil
		},
	}
	mapCount := &runtime.BuiltinVal{
		Name:  "Map.count",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m, err := unwrapMap("Map.count", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: AVLCount(m)}, nil
		},
	}
	mapRemove := &runtime.BuiltinVal{
		Name:  "Map.remove",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			k := runtime.Deref(args[0])
			m, err := unwrapMap("Map.remove", args[1])
			if err != nil {
				return nil, err
			}
			return wrapMap(AVLDelete(m, k)), nil
		},
	}
	mapKeys := &runtime.BuiltinVal{
		Name:  "Map.keys",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m, err := unwrapMap("Map.keys", args[0])
			if err != nil {
				return nil, err
			}
			return avlKeysToList(m, runtime.EmptyList), nil
		},
	}
	mapValues := &runtime.BuiltinVal{
		Name:  "Map.values",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m, err := unwrapMap("Map.values", args[0])
			if err != nil {
				return nil, err
			}
			return avlValuesToList(m, runtime.EmptyList), nil
		},
	}
	mapToList := &runtime.BuiltinVal{
		Name:  "Map.toList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m, err := unwrapMap("Map.toList", args[0])
			if err != nil {
				return nil, err
			}
			return avlPairsToList(m, runtime.EmptyList), nil
		},
	}
	mapOfList := &runtime.BuiltinVal{
		Name:  "Map.ofList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			var res *AVLNode
			arg := runtime.Deref(args[0])
			if lv, ok := arg.(*runtime.ListVal); ok {
				for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
					tv, ok := runtime.Deref(curr.Head).(runtime.TupleVal)
					if !ok || len(tv.Elems) < 2 {
						return nil, fmt.Errorf("Map.ofList: expected (key, value) tuple, got %v", curr.Head)
					}
					res = AVLInsert(res, runtime.Deref(tv.Elems[0]), runtime.Deref(tv.Elems[1]))
				}
				return wrapMap(res), nil
			}
			items := runtime.ListToSlice(arg)
			for _, elem := range items {
				tv, ok := runtime.Deref(elem).(runtime.TupleVal)
				if !ok || len(tv.Elems) < 2 {
					return nil, fmt.Errorf("Map.ofList: expected (key, value) tuple, got %v", elem)
				}
				res = AVLInsert(res, runtime.Deref(tv.Elems[0]), runtime.Deref(tv.Elems[1]))
			}
			return wrapMap(res), nil
		},
	}
	mapMap := &runtime.BuiltinVal{
		Name:  "Map.map",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			m, err := unwrapMap("Map.map", args[1])
			if err != nil {
				return nil, err
			}
			if m == nil {
				return emptyMap, nil
			}
			res, err := avlMapValues(v, fn, m)
			if err != nil {
				return nil, err
			}
			return wrapMap(res), nil
		},
	}
	mapFilter := &runtime.BuiltinVal{
		Name:  "Map.filter",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			m, err := unwrapMap("Map.filter", args[1])
			if err != nil {
				return nil, err
			}
			if m == nil {
				return emptyMap, nil
			}
			var stackBuf [16]*AVLNode
			kept, err := avlFilterMapCollect(v, pred, m, stackBuf[:0])
			if err != nil {
				return nil, err
			}
			if len(kept) == 0 {
				return emptyMap, nil
			}
			if len(kept) == int(m.Size) {
				return wrapMap(m), nil
			}
			return wrapMap(avlBuildFromSortedNodes(kept)), nil
		},
	}
	mapFold := &runtime.BuiltinVal{
		Name:  "Map.fold",
		Arity: 3,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			folder := runtime.Deref(args[0])
			state := runtime.Deref(args[1])
			m, err := unwrapMap("Map.fold", args[2])
			if err != nil {
				return nil, err
			}
			var foldArgs [3]runtime.Value
			return avlFoldMap(v, folder, state, m, &foldArgs)
		},
	}
	mapIsEmpty := &runtime.BuiltinVal{
		Name:  "Map.isEmpty",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			m, err := unwrapMap("Map.isEmpty", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: m == nil}, nil
		},
	}
	mapExists := &runtime.BuiltinVal{
		Name:  "Map.exists",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			m, err := unwrapMap("Map.exists", args[1])
			if err != nil {
				return nil, err
			}
			found, err := avlExistsMap(v, pred, m)
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: found}, nil
		},
	}
	mapForall := &runtime.BuiltinVal{
		Name:  "Map.forall",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			m, err := unwrapMap("Map.forall", args[1])
			if err != nil {
				return nil, err
			}
			okAll, err := avlForallMap(v, pred, m)
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: okAll}, nil
		},
	}
	mapFindKey := &runtime.BuiltinVal{
		Name:  "Map.findKey",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			m, err := unwrapMap("Map.findKey", args[1])
			if err != nil {
				return nil, err
			}
			k, found, err := avlFindKeyMap(v, pred, m)
			if err != nil {
				return nil, err
			}
			if found {
				return k, nil
			}
			return nil, fmt.Errorf("Map.findKey: no matching key found")
		},
	}
	mapTryFindKey := &runtime.BuiltinVal{
		Name:  "Map.tryFindKey",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			m, err := unwrapMap("Map.tryFindKey", args[1])
			if err != nil {
				return nil, err
			}
			k, found, err := avlFindKeyMap(v, pred, m)
			if err != nil {
				return nil, err
			}
			if found {
				return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: k}, nil
			}
			return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
		},
	}
	mapPartition := &runtime.BuiltinVal{
		Name:  "Map.partition",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			m, err := unwrapMap("Map.partition", args[1])
			if err != nil {
				return nil, err
			}
			if m == nil {
				return runtime.TupleVal{Elems: []runtime.Value{emptyMap, emptyMap}}, nil
			}
			var yesBuf, noBuf [16]*AVLNode
			yesNodes, noNodes, err := avlPartitionMapCollect(v, pred, m, yesBuf[:0], noBuf[:0])
			if err != nil {
				return nil, err
			}
			if len(yesNodes) == 0 {
				return runtime.TupleVal{Elems: []runtime.Value{emptyMap, wrapMap(m)}}, nil
			}
			if len(noNodes) == 0 {
				return runtime.TupleVal{Elems: []runtime.Value{wrapMap(m), emptyMap}}, nil
			}
			return runtime.TupleVal{Elems: []runtime.Value{
				wrapMap(avlBuildFromSortedNodes(yesNodes)),
				wrapMap(avlBuildFromSortedNodes(noNodes)),
			}}, nil
		},
	}

	defineModuleRecord(vm, "Map", map[string]runtime.Value{
		"empty":       emptyMap,
		"isEmpty":     mapIsEmpty,
		"add":         mapAdd,
		"remove":      mapRemove,
		"find":        mapFind,
		"tryFind":     mapTryFind,
		"findKey":     mapFindKey,
		"tryFindKey":  mapTryFindKey,
		"containsKey": mapContainsKey,
		"count":       mapCount,
		"keys":        mapKeys,
		"values":      mapValues,
		"toList":      mapToList,
		"ofList":      mapOfList,
		"map":         mapMap,
		"filter":      mapFilter,
		"fold":        mapFold,
		"exists":      mapExists,
		"forall":      mapForall,
		"partition":   mapPartition,
	})

	emptySet := wrapSet(nil)
	setAdd := &runtime.BuiltinVal{
		Name:  "Set.add",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			elem := runtime.Deref(args[0])
			s, err := unwrapSet("Set.add", args[1])
			if err != nil {
				return nil, err
			}
			return wrapSet(AVLInsert(s, elem, runtime.Unit)), nil
		},
	}
	setRemove := &runtime.BuiltinVal{
		Name:  "Set.remove",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			elem := runtime.Deref(args[0])
			s, err := unwrapSet("Set.remove", args[1])
			if err != nil {
				return nil, err
			}
			return wrapSet(AVLDelete(s, elem)), nil
		},
	}
	setContains := &runtime.BuiltinVal{
		Name:  "Set.contains",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			elem := runtime.Deref(args[0])
			s, err := unwrapSet("Set.contains", args[1])
			if err != nil {
				return nil, err
			}
			_, ok := AVLFind(s, elem)
			return runtime.BoolVal{V: ok}, nil
		},
	}
	setCount := &runtime.BuiltinVal{
		Name:  "Set.count",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := unwrapSet("Set.count", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.IntVal{V: AVLCount(s)}, nil
		},
	}
	setUnion := &runtime.BuiltinVal{
		Name:  "Set.union",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s1, err := unwrapSet("Set.union", args[0])
			if err != nil {
				return nil, err
			}
			s2, err := unwrapSet("Set.union", args[1])
			if err != nil {
				return nil, err
			}
			return wrapSet(avlSetUnion(s1, s2)), nil
		},
	}
	setIntersect := &runtime.BuiltinVal{
		Name:  "Set.intersect",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s1, err := unwrapSet("Set.intersect", args[0])
			if err != nil {
				return nil, err
			}
			s2, err := unwrapSet("Set.intersect", args[1])
			if err != nil {
				return nil, err
			}
			return wrapSet(avlSetIntersect(s1, s2)), nil
		},
	}
	setDiff := &runtime.BuiltinVal{
		Name:  "Set.diff",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s1, err := unwrapSet("Set.diff", args[0])
			if err != nil {
				return nil, err
			}
			s2, err := unwrapSet("Set.diff", args[1])
			if err != nil {
				return nil, err
			}
			return wrapSet(avlSetDiff(s1, s2)), nil
		},
	}
	setIsSubset := &runtime.BuiltinVal{
		Name:  "Set.isSubset",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s1, err := unwrapSet("Set.isSubset", args[0])
			if err != nil {
				return nil, err
			}
			s2, err := unwrapSet("Set.isSubset", args[1])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: avlIsSubset(s1, s2)}, nil
		},
	}
	setToList := &runtime.BuiltinVal{
		Name:  "Set.toList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := unwrapSet("Set.toList", args[0])
			if err != nil {
				return nil, err
			}
			return avlKeysToList(s, runtime.EmptyList), nil
		},
	}
	setOfList := &runtime.BuiltinVal{
		Name:  "Set.ofList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			var res *AVLNode
			arg := runtime.Deref(args[0])
			if lv, ok := arg.(*runtime.ListVal); ok {
				for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
					res = AVLInsert(res, runtime.Deref(curr.Head), runtime.Unit)
				}
				return wrapSet(res), nil
			}
			items := runtime.ListToSlice(arg)
			for _, elem := range items {
				res = AVLInsert(res, runtime.Deref(elem), runtime.Unit)
			}
			return wrapSet(res), nil
		},
	}
	setMap := &runtime.BuiltinVal{
		Name:  "Set.map",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			fn := runtime.Deref(args[0])
			s, err := unwrapSet("Set.map", args[1])
			if err != nil {
				return nil, err
			}
			if s == nil {
				return emptySet, nil
			}
			var stackBuf [16]runtime.Value
			sorted := stackBuf[:0]
			var fallback bool
			var res *AVLNode
			if err := avlMapSetCollect(v, fn, s, &sorted, &fallback, &res); err != nil {
				return nil, err
			}
			if !fallback {
				res = avlBuildFromSortedKeys(sorted)
			}
			return wrapSet(res), nil
		},
	}
	setFilter := &runtime.BuiltinVal{
		Name:  "Set.filter",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			s, err := unwrapSet("Set.filter", args[1])
			if err != nil {
				return nil, err
			}
			if s == nil {
				return emptySet, nil
			}
			var stackBuf [16]*AVLNode
			kept, err := avlFilterSetCollect(v, pred, s, stackBuf[:0])
			if err != nil {
				return nil, err
			}
			if len(kept) == 0 {
				return emptySet, nil
			}
			if len(kept) == int(s.Size) {
				return wrapSet(s), nil
			}
			return wrapSet(avlBuildFromSortedNodes(kept)), nil
		},
	}
	setFold := &runtime.BuiltinVal{
		Name:  "Set.fold",
		Arity: 3,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			folder := runtime.Deref(args[0])
			state := runtime.Deref(args[1])
			s, err := unwrapSet("Set.fold", args[2])
			if err != nil {
				return nil, err
			}
			return avlFoldSet(v, folder, state, s)
		},
	}
	setIsEmpty := &runtime.BuiltinVal{
		Name:  "Set.isEmpty",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := unwrapSet("Set.isEmpty", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: s == nil}, nil
		},
	}
	setIsSuperset := &runtime.BuiltinVal{
		Name:  "Set.isSuperset",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s1, err := unwrapSet("Set.isSuperset", args[0])
			if err != nil {
				return nil, err
			}
			s2, err := unwrapSet("Set.isSuperset", args[1])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: avlIsSubset(s2, s1)}, nil
		},
	}
	setExists := &runtime.BuiltinVal{
		Name:  "Set.exists",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			s, err := unwrapSet("Set.exists", args[1])
			if err != nil {
				return nil, err
			}
			found, err := avlExistsSet(v, pred, s)
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: found}, nil
		},
	}
	setForall := &runtime.BuiltinVal{
		Name:  "Set.forall",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			s, err := unwrapSet("Set.forall", args[1])
			if err != nil {
				return nil, err
			}
			okAll, err := avlForallSet(v, pred, s)
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: okAll}, nil
		},
	}
	setPartition := &runtime.BuiltinVal{
		Name:  "Set.partition",
		Arity: 2,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pred := runtime.Deref(args[0])
			s, err := unwrapSet("Set.partition", args[1])
			if err != nil {
				return nil, err
			}
			if s == nil {
				return runtime.TupleVal{Elems: []runtime.Value{emptySet, emptySet}}, nil
			}
			var yesBuf, noBuf [16]*AVLNode
			yesNodes, noNodes, err := avlPartitionSetCollect(v, pred, s, yesBuf[:0], noBuf[:0])
			if err != nil {
				return nil, err
			}
			if len(yesNodes) == 0 {
				return runtime.TupleVal{Elems: []runtime.Value{emptySet, wrapSet(s)}}, nil
			}
			if len(noNodes) == 0 {
				return runtime.TupleVal{Elems: []runtime.Value{wrapSet(s), emptySet}}, nil
			}
			return runtime.TupleVal{Elems: []runtime.Value{
				wrapSet(avlBuildFromSortedNodes(yesNodes)),
				wrapSet(avlBuildFromSortedNodes(noNodes)),
			}}, nil
		},
	}
	setMinElement := &runtime.BuiltinVal{
		Name:  "Set.minElement",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := unwrapSet("Set.minElement", args[0])
			if err != nil {
				return nil, err
			}
			m := avlMinNode(s)
			if m == nil {
				return nil, fmt.Errorf("Set.minElement: empty set")
			}
			return m.Key, nil
		},
	}
	setMaxElement := &runtime.BuiltinVal{
		Name:  "Set.maxElement",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := unwrapSet("Set.maxElement", args[0])
			if err != nil {
				return nil, err
			}
			m := avlMaxNode(s)
			if m == nil {
				return nil, fmt.Errorf("Set.maxElement: empty set")
			}
			return m.Key, nil
		},
	}

	defineModuleRecord(vm, "Set", map[string]runtime.Value{
		"empty":      emptySet,
		"isEmpty":    setIsEmpty,
		"add":        setAdd,
		"remove":     setRemove,
		"contains":   setContains,
		"count":      setCount,
		"union":      setUnion,
		"intersect":  setIntersect,
		"diff":       setDiff,
		"isSubset":   setIsSubset,
		"isSuperset": setIsSuperset,
		"toList":     setToList,
		"ofList":     setOfList,
		"map":        setMap,
		"filter":     setFilter,
		"fold":       setFold,
		"exists":     setExists,
		"forall":     setForall,
		"partition":  setPartition,
		"minElement": setMinElement,
		"maxElement": setMaxElement,
	})

	RegisterDict(vm)
	RegisterStringBuilder(vm)
}

func defineModuleRecord(vm *runtime.VM, modName string, members map[string]runtime.Value) {
	rec := runtime.NewRecordVal(len(members), true)
	for k, v := range members {
		fid := vm.Prog.Strings.InternString(k)
		rec.Fields = append(rec.Fields, runtime.RecordField{ID: fid, Name: k, Val: v})
		vm.DefineGlobal(modName+"."+k, v)
	}
	vm.DefineGlobal(modName, rec)
}
