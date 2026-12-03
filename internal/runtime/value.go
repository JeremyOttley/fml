// Package runtime implements the closed-interface Value representation and
// tail-call-optimized IR execution engine for FML.
//
// Jaime says: Go doesn't have sum types, so we build our own with a closed
// interface and an unexported `isValue()` marker method. Then a Go type switch
// is as close to a hardware jump table as the runtime will give us.
package runtime

import (
	"context"
	"errors"
	"fmt"
	"math"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"fml/internal/ir"
	"fml/internal/token"
)

// Value is a closed sum-type interface representing any runtime FML value.
type Value interface {
	isValue()
	String() string
}

// UnitVal represents the singleton `()` value.
type UnitVal struct{}

func (UnitVal) isValue()       {}
func (UnitVal) String() string { return "()" }

// Unit is the canonical singleton UnitVal.
var Unit Value = UnitVal{}

// BoolVal represents a boolean value.
type BoolVal struct{ V bool }

func (BoolVal) isValue() {}
func (b BoolVal) String() string {
	if b.V {
		return "true"
	}
	return "false"
}

// IntVal represents a 64-bit signed integer value.
type IntVal struct{ V int64 }

func (IntVal) isValue()       {}
func (i IntVal) String() string { return fmt.Sprintf("%d", i.V) }

// FloatVal represents a 64-bit IEEE-754 floating-point value.
type FloatVal struct{ V float64 }

func (FloatVal) isValue()       {}
func (f FloatVal) String() string { return fmt.Sprintf("%g", f.V) }

// StringVal represents an immutable UTF-8 string value.
type StringVal struct{ V string }

func (StringVal) isValue()       {}
func (s StringVal) String() string { return s.V }

// TupleVal represents a heterogeneous tuple `(v1, v2, ...)`.
type TupleVal struct{ Elems []Value }

func (TupleVal) isValue() {}
func (t TupleVal) String() string {
	parts := make([]string, len(t.Elems))
	for i, e := range t.Elems {
		parts[i] = e.String()
	}
	return "(" + strings.Join(parts, ", ") + ")"
}

// ListVal represents an immutable singly-linked list node (`Head :: Tail` or empty `nil`).
type ListVal struct {
	Empty bool
	Head  Value
	Tail  *ListVal
}

func (*ListVal) isValue() {}
func (l *ListVal) String() string {
	if l == nil || l.Empty {
		return "[]"
	}
	var parts []string
	curr := l
	for curr != nil && !curr.Empty {
		parts = append(parts, curr.Head.String())
		curr = curr.Tail
	}
	return "[" + strings.Join(parts, "; ") + "]"
}

// EmptyList is the singleton empty ListVal `[]`.
var EmptyList = &ListVal{Empty: true}

// ArrayVal represents a fixed-size mutable-in-place contiguous array `[| ... |]`.
// An embedded sync.RWMutex guards concurrent element reads and writes when
// shared across actors or parallel async tasks.
type ArrayVal struct {
	mu    sync.RWMutex
	Elems []Value
}

func (*ArrayVal) isValue() {}

// Len returns the number of elements in the array.
func (a *ArrayVal) Len() int {
	a.mu.RLock()
	n := len(a.Elems)
	a.mu.RUnlock()
	return n
}

// Get reads the element at idx under a read lock.
func (a *ArrayVal) Get(idx int) (Value, bool) {
	a.mu.RLock()
	defer a.mu.RUnlock()
	if idx < 0 || idx >= len(a.Elems) {
		return nil, false
	}
	return a.Elems[idx], true
}

// Set writes val to idx under a write lock, returning false if out of bounds.
func (a *ArrayVal) Set(idx int, val Value) bool {
	a.mu.Lock()
	defer a.mu.Unlock()
	if idx < 0 || idx >= len(a.Elems) {
		return false
	}
	a.Elems[idx] = val
	return true
}

// Snapshot returns a race-free shallow copy of the array's elements.
func (a *ArrayVal) Snapshot() []Value {
	a.mu.RLock()
	out := make([]Value, len(a.Elems))
	copy(out, a.Elems)
	a.mu.RUnlock()
	return out
}

func (a *ArrayVal) String() string {
	elems := a.Snapshot()
	parts := make([]string, len(elems))
	for i, e := range elems {
		parts[i] = e.String()
	}
	return "[|" + strings.Join(parts, "; ") + "|]"
}

// RecordVal represents a structural record or module namespace table.
// Access to mutable record fields is synchronized via mu for thread safety.
type RecordVal struct {
	mu     sync.RWMutex
	Fields map[token.StringID]Value
	ByName map[string]Value
}

func (*RecordVal) isValue() {}

// GetField retrieves a record field by StringID or name under a read lock.
func (r *RecordVal) GetField(fID token.StringID, fName string) (Value, bool) {
	r.mu.RLock()
	defer r.mu.RUnlock()
	if fID != token.NoString {
		if v, exists := r.Fields[fID]; exists {
			return v, true
		}
	}
	if fName != "" {
		if v, exists := r.ByName[fName]; exists {
			return v, true
		}
	}
	return nil, false
}

// SetField updates an existing record field under a write lock.
// Returns false if the field does not exist on the record.
func (r *RecordVal) SetField(fID token.StringID, fName string, v Value) bool {
	v = Deref(v)
	r.mu.Lock()
	defer r.mu.Unlock()
	_, inFields := r.Fields[fID]
	_, inByName := r.ByName[fName]
	if !inFields && !inByName {
		return false
	}
	if r.Fields == nil {
		r.Fields = make(map[token.StringID]Value, 4)
	}
	if r.ByName == nil {
		r.ByName = make(map[string]Value, 4)
	}
	if fID != token.NoString {
		r.Fields[fID] = v
	}
	if fName != "" {
		r.ByName[fName] = v
	}
	return true
}

// CopyInto copies all fields of r into dstFields and dstByName under a read lock.
func (r *RecordVal) CopyInto(dstFields map[token.StringID]Value, dstByName map[string]Value) {
	r.mu.RLock()
	defer r.mu.RUnlock()
	for k, v := range r.Fields {
		dstFields[k] = v
	}
	for k, v := range r.ByName {
		dstByName[k] = v
	}
}

// SnapshotByName returns a shallow copy of r.ByName taken under a read lock.
func (r *RecordVal) SnapshotByName() map[string]Value {
	r.mu.RLock()
	snap := make(map[string]Value, len(r.ByName))
	for k, v := range r.ByName {
		snap[k] = v
	}
	r.mu.RUnlock()
	return snap
}

func (r *RecordVal) String() string {
	snap := r.SnapshotByName()
	if len(snap) == 0 {
		return "{}"
	}
	var parts []string
	for k, v := range snap {
		parts = append(parts, fmt.Sprintf("%s = %s", k, v.String()))
	}
	return "{ " + strings.Join(parts, "; ") + " }"
}

// ADTVal represents an Algebraic Data Type (Discriminated Union, Option, or Result) variant.
type ADTVal struct {
	Tag     token.StringID
	TagName string
	Payload Value
}

func (ADTVal) isValue() {}
func (a ADTVal) String() string {
	if a.Payload == nil {
		return a.TagName
	}
	return fmt.Sprintf("%s(%s)", a.TagName, a.Payload.String())
}

// RefCell boxes a mutable variable (`let mutable`) so closures and loops mutate
// the shared storage location directly with thread-safe synchronization.
type RefCell struct {
	mu  sync.RWMutex
	Val Value
}

func (*RefCell) isValue() {}

// Get returns the current value stored in the RefCell under a read lock.
func (r *RefCell) Get() Value {
	r.mu.RLock()
	v := r.Val
	r.mu.RUnlock()
	return v
}

// Set updates the value stored in the RefCell under a write lock.
func (r *RefCell) Set(v Value) {
	r.mu.Lock()
	r.Val = v
	r.mu.Unlock()
}

func (r *RefCell) String() string { return r.Get().String() }

// ClosureVal represents a first-class function closure with its flat captured environment.
type ClosureVal struct {
	Param   token.StringID
	Body    ir.InstrID
	Env     map[token.StringID]Value
	SelfSym token.StringID
}

func (*ClosureVal) isValue()       {}
func (c *ClosureVal) String() string { return "<fn>" }

// BuiltinVal represents a curried native Go standard library function exposed to FML.
type BuiltinVal struct {
	Name  string
	Arity int
	Args  []Value
	Fn    func(vm *VM, args []Value) (Value, error)
}

func (*BuiltinVal) isValue()       {}
func (b *BuiltinVal) String() string { return fmt.Sprintf("<builtin:%s>", b.Name) }

// DisposableVal wraps a resource that implements deterministic `use` cleanup.
type DisposableVal struct {
	Inner     Value
	Disposed  bool
	OnDispose func()
}

func (*DisposableVal) isValue()       {}
func (d *DisposableVal) String() string { return d.Inner.String() }

// Dispose invokes the cleanup callback at most once.
func (d *DisposableVal) Dispose() {
	if !d.Disposed {
		d.Disposed = true
		if d.OnDispose != nil {
			d.OnDispose()
		}
	}
}

// NativeVal wraps specialized standard library structures (persistent AVL Map/Set,
// lazy Seq generators, Wadler Format documents, and MailboxProcessor actors)
// inside the closed Value sum type.
type NativeVal struct {
	Kind    string
	Payload any
	Format  func() string
}

func (*NativeVal) isValue() {}
func (n *NativeVal) String() string {
	if n.Format != nil {
		return n.Format()
	}
	return fmt.Sprintf("<%s>", n.Kind)
}

// DictEntry stores a single (key, value) pair in a DictVal.
type DictEntry struct {
	Key Value
	Val Value
}

// DictVal represents an O(1) amortized, thread-safe mutable hash dictionary (`Dict<'k, 'v>`).
// Comparable scalar keys (IntVal, StringVal, BoolVal, FloatVal, UnitVal) hit Go's native map
// directly with zero extra hashing; compound keys (TupleVal, *ListVal, ADTVal, *RecordVal)
// fall back to structural FNV-1a bucketing with ValuesEqual so unhashable Go types never panic.
type DictVal struct {
	Lock     sync.RWMutex
	Data     map[any]Value
	fallback map[uint64][]DictEntry
	fbCount  int
}

// NewDictVal allocates a DictVal with an optional initial capacity hint.
func NewDictVal(capacity int) *DictVal {
	if capacity < 0 {
		capacity = 0
	}
	return &DictVal{
		Data: make(map[any]Value, capacity),
	}
}

func (*DictVal) isValue() {}

func isScalarHashKey(v Value) bool {
	switch v.(type) {
	case IntVal, StringVal, BoolVal, FloatVal, UnitVal:
		return true
	default:
		return false
	}
}

func fnvMix(h, x uint64) uint64 {
	const fnvPrime = 1099511628211
	h ^= x
	h *= fnvPrime
	return h
}

func fnvHashString(h uint64, s string) uint64 {
	const fnvPrime = 1099511628211
	for i := 0; i < len(s); i++ {
		h ^= uint64(s[i])
		h *= fnvPrime
	}
	return h
}

func hashValue(v Value) uint64 {
	v = Deref(v)
	const fnvOffset = 14695981039346656037
	h := uint64(fnvOffset)
	switch tv := v.(type) {
	case UnitVal:
		return fnvMix(h, 1)
	case BoolVal:
		if tv.V {
			return fnvMix(h, 2)
		}
		return fnvMix(h, 3)
	case IntVal:
		return fnvMix(fnvMix(h, 4), uint64(tv.V))
	case FloatVal:
		f := tv.V
		if f == 0 {
			f = 0 // normalize -0.0 to +0.0
		}
		return fnvMix(fnvMix(h, 5), math.Float64bits(f))
	case StringVal:
		return fnvHashString(fnvMix(h, 6), tv.V)
	case TupleVal:
		h = fnvMix(h, 7)
		h = fnvMix(h, uint64(len(tv.Elems)))
		for _, e := range tv.Elems {
			h = fnvMix(h, hashValue(e))
		}
		return h
	case *ListVal:
		h = fnvMix(h, 8)
		curr := tv
		for curr != nil && !curr.Empty {
			h = fnvMix(h, hashValue(curr.Head))
			curr = curr.Tail
		}
		return h
	case ADTVal:
		h = fnvMix(fnvMix(h, 9), uint64(tv.Tag))
		if tv.Payload != nil {
			h = fnvMix(h, hashValue(tv.Payload))
		}
		return h
	case *RecordVal:
		snap := tv.SnapshotByName()
		h = fnvMix(fnvMix(h, 10), uint64(len(snap)))
		var xorAcc uint64
		for k, fv := range snap {
			fh := fnvHashString(fnvOffset, k)
			fh = fnvMix(fh, hashValue(fv))
			xorAcc ^= fh
		}
		return fnvMix(h, xorAcc)
	default:
		return fnvHashString(fnvMix(h, 11), fmt.Sprintf("%p", v))
	}
}

// Set inserts or updates key k with value v under a write lock.
func (d *DictVal) Set(k, v Value) {
	k = Deref(k)
	v = Deref(v)
	d.Lock.Lock()
	defer d.Lock.Unlock()
	if isScalarHashKey(k) {
		if d.Data == nil {
			d.Data = make(map[any]Value)
		}
		d.Data[k] = v
		return
	}
	if d.fallback == nil {
		d.fallback = make(map[uint64][]DictEntry)
	}
	h := hashValue(k)
	bucket := d.fallback[h]
	for i := range bucket {
		if ValuesEqual(bucket[i].Key, k) {
			bucket[i].Val = v
			return
		}
	}
	d.fallback[h] = append(bucket, DictEntry{Key: k, Val: v})
	d.fbCount++
}

// Get looks up key k under a read lock.
func (d *DictVal) Get(k Value) (Value, bool) {
	k = Deref(k)
	d.Lock.RLock()
	defer d.Lock.RUnlock()
	if isScalarHashKey(k) {
		v, ok := d.Data[k]
		return v, ok
	}
	if d.fallback == nil {
		return nil, false
	}
	h := hashValue(k)
	for _, entry := range d.fallback[h] {
		if ValuesEqual(entry.Key, k) {
			return entry.Val, true
		}
	}
	return nil, false
}

// Remove deletes key k under a write lock, returning true if the key was present.
func (d *DictVal) Remove(k Value) bool {
	k = Deref(k)
	d.Lock.Lock()
	defer d.Lock.Unlock()
	if isScalarHashKey(k) {
		if _, ok := d.Data[k]; !ok {
			return false
		}
		delete(d.Data, k)
		return true
	}
	if d.fallback == nil {
		return false
	}
	h := hashValue(k)
	bucket := d.fallback[h]
	for i := range bucket {
		if ValuesEqual(bucket[i].Key, k) {
			last := len(bucket) - 1
			bucket[i] = bucket[last]
			bucket[last] = DictEntry{}
			bucket = bucket[:last]
			if len(bucket) == 0 {
				delete(d.fallback, h)
			} else {
				d.fallback[h] = bucket
			}
			d.fbCount--
			return true
		}
	}
	return false
}

// ContainsKey reports whether key k is present in the dictionary.
func (d *DictVal) ContainsKey(k Value) bool {
	_, ok := d.Get(k)
	return ok
}

// Count returns the total number of entries in the dictionary.
func (d *DictVal) Count() int {
	d.Lock.RLock()
	n := len(d.Data) + d.fbCount
	d.Lock.RUnlock()
	return n
}

// Clear removes all entries from the dictionary.
func (d *DictVal) Clear() {
	d.Lock.Lock()
	clear(d.Data)
	clear(d.fallback)
	d.fbCount = 0
	d.Lock.Unlock()
}

// Entries returns a race-free snapshot of all (key, value) pairs.
func (d *DictVal) Entries() []DictEntry {
	d.Lock.RLock()
	out := make([]DictEntry, 0, len(d.Data)+d.fbCount)
	for k, v := range d.Data {
		if kv, ok := k.(Value); ok {
			out = append(out, DictEntry{Key: kv, Val: v})
		}
	}
	for _, bucket := range d.fallback {
		out = append(out, bucket...)
	}
	d.Lock.RUnlock()
	return out
}

// Keys returns a race-free snapshot of all keys.
func (d *DictVal) Keys() []Value {
	d.Lock.RLock()
	out := make([]Value, 0, len(d.Data)+d.fbCount)
	for k := range d.Data {
		if kv, ok := k.(Value); ok {
			out = append(out, kv)
		}
	}
	for _, bucket := range d.fallback {
		for _, entry := range bucket {
			out = append(out, entry.Key)
		}
	}
	d.Lock.RUnlock()
	return out
}

// Values returns a race-free snapshot of all values.
func (d *DictVal) Values() []Value {
	d.Lock.RLock()
	out := make([]Value, 0, len(d.Data)+d.fbCount)
	for _, v := range d.Data {
		out = append(out, v)
	}
	for _, bucket := range d.fallback {
		for _, entry := range bucket {
			out = append(out, entry.Val)
		}
	}
	d.Lock.RUnlock()
	return out
}

func (d *DictVal) String() string {
	return fmt.Sprintf("dict[count=%d]", d.Count())
}

// StringBuilderVal represents a mutable, thread-safe string builder backed by
// Go's strings.Builder for O(N) string assembly without intermediate allocations.
type StringBuilderVal struct {
	Lock    sync.Mutex
	Builder strings.Builder
}

// NewStringBuilderVal allocates a StringBuilderVal with an optional initial byte capacity.
func NewStringBuilderVal(capacity int) *StringBuilderVal {
	sb := &StringBuilderVal{}
	if capacity > 0 {
		sb.Builder.Grow(capacity)
	}
	return sb
}

func (*StringBuilderVal) isValue() {}

// Append appends s to the builder.
func (sb *StringBuilderVal) Append(s string) {
	sb.Lock.Lock()
	sb.Builder.WriteString(s)
	sb.Lock.Unlock()
}

// AppendLine appends s followed by a newline to the builder.
func (sb *StringBuilderVal) AppendLine(s string) {
	sb.Lock.Lock()
	sb.Builder.WriteString(s)
	sb.Builder.WriteByte('\n')
	sb.Lock.Unlock()
}

// Clear resets the builder to empty.
func (sb *StringBuilderVal) Clear() {
	sb.Lock.Lock()
	sb.Builder.Reset()
	sb.Lock.Unlock()
}

// Len returns the current accumulated byte length.
func (sb *StringBuilderVal) Len() int {
	sb.Lock.Lock()
	n := sb.Builder.Len()
	sb.Lock.Unlock()
	return n
}

// ToString returns the accumulated string.
func (sb *StringBuilderVal) ToString() string {
	sb.Lock.Lock()
	s := sb.Builder.String()
	sb.Lock.Unlock()
	return s
}

func (sb *StringBuilderVal) String() string {
	return sb.ToString()
}

// ErrChanClosed is returned when sending on a closed ChanVal.
var ErrChanClosed = errors.New("channel is closed")

// ChanVal represents a first-class typed CSP channel (`Chan<'a>`) backed by a
// native Go channel with atomic double-close protection and context cancellation.
type ChanVal struct {
	Ch       chan Value
	Capacity int
	Closed   atomic.Bool
}

// NewChanVal allocates a buffered (capacity > 0) or unbuffered (capacity <= 0) ChanVal.
func NewChanVal(capacity int) *ChanVal {
	if capacity < 0 {
		capacity = 0
	}
	return &ChanVal{
		Ch:       make(chan Value, capacity),
		Capacity: capacity,
	}
}

func (*ChanVal) isValue() {}

// Send sends v onto the channel, blocking until accepted, closed, or ctx cancelled.
func (c *ChanVal) Send(ctx context.Context, v Value) (err error) {
	if c.Closed.Load() {
		return ErrChanClosed
	}
	v = Deref(v)
	defer func() {
		if r := recover(); r != nil {
			if c.Closed.Load() {
				err = ErrChanClosed
				return
			}
			panic(r)
		}
	}()
	if ctx != nil {
		select {
		case c.Ch <- v:
			return nil
		case <-ctx.Done():
			return ErrExecutionCancelled
		}
	}
	c.Ch <- v
	return nil
}

// TrySend attempts a non-blocking send, returning true if sent and false if full or closed.
func (c *ChanVal) TrySend(v Value) (sent bool) {
	if c.Closed.Load() {
		return false
	}
	v = Deref(v)
	defer func() {
		if r := recover(); r != nil {
			if c.Closed.Load() {
				sent = false
				return
			}
			panic(r)
		}
	}()
	select {
	case c.Ch <- v:
		return true
	default:
		return false
	}
}

// Receive blocks until a value arrives, the channel closes and drains, or ctx is cancelled.
func (c *ChanVal) Receive(ctx context.Context) (Value, bool, error) {
	if ctx != nil {
		select {
		case v, ok := <-c.Ch:
			return v, ok, nil
		case <-ctx.Done():
			return nil, false, ErrExecutionCancelled
		}
	}
	v, ok := <-c.Ch
	return v, ok, nil
}

// TryReceive performs a non-blocking receive, returning (v, true) if a value was ready.
func (c *ChanVal) TryReceive() (Value, bool) {
	select {
	case v, ok := <-c.Ch:
		if !ok {
			return nil, false
		}
		return v, true
	default:
		return nil, false
	}
}

// Close closes the channel safely at most once, returning true if this call closed it.
func (c *ChanVal) Close() bool {
	if c.Closed.CompareAndSwap(false, true) {
		close(c.Ch)
		return true
	}
	return false
}

// IsClosed reports whether the channel has been closed.
func (c *ChanVal) IsClosed() bool {
	return c.Closed.Load()
}

// Len returns the number of elements currently queued in the channel buffer.
func (c *ChanVal) Len() int {
	return len(c.Ch)
}

func (c *ChanVal) String() string {
	if c.Closed.Load() {
		return fmt.Sprintf("<chan cap=%d closed>", c.Capacity)
	}
	return fmt.Sprintf("<chan cap=%d len=%d>", c.Capacity, len(c.Ch))
}

// ValuesEqual performs structural equality across FML Values.
func ValuesEqual(a, b Value) bool {
	a = Deref(a)
	b = Deref(b)
	switch va := a.(type) {
	case UnitVal:
		_, ok := b.(UnitVal)
		return ok
	case BoolVal:
		vb, ok := b.(BoolVal)
		return ok && va.V == vb.V
	case IntVal:
		vb, ok := b.(IntVal)
		return ok && va.V == vb.V
	case FloatVal:
		vb, ok := b.(FloatVal)
		return ok && va.V == vb.V
	case StringVal:
		vb, ok := b.(StringVal)
		return ok && va.V == vb.V
	case TupleVal:
		vb, ok := b.(TupleVal)
		if !ok || len(va.Elems) != len(vb.Elems) {
			return false
		}
		for i := range va.Elems {
			if !ValuesEqual(va.Elems[i], vb.Elems[i]) {
				return false
			}
		}
		return true
	case *ListVal:
		vb, ok := b.(*ListVal)
		if !ok {
			return false
		}
		ca, cb := va, vb
		for ca != nil && !ca.Empty && cb != nil && !cb.Empty {
			if !ValuesEqual(ca.Head, cb.Head) {
				return false
			}
			ca = ca.Tail
			cb = cb.Tail
		}
		return (ca == nil || ca.Empty) && (cb == nil || cb.Empty)
	case ADTVal:
		vb, ok := b.(ADTVal)
		if !ok || va.Tag != vb.Tag {
			return false
		}
		if va.Payload == nil && vb.Payload == nil {
			return true
		}
		if va.Payload == nil || vb.Payload == nil {
			return false
		}
		return ValuesEqual(va.Payload, vb.Payload)
	case *RecordVal:
		vb, ok := b.(*RecordVal)
		if !ok {
			return false
		}
		if va == vb {
			return true
		}
		snapA := va.SnapshotByName()
		snapB := vb.SnapshotByName()
		if len(snapA) != len(snapB) {
			return false
		}
		for k, fv := range snapA {
			other, exists := snapB[k]
			if !exists || !ValuesEqual(fv, other) {
				return false
			}
		}
		return true
	default:
		return a == b
	}
}

// CompareValues orders two FML values (-1 if a < b, 0 if a == b, +1 if a > b).
func CompareValues(a, b Value) int {
	a = Deref(a)
	b = Deref(b)
	switch va := a.(type) {
	case IntVal:
		if vb, ok := b.(IntVal); ok {
			if va.V < vb.V {
				return -1
			}
			if va.V > vb.V {
				return 1
			}
			return 0
		}
	case FloatVal:
		if vb, ok := b.(FloatVal); ok {
			if va.V < vb.V {
				return -1
			}
			if va.V > vb.V {
				return 1
			}
			return 0
		}
	case StringVal:
		if vb, ok := b.(StringVal); ok {
			return strings.Compare(va.V, vb.V)
		}
	case BoolVal:
		if vb, ok := b.(BoolVal); ok {
			if va.V == vb.V {
				return 0
			}
			if !va.V && vb.V {
				return -1
			}
			return 1
		}
	}
	if ValuesEqual(a, b) {
		return 0
	}
	return strings.Compare(a.String(), b.String())
}

// Deref unwraps a RefCell or DisposableVal to its underlying Value.
func Deref(v Value) Value {
	for {
		switch cell := v.(type) {
		case *RefCell:
			v = cell.Get()
		case *DisposableVal:
			v = cell.Inner
		default:
			return v
		}
	}
}

// RaisedException wraps a raised FML exception Value (ADTVal or StringVal) so
// `try...with` handlers can pattern-match on its constructor tag and payload.
type RaisedException struct {
	Val Value
}

func (e *RaisedException) Error() string {
	if e == nil || e.Val == nil {
		return "exception"
	}
	return fmt.Sprintf("exception: %s", e.Val.String())
}

// NewRaisedException constructs a RaisedException error from a runtime Value.
func NewRaisedException(v Value) error {
	return &RaisedException{Val: Deref(v)}
}

// ExtractExceptionValue unwraps a RaisedException or converts a recoverable Go
// error (such as an I/O or runtime failure) into a `Failure(msg)` ADTVal for
// `try...with` pattern matching.
func ExtractExceptionValue(strings *token.StringTable, err error) Value {
	if re, ok := err.(*RaisedException); ok && re != nil && re.Val != nil {
		if sv, isStr := re.Val.(StringVal); isStr {
			var tag token.StringID
			if strings != nil {
				tag = strings.InternString("Failure")
			}
			return ADTVal{
				Tag:     tag,
				TagName: "Failure",
				Payload: sv,
			}
		}
		return re.Val
	}
	msg := ""
	if err != nil {
		msg = err.Error()
	}
	var tag token.StringID
	if strings != nil {
		tag = strings.InternString("Failure")
	}
	return ADTVal{
		Tag:     tag,
		TagName: "Failure",
		Payload: StringVal{V: msg},
	}
}

// FormatInterpolatedValue formats an FML runtime Value using an optional
// interpolation format specifier (e.g., `0.00`, `F2`, `.2f`, `0000`, `D4`, `x`, `X`, `P2`, or Go `%...`).
func FormatInterpolatedValue(v Value, spec string) string {
	v = Deref(v)
	spec = strings.TrimSpace(spec)
	if spec == "" {
		return v.String()
	}

	asFloat := func() (float64, bool) {
		switch nv := v.(type) {
		case FloatVal:
			return nv.V, true
		case IntVal:
			return float64(nv.V), true
		default:
			return 0, false
		}
	}
	asInt := func() (int64, bool) {
		switch nv := v.(type) {
		case IntVal:
			return nv.V, true
		case FloatVal:
			return int64(nv.V), true
		default:
			return 0, false
		}
	}

	// Raw Go printf verb
	if spec[0] == '%' {
		switch nv := v.(type) {
		case IntVal:
			return fmt.Sprintf(spec, nv.V)
		case FloatVal:
			return fmt.Sprintf(spec, nv.V)
		case BoolVal:
			return fmt.Sprintf(spec, nv.V)
		case StringVal:
			return fmt.Sprintf(spec, nv.V)
		default:
			return fmt.Sprintf(spec, v.String())
		}
	}

	// Fixed decimal format: `0.0`, `0.00`, `0.000`, ...
	if strings.HasPrefix(spec, "0.") && len(spec) >= 3 {
		prec := len(spec) - 2
		if f, ok := asFloat(); ok {
			return fmt.Sprintf("%.*f", prec, f)
		}
	}

	// Zero-padded integer format: `00`, `0000`, ...
	if spec[0] == '0' {
		allZeros := true
		for i := 0; i < len(spec); i++ {
			if spec[i] != '0' {
				allZeros = false
				break
			}
		}
		if allZeros {
			if iv, ok := asInt(); ok {
				return fmt.Sprintf("%0*d", len(spec), iv)
			}
		}
	}

	// Precision float format: `.2f`, `.3F`
	if len(spec) >= 3 && spec[0] == '.' && (spec[len(spec)-1] == 'f' || spec[len(spec)-1] == 'F') {
		if prec, err := strconv.Atoi(spec[1 : len(spec)-1]); err == nil {
			if f, ok := asFloat(); ok {
				return fmt.Sprintf("%.*f", prec, f)
			}
		}
	}

	// Standard .NET / F# single-letter specifiers
	lead := spec[0]
	prec := 2
	hasPrec := false
	if len(spec) > 1 {
		if p, err := strconv.Atoi(spec[1:]); err == nil {
			prec = p
			hasPrec = true
		}
	}
	switch lead {
	case 'f', 'F', 'n', 'N':
		if f, ok := asFloat(); ok {
			return fmt.Sprintf("%.*f", prec, f)
		}
	case 'p', 'P':
		if f, ok := asFloat(); ok {
			return fmt.Sprintf("%.*f%%", prec, f*100.0)
		}
	case 'd', 'D':
		if iv, ok := asInt(); ok {
			if hasPrec {
				return fmt.Sprintf("%0*d", prec, iv)
			}
			return fmt.Sprintf("%d", iv)
		}
	case 'x':
		if iv, ok := asInt(); ok {
			if hasPrec {
				return fmt.Sprintf("%0*x", prec, iv)
			}
			return fmt.Sprintf("%x", iv)
		}
	case 'X':
		if iv, ok := asInt(); ok {
			if hasPrec {
				return fmt.Sprintf("%0*X", prec, iv)
			}
			return fmt.Sprintf("%X", iv)
		}
	}

	return v.String()
}
