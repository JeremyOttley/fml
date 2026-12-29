// Package runtime implements the closed-interface Value representation and
// tail-call-optimized IR execution engine for FML.
// An unexported `isValue()` marker method closes the interface so Go type
// switches dispatch over a fixed set of value types.
package runtime

import (
	"bytes"
	"cmp"
	"context"
	"encoding/hex"
	"errors"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"unicode/utf8"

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

func (IntVal) isValue()         {}
func (i IntVal) String() string { return strconv.FormatInt(i.V, 10) }

// FloatVal represents a 64-bit IEEE-754 floating-point value.
type FloatVal struct{ V float64 }

func (FloatVal) isValue()         {}
func (f FloatVal) String() string { return strconv.FormatFloat(f.V, 'g', -1, 64) }

// StringVal represents an immutable UTF-8 string value.
type StringVal struct{ V string }

func (StringVal) isValue()         {}
func (s StringVal) String() string { return s.V }

// BytesVal represents an immutable byte buffer (`Bytes`) with structural equality and ordering.
type BytesVal struct{ Data []byte }

// NewBytesVal clones src into an immutable BytesVal (cap == len).
func NewBytesVal(src []byte) *BytesVal {
	if len(src) == 0 {
		return EmptyBytes
	}
	cp := make([]byte, len(src))
	copy(cp, src)
	return &BytesVal{Data: cp}
}

// EmptyBytes is the canonical zero-length BytesVal.
var EmptyBytes = &BytesVal{}

func (*BytesVal) isValue() {}
func (b *BytesVal) String() string {
	return "bytes(" + hex.EncodeToString(b.Data) + ")"
}

// TupleVal represents a heterogeneous tuple `(v1, v2, ...)`.
type TupleVal struct{ Elems []Value }

func (TupleVal) isValue() {}
func (t TupleVal) String() string {
	var sb strings.Builder
	sb.Grow(len(t.Elems)*6 + 2)
	appendTupleString(&sb, t)
	return sb.String()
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
	var sb strings.Builder
	sb.Grow(32)
	appendListString(&sb, l)
	return sb.String()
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
	if len(elems) == 0 {
		return "[||]"
	}
	var sb strings.Builder
	sb.Grow(len(elems)*6 + 4)
	sb.WriteString("[|")
	for i, e := range elems {
		if i > 0 {
			sb.WriteString("; ")
		}
		appendValueString(&sb, e)
	}
	sb.WriteString("|]")
	return sb.String()
}

// RecordField stores a single field slot inside a compact RecordVal.
type RecordField struct {
	ID   token.StringID
	Name string
	Val  Value
}

// RecordVal represents a structural record or module namespace table.
// Records with <= 4 fields store slots inline with zero secondary allocations.
// Immutable records bypass sync.RWMutex locking completely (Immutable is set
// before the pointer is published, guaranteeing happens-before safety).
type RecordVal struct {
	mu        sync.RWMutex
	Immutable bool
	Fields    []RecordField
	fieldIdx  map[token.StringID]int // optional immutable O(1) index for wide records (> 8 fields)
	inline    [4]RecordField
}

// BuildFieldIndex builds an immutable StringID -> field slot index for wide
// records prior to publication so GetFieldByID/GetField/SetField run in O(1).
func (r *RecordVal) BuildFieldIndex() {
	if len(r.Fields) <= 8 {
		return
	}
	idx := make(map[token.StringID]int, len(r.Fields))
	for i := range r.Fields {
		if r.Fields[i].ID != token.NoString {
			idx[r.Fields[i].ID] = i
		}
	}
	r.fieldIdx = idx
}

// NewRecordVal constructs a compact RecordVal with inline storage for <= 4 fields.
func NewRecordVal(capHint int, immutable bool) *RecordVal {
	r := &RecordVal{Immutable: immutable}
	if capHint <= len(r.inline) {
		r.Fields = r.inline[:0]
	} else {
		r.Fields = make([]RecordField, 0, capHint)
	}
	return r
}

func (*RecordVal) isValue() {}

// PutFieldInit sets or appends a field during record construction prior to publication.
func (r *RecordVal) PutFieldInit(fID token.StringID, fName string, v Value) {
	for i := range r.Fields {
		if (fID != token.NoString && r.Fields[i].ID == fID) || (fName != "" && r.Fields[i].Name == fName) {
			r.Fields[i].Val = v
			if r.Fields[i].ID == token.NoString {
				r.Fields[i].ID = fID
			}
			if r.Fields[i].Name == "" {
				r.Fields[i].Name = fName
			}
			return
		}
	}
	r.Fields = append(r.Fields, RecordField{ID: fID, Name: fName, Val: v})
}

// CopyFieldsFrom copies all fields from base into r during record-update construction.
// Returns false if base is mutable (so caller can keep r.Immutable = false).
func (r *RecordVal) CopyFieldsFrom(base *RecordVal) bool {
	if base == nil {
		return true
	}
	if base.Immutable {
		if len(r.Fields) == 0 && len(base.Fields) <= len(r.inline) {
			n := copy(r.inline[:], base.Fields)
			r.Fields = r.inline[:n]
		} else {
			r.Fields = append(r.Fields, base.Fields...)
		}
		return true
	}
	base.mu.RLock()
	if len(r.Fields) == 0 && len(base.Fields) <= len(r.inline) {
		n := copy(r.inline[:], base.Fields)
		r.Fields = r.inline[:n]
	} else {
		r.Fields = append(r.Fields, base.Fields...)
	}
	base.mu.RUnlock()
	return false
}

// GetFieldByID retrieves a record field by StringID without allocating a field name.
// Lock-free when r.Immutable is true.
func (r *RecordVal) GetFieldByID(fID token.StringID) (Value, bool) {
	if fID == token.NoString {
		return nil, false
	}
	if !r.Immutable {
		r.mu.RLock()
		defer r.mu.RUnlock()
	}
	if r.fieldIdx != nil {
		if idx, ok := r.fieldIdx[fID]; ok && idx < len(r.Fields) {
			return r.Fields[idx].Val, true
		}
		return nil, false
	}
	for i := range r.Fields {
		if r.Fields[i].ID == fID {
			return r.Fields[i].Val, true
		}
	}
	return nil, false
}

// GetField retrieves a record field by StringID or name.
// Lock-free when r.Immutable is true.
func (r *RecordVal) GetField(fID token.StringID, fName string) (Value, bool) {
	if !r.Immutable {
		r.mu.RLock()
		defer r.mu.RUnlock()
	}
	if fID != token.NoString {
		if r.fieldIdx != nil {
			if idx, ok := r.fieldIdx[fID]; ok && idx < len(r.Fields) {
				return r.Fields[idx].Val, true
			}
		} else {
			for i := range r.Fields {
				if r.Fields[i].ID == fID {
					return r.Fields[i].Val, true
				}
			}
		}
	}
	if fName != "" {
		for i := range r.Fields {
			if r.Fields[i].Name == fName {
				return r.Fields[i].Val, true
			}
		}
	}
	return nil, false
}

// SetField updates an existing record field under a write lock.
// Returns false if the record is immutable or the field does not exist.
func (r *RecordVal) SetField(fID token.StringID, fName string, v Value) bool {
	if r.Immutable {
		return false
	}
	v = Deref(v)
	r.mu.Lock()
	defer r.mu.Unlock()
	if fID != token.NoString && r.fieldIdx != nil {
		if idx, ok := r.fieldIdx[fID]; ok && idx < len(r.Fields) {
			r.Fields[idx].Val = v
			if r.Fields[idx].Name == "" {
				r.Fields[idx].Name = fName
			}
			return true
		}
	}
	for i := range r.Fields {
		if (fID != token.NoString && r.Fields[i].ID == fID) || (fName != "" && r.Fields[i].Name == fName) {
			r.Fields[i].Val = v
			if r.Fields[i].ID == token.NoString {
				r.Fields[i].ID = fID
			}
			if r.Fields[i].Name == "" {
				r.Fields[i].Name = fName
			}
			return true
		}
	}
	return false
}

// SnapshotByName returns a map copy of r's fields keyed by field name.
func (r *RecordVal) SnapshotByName() map[string]Value {
	if !r.Immutable {
		r.mu.RLock()
		defer r.mu.RUnlock()
	}
	snap := make(map[string]Value, len(r.Fields))
	for i := range r.Fields {
		snap[r.Fields[i].Name] = r.Fields[i].Val
	}
	return snap
}

func (r *RecordVal) snapshotFields(buf *[8]RecordField) []RecordField {
	if r.Immutable {
		return r.Fields
	}
	r.mu.RLock()
	var fields []RecordField
	if len(r.Fields) <= len(buf) {
		n := copy(buf[:], r.Fields)
		fields = buf[:n]
	} else {
		fields = make([]RecordField, len(r.Fields))
		copy(fields, r.Fields)
	}
	r.mu.RUnlock()
	return fields
}

func (r *RecordVal) String() string {
	var stackBuf [8]RecordField
	fields := r.snapshotFields(&stackBuf)
	if len(fields) == 0 {
		return "{}"
	}
	var sb strings.Builder
	sb.WriteString("{ ")
	for i := range fields {
		if i > 0 {
			sb.WriteString("; ")
		}
		sb.WriteString(fields[i].Name)
		sb.WriteString(" = ")
		sb.WriteString(fields[i].Val.String())
	}
	sb.WriteString(" }")
	return sb.String()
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
	var sb strings.Builder
	sb.Grow(len(a.TagName) + 16)
	sb.WriteString(a.TagName)
	sb.WriteByte('(')
	appendValueString(&sb, a.Payload)
	sb.WriteByte(')')
	return sb.String()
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

// EnvBinding stores a single (symbol, value) pair in a flat lexical frame or
// immutable closure capture slice.
type EnvBinding struct {
	Sym token.StringID
	Val Value
}

// Env is a goroutine-local flat lexical frame with inline storage for up to 4
// local bindings and zero-copy sharing of an immutable closure Captures slice.
// When a closure captures bindings from this frame, Escaped is marked true so
// in-place TCO reuse allocates a fresh frame instead of overwriting live state.
type Env struct {
	Captures []EnvBinding
	Inline   [4]EnvBinding
	N        int
	Extra    []EnvBinding
	Escaped  bool
}

// Get looks up sym in local bindings first (Inline/Extra), then Captures.
func (e *Env) Get(sym token.StringID) (Value, bool) {
	if e == nil || sym == token.NoString {
		return nil, false
	}
	for i := len(e.Extra) - 1; i >= 0; i-- {
		if e.Extra[i].Sym == sym {
			if e.Extra[i].Val == nil {
				continue
			}
			return e.Extra[i].Val, true
		}
	}
	for i := e.N - 1; i >= 0; i-- {
		if e.Inline[i].Sym == sym {
			if e.Inline[i].Val == nil {
				continue
			}
			return e.Inline[i].Val, true
		}
	}
	for i := len(e.Captures) - 1; i >= 0; i-- {
		if e.Captures[i].Sym == sym {
			if e.Captures[i].Val == nil {
				continue
			}
			return e.Captures[i].Val, true
		}
	}
	return nil, false
}

// Bind sets sym to val in the local frame, updating an existing local slot in place
// (never mutating the shared immutable Captures slice).
func (e *Env) Bind(sym token.StringID, val Value) {
	if sym == token.NoString {
		return
	}
	for i := 0; i < e.N; i++ {
		if e.Inline[i].Sym == sym {
			e.Inline[i].Val = val
			return
		}
	}
	for i := range e.Extra {
		if e.Extra[i].Sym == sym {
			e.Extra[i].Val = val
			return
		}
	}
	if e.N < len(e.Inline) {
		e.Inline[e.N] = EnvBinding{Sym: sym, Val: val}
		e.N++
		return
	}
	e.Extra = append(e.Extra, EnvBinding{Sym: sym, Val: val})
}

// Clone returns a shallow copy of e sharing the immutable Captures slice.
func (e *Env) Clone() *Env {
	if e == nil {
		return &Env{}
	}
	c := &Env{
		Captures: e.Captures,
		Inline:   e.Inline,
		N:        e.N,
	}
	if len(e.Extra) > 0 {
		c.Extra = make([]EnvBinding, len(e.Extra))
		copy(c.Extra, e.Extra)
	}
	return c
}

// SnapshotAll flattens all bindings visible in e (Captures + Inline + Extra)
// into a fresh immutable slice for unclosed closures.
func (e *Env) SnapshotAll() []EnvBinding {
	if e == nil {
		return nil
	}
	total := len(e.Captures) + e.N + len(e.Extra)
	if total == 0 {
		return nil
	}
	out := make([]EnvBinding, 0, total)
	appendOrUpdate := func(b EnvBinding) {
		if b.Sym == token.NoString {
			return
		}
		for i := range out {
			if out[i].Sym == b.Sym {
				out[i].Val = b.Val
				return
			}
		}
		out = append(out, b)
	}
	for _, b := range e.Captures {
		appendOrUpdate(b)
	}
	for i := 0; i < e.N; i++ {
		appendOrUpdate(e.Inline[i])
	}
	for _, b := range e.Extra {
		appendOrUpdate(b)
	}
	return out
}

// CommitToGlobals writes all top-level local bindings in e into globals.
func (e *Env) CommitToGlobals(globals map[token.StringID]Value) {
	if e == nil {
		return
	}
	for i := 0; i < e.N; i++ {
		if e.Inline[i].Sym != token.NoString && e.Inline[i].Val != nil {
			globals[e.Inline[i].Sym] = e.Inline[i].Val
		}
	}
	for _, b := range e.Extra {
		if b.Sym != token.NoString && b.Val != nil {
			globals[b.Sym] = b.Val
		}
	}
}

// WireMutualRec resolves forward mutual `let rec ... and ...` bindings in the
// current local frame without mutating unrelated earlier closed closures.
func (e *Env) WireMutualRec(sym token.StringID, clos *ClosureVal) {
	if e == nil || clos == nil || sym == token.NoString {
		return
	}
	wirePrev := func(prevSym token.StringID, prevVal Value) {
		prevClos, ok := prevVal.(*ClosureVal)
		if !ok || prevClos == clos || prevClos.SelfSym == token.NoString {
			return
		}
		// Fill pending forward-capture slot if prevClos captured sym before sym was bound.
		filled := false
		for i := range prevClos.Captures {
			if prevClos.Captures[i].Sym == sym {
				if prevClos.Captures[i].Val == nil {
					prevClos.Captures[i].Val = clos
				}
				filled = true
				break
			}
		}
		if !filled && !prevClos.Closed {
			prevClos.BindCapture(sym, clos)
		}
		if !clos.Closed {
			clos.BindCapture(prevSym, prevClos)
		} else {
			// Also resolve if clos itself had a pending nil slot for prevSym.
			for i := range clos.Captures {
				if clos.Captures[i].Sym == prevSym && clos.Captures[i].Val == nil {
					clos.Captures[i].Val = prevClos
					break
				}
			}
		}
	}
	for i := 0; i < e.N; i++ {
		wirePrev(e.Inline[i].Sym, e.Inline[i].Val)
	}
	for _, b := range e.Extra {
		wirePrev(b.Sym, b.Val)
	}
}

// ClosureVal represents a first-class function closure with its immutable captured slice.
type ClosureVal struct {
	Param    token.StringID
	Body     ir.InstrID
	Captures []EnvBinding
	SelfSym  token.StringID
	Closed   bool
	Proto    *BCProto
}

// BindCapture sets or appends a capture binding on c prior to publication.
func (c *ClosureVal) BindCapture(sym token.StringID, val Value) {
	if sym == token.NoString {
		return
	}
	for i := range c.Captures {
		if c.Captures[i].Sym == sym {
			c.Captures[i].Val = val
			return
		}
	}
	c.Captures = append(c.Captures, EnvBinding{Sym: sym, Val: val})
}

func (*ClosureVal) isValue()         {}
func (c *ClosureVal) String() string { return "<fn>" }

// BuiltinVal represents a curried native Go standard library function exposed to FML.
type BuiltinVal struct {
	Name  string
	Arity int
	Args  []Value
	Fn    func(vm *VM, args []Value) (Value, error)
}

func (*BuiltinVal) isValue()         {}
func (b *BuiltinVal) String() string { return fmt.Sprintf("<builtin:%s>", b.Name) }

// DisposableVal wraps a resource that implements deterministic `use` cleanup.
type DisposableVal struct {
	Inner     Value
	Disposed  bool
	OnDispose func()
}

func (*DisposableVal) isValue()         {}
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
	Format  func(any) string
}

func (*NativeVal) isValue() {}
func (n *NativeVal) String() string {
	if n.Format != nil {
		return n.Format(n.Payload)
	}
	return fmt.Sprintf("<%s>", n.Kind)
}

// DictEntry stores a single (key, value) pair in a DictVal.
type DictEntry struct {
	Key Value
	Val Value
}

// DictVal represents an O(1) amortized, thread-safe mutable hash dictionary (`Dict<'k, 'v>`).
// IntVal and StringVal keys dispatch directly to lazily-initialized typed Go maps
// (`intData` / `strData`) without interface boxing or interhash/interequal overhead.
// Other scalar keys (BoolVal, FloatVal, UnitVal) use Data, and compound keys
// (TupleVal, *ListVal, ADTVal, *RecordVal) use structural FNV-1a bucketing.
type DictVal struct {
	Lock     sync.RWMutex
	Data     map[any]Value
	intData  map[int64]Value
	strData  map[string]Value
	fallback map[uint64][]DictEntry
	fbCount  int
	initCap  int
}

// NewDictVal allocates a DictVal with an optional initial capacity hint.
func NewDictVal(capacity int) *DictVal {
	if capacity < 0 {
		capacity = 0
	}
	return &DictVal{
		initCap: capacity,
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

// nanKey is a canonical map key sentinel used inside DictVal.Data so NaN float
// keys match, update, and delete cleanly without leaking duplicate map entries.
type nanKey struct{}

func normalizeDictKey(v Value) any {
	if fv, ok := v.(FloatVal); ok {
		if math.IsNaN(fv.V) {
			return nanKey{}
		}
		if fv.V == 0 {
			return FloatVal{V: 0}
		}
	}
	return v
}

func denormalizeDictKey(k any) (Value, bool) {
	if _, isNaN := k.(nanKey); isNaN {
		return FloatVal{V: math.NaN()}, true
	}
	kv, ok := k.(Value)
	return kv, ok
}

func dictKeysEqual(a, b Value) bool {
	a = Deref(a)
	b = Deref(b)
	switch va := a.(type) {
	case FloatVal:
		vb, ok := b.(FloatVal)
		if !ok {
			return false
		}
		if math.IsNaN(va.V) && math.IsNaN(vb.V) {
			return true
		}
		return va.V == vb.V
	case TupleVal:
		vb, ok := b.(TupleVal)
		if !ok || len(va.Elems) != len(vb.Elems) {
			return false
		}
		for i := range va.Elems {
			if !dictKeysEqual(va.Elems[i], vb.Elems[i]) {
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
			if !dictKeysEqual(ca.Head, cb.Head) {
				return false
			}
			ca = ca.Tail
			cb = cb.Tail
		}
		return (ca == nil || ca.Empty) && (cb == nil || cb.Empty)
	case *ArrayVal:
		vb, ok := b.(*ArrayVal)
		if !ok || len(va.Elems) != len(vb.Elems) {
			return false
		}
		for i := range va.Elems {
			if !dictKeysEqual(va.Elems[i], vb.Elems[i]) {
				return false
			}
		}
		return true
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
		return dictKeysEqual(va.Payload, vb.Payload)
	case *RecordVal:
		vb, ok := b.(*RecordVal)
		if !ok {
			return false
		}
		if va == vb {
			return true
		}
		var bufA, bufB [8]RecordField
		fieldsA := va.snapshotFields(&bufA)
		fieldsB := vb.snapshotFields(&bufB)
		if len(fieldsA) != len(fieldsB) {
			return false
		}
		for i := range fieldsA {
			fa := &fieldsA[i]
			if recordFieldKeyMatch(fa, &fieldsB[i]) {
				if !dictKeysEqual(fa.Val, fieldsB[i].Val) {
					return false
				}
				continue
			}
			matched := false
			for j := range fieldsB {
				if j == i {
					continue
				}
				fb := &fieldsB[j]
				if recordFieldKeyMatch(fa, fb) {
					if !dictKeysEqual(fa.Val, fb.Val) {
						return false
					}
					matched = true
					break
				}
			}
			if !matched {
				return false
			}
		}
		return true
	default:
		return ValuesEqual(a, b)
	}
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
		if math.IsNaN(f) {
			return fnvMix(fnvMix(h, 5), 0x7ff8000000000001)
		}
		if f == 0 {
			f = 0 // normalize -0.0 to +0.0
		}
		return fnvMix(fnvMix(h, 5), math.Float64bits(f))
	case StringVal:
		return fnvHashString(fnvMix(h, 6), tv.V)
	case *BytesVal:
		h = fnvMix(h, 19)
		for _, by := range tv.Data {
			h ^= uint64(by)
			h *= 1099511628211
		}
		return h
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
		var stackBuf [8]RecordField
		fields := tv.snapshotFields(&stackBuf)
		h = fnvMix(fnvMix(h, 10), uint64(len(fields)))
		var xorAcc uint64
		for i := range fields {
			fh := fnvHashString(fnvOffset, fields[i].Name)
			fh = fnvMix(fh, hashValue(fields[i].Val))
			xorAcc ^= fh
		}
		return fnvMix(h, xorAcc)
	case *ArrayVal:
		h = fnvMix(h, 12)
		h = fnvMix(h, uint64(len(tv.Elems)))
		for _, e := range tv.Elems {
			h = fnvMix(h, hashValue(e))
		}
		return h
	default:
		return fnvHashString(fnvMix(h, 11), fmt.Sprintf("%p", v))
	}
}

// Set inserts or updates key k with value v under a write lock.
func (d *DictVal) Set(k, v Value) {
	k = Deref(k)
	v = Deref(v)
	switch kv := k.(type) {
	case IntVal:
		d.Lock.Lock()
		if d.intData == nil {
			d.intData = make(map[int64]Value, d.initCap)
		}
		d.intData[kv.V] = v
		d.Lock.Unlock()
		return
	case StringVal:
		d.Lock.Lock()
		if d.strData == nil {
			d.strData = make(map[string]Value, d.initCap)
		}
		d.strData[kv.V] = v
		d.Lock.Unlock()
		return
	case BoolVal, FloatVal, UnitVal:
		nk := normalizeDictKey(k)
		d.Lock.Lock()
		if d.Data == nil {
			d.Data = make(map[any]Value, d.initCap)
		}
		d.Data[nk] = v
		d.Lock.Unlock()
		return
	}
	// Compute structural hash before acquiring write lock to minimize contention.
	h := hashValue(k)
	d.Lock.Lock()
	if d.fallback == nil {
		d.fallback = make(map[uint64][]DictEntry)
	}
	bucket := d.fallback[h]
	for i := range bucket {
		if dictKeysEqual(bucket[i].Key, k) {
			bucket[i].Val = v
			d.Lock.Unlock()
			return
		}
	}
	d.fallback[h] = append(bucket, DictEntry{Key: k, Val: v})
	d.fbCount++
	d.Lock.Unlock()
}

// Get finds key k under a read lock.
func (d *DictVal) Get(k Value) (Value, bool) {
	k = Deref(k)
	switch kv := k.(type) {
	case IntVal:
		d.Lock.RLock()
		v, ok := d.intData[kv.V]
		d.Lock.RUnlock()
		return v, ok
	case StringVal:
		d.Lock.RLock()
		v, ok := d.strData[kv.V]
		d.Lock.RUnlock()
		return v, ok
	case BoolVal, FloatVal, UnitVal:
		nk := normalizeDictKey(k)
		d.Lock.RLock()
		v, ok := d.Data[nk]
		d.Lock.RUnlock()
		return v, ok
	}
	h := hashValue(k)
	d.Lock.RLock()
	if d.fallback == nil {
		d.Lock.RUnlock()
		return nil, false
	}
	for _, entry := range d.fallback[h] {
		if dictKeysEqual(entry.Key, k) {
			val := entry.Val
			d.Lock.RUnlock()
			return val, true
		}
	}
	d.Lock.RUnlock()
	return nil, false
}

// Remove deletes key k under a write lock, returning true if the key was present.
func (d *DictVal) Remove(k Value) bool {
	k = Deref(k)
	switch kv := k.(type) {
	case IntVal:
		d.Lock.Lock()
		if _, ok := d.intData[kv.V]; !ok {
			d.Lock.Unlock()
			return false
		}
		delete(d.intData, kv.V)
		d.Lock.Unlock()
		return true
	case StringVal:
		d.Lock.Lock()
		if _, ok := d.strData[kv.V]; !ok {
			d.Lock.Unlock()
			return false
		}
		delete(d.strData, kv.V)
		d.Lock.Unlock()
		return true
	case BoolVal, FloatVal, UnitVal:
		nk := normalizeDictKey(k)
		d.Lock.Lock()
		if _, ok := d.Data[nk]; !ok {
			d.Lock.Unlock()
			return false
		}
		delete(d.Data, nk)
		d.Lock.Unlock()
		return true
	}
	h := hashValue(k)
	d.Lock.Lock()
	if d.fallback == nil {
		d.Lock.Unlock()
		return false
	}
	bucket := d.fallback[h]
	for i := range bucket {
		if dictKeysEqual(bucket[i].Key, k) {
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
			d.Lock.Unlock()
			return true
		}
	}
	d.Lock.Unlock()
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
	n := len(d.intData) + len(d.strData) + len(d.Data) + d.fbCount
	d.Lock.RUnlock()
	return n
}

// Clear removes all entries from the dictionary.
func (d *DictVal) Clear() {
	d.Lock.Lock()
	clear(d.intData)
	clear(d.strData)
	clear(d.Data)
	clear(d.fallback)
	d.fbCount = 0
	d.Lock.Unlock()
}

// Entries returns a race-free snapshot of all (key, value) pairs.
func (d *DictVal) Entries() []DictEntry {
	d.Lock.RLock()
	out := make([]DictEntry, 0, len(d.intData)+len(d.strData)+len(d.Data)+d.fbCount)
	for k, v := range d.intData {
		out = append(out, DictEntry{Key: IntVal{V: k}, Val: v})
	}
	for k, v := range d.strData {
		out = append(out, DictEntry{Key: StringVal{V: k}, Val: v})
	}
	for k, v := range d.Data {
		if kv, ok := denormalizeDictKey(k); ok {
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
	out := make([]Value, 0, len(d.intData)+len(d.strData)+len(d.Data)+d.fbCount)
	for k := range d.intData {
		out = append(out, IntVal{V: k})
	}
	for k := range d.strData {
		out = append(out, StringVal{V: k})
	}
	for k := range d.Data {
		if kv, ok := denormalizeDictKey(k); ok {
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
	out := make([]Value, 0, len(d.intData)+len(d.strData)+len(d.Data)+d.fbCount)
	for _, v := range d.intData {
		out = append(out, v)
	}
	for _, v := range d.strData {
		out = append(out, v)
	}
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
	Lock         sync.Mutex
	Builder      strings.Builder
	runeCount    int
	countedBytes int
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

// Append appends s to the builder without eager UTF-8 rune scanning.
func (sb *StringBuilderVal) Append(s string) {
	sb.Lock.Lock()
	sb.Builder.WriteString(s)
	sb.Lock.Unlock()
}

// AppendLine appends s followed by a newline without eager UTF-8 rune scanning.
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
	sb.runeCount = 0
	sb.countedBytes = 0
	sb.Lock.Unlock()
}

// Len returns the current accumulated byte length.
func (sb *StringBuilderVal) Len() int {
	sb.Lock.Lock()
	n := sb.Builder.Len()
	sb.Lock.Unlock()
	return n
}

// RuneLen returns the current accumulated UTF-8 rune count, scanning only
// uncounted tail bytes since the last RuneLen call (amortized O(1)).
func (sb *StringBuilderVal) RuneLen() int {
	sb.Lock.Lock()
	curLen := sb.Builder.Len()
	if sb.countedBytes < curLen {
		sb.runeCount += utf8.RuneCountInString(sb.Builder.String()[sb.countedBytes:])
		sb.countedBytes = curLen
	}
	n := sb.runeCount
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

// LazyVal represents a thread-safe, single-evaluation deferred computation (`'a lazy` / `Lazy<'a>`).
// Concurrent callers forcing the same LazyVal synchronize via waitCh so the thunk executes
// at most once; re-entrant self-forcing on the same VM returns a deterministic cycle error.
type LazyVal struct {
	mu     sync.Mutex
	done   bool
	val    Value
	thunk  Value
	evalVM *VM
	waitCh chan struct{}
}

// NewLazyVal wraps a `unit -> 'a` thunk in an unevaluated LazyVal.
func NewLazyVal(thunk Value) *LazyVal {
	return &LazyVal{thunk: Deref(thunk)}
}

// NewLazyEvaluated wraps an already-computed value in a realized LazyVal.
func NewLazyEvaluated(v Value) *LazyVal {
	return &LazyVal{done: true, val: Deref(v)}
}

func (*LazyVal) isValue() {}

// IsValueCreated reports whether the lazy value has already been evaluated.
func (l *LazyVal) IsValueCreated() bool {
	l.mu.Lock()
	done := l.done
	l.mu.Unlock()
	return done
}

// Force evaluates the lazy thunk at most once (memoizing the result) and returns the value.
func (l *LazyVal) Force(vm *VM) (Value, error) {
	for {
		l.mu.Lock()
		if l.done {
			v := l.val
			l.mu.Unlock()
			return v, nil
		}
		if l.evalVM != nil {
			if l.evalVM == vm {
				l.mu.Unlock()
				return nil, fmt.Errorf("Lazy.force: recursive lazy evaluation cycle detected")
			}
			ch := l.waitCh
			l.mu.Unlock()
			<-ch
			continue
		}
		fn := l.thunk
		ch := make(chan struct{})
		l.evalVM = vm
		l.waitCh = ch
		l.mu.Unlock()

		res, err := vm.Apply(fn, Unit)

		l.mu.Lock()
		if err == nil {
			l.val = Deref(res)
			l.done = true
			l.thunk = nil
		}
		l.evalVM = nil
		l.waitCh = nil
		close(ch)
		val := l.val
		l.mu.Unlock()

		if err != nil {
			return nil, err
		}
		return val, nil
	}
}

func (l *LazyVal) String() string {
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.done {
		return fmt.Sprintf("lazy(%s)", l.val.String())
	}
	return "<lazy>"
}

// ChanVal represents a first-class typed CSP channel (`Chan<'a>`) backed by a
// native Go channel with atomic double-close protection and context cancellation.
type ChanVal struct {
	Ch       chan Value
	Capacity int
	Closed   atomic.Bool

	closeMu  sync.RWMutex
	closedCh chan struct{}
}

// NewChanVal allocates a buffered (capacity > 0) or unbuffered (capacity <= 0) ChanVal.
func NewChanVal(capacity int) *ChanVal {
	if capacity < 0 {
		capacity = 0
	}
	return &ChanVal{
		Ch:       make(chan Value, capacity),
		Capacity: capacity,
		closedCh: make(chan struct{}),
	}
}

func (*ChanVal) isValue() {}

// BeginSend acquires a shared send guard preventing Close from closing c.Ch while
// a send or reflect.Select send case is active. If the channel is already closed,
// BeginSend releases the guard and returns (nil, false). Callers that receive
// ok == true must call EndSend when done and select on the returned closedCh so
// a concurrent Close can wake them promptly.
func (c *ChanVal) BeginSend() (<-chan struct{}, bool) {
	c.closeMu.RLock()
	if c.Closed.Load() {
		c.closeMu.RUnlock()
		return nil, false
	}
	return c.closedCh, true
}

// EndSend releases a send guard acquired via BeginSend.
func (c *ChanVal) EndSend() {
	c.closeMu.RUnlock()
}

// Send sends v onto the channel, blocking until accepted, closed, or ctx cancelled.
func (c *ChanVal) Send(ctx context.Context, v Value) error {
	closedCh, ok := c.BeginSend()
	if !ok {
		return ErrChanClosed
	}
	defer c.EndSend()
	v = Deref(v)
	if ctx != nil {
		select {
		case c.Ch <- v:
			return nil
		case <-closedCh:
			return ErrChanClosed
		case <-ctx.Done():
			return ErrExecutionCancelled
		}
	}
	select {
	case c.Ch <- v:
		return nil
	case <-closedCh:
		return ErrChanClosed
	}
}

// TrySend attempts a non-blocking send, returning true if sent and false if full or closed.
func (c *ChanVal) TrySend(v Value) bool {
	if _, ok := c.BeginSend(); !ok {
		return false
	}
	defer c.EndSend()
	v = Deref(v)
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

// TryReceive tries a non-blocking receive and returns (v, true) if a value is ready.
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
		if c.closedCh != nil {
			close(c.closedCh)
		}
		c.closeMu.Lock()
		close(c.Ch)
		c.closeMu.Unlock()
		return true
	}
	return false
}

// IsClosed reports whether the channel is closed.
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

// ValuesEqual checks structural equality between two FML Values.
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
	case *BytesVal:
		vb, ok := b.(*BytesVal)
		return ok && bytes.Equal(va.Data, vb.Data)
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
	case *ArrayVal:
		vb, ok := b.(*ArrayVal)
		if !ok {
			return false
		}
		if va == vb {
			return true
		}
		if len(va.Elems) != len(vb.Elems) {
			return false
		}
		for i := range va.Elems {
			if !ValuesEqual(va.Elems[i], vb.Elems[i]) {
				return false
			}
		}
		return true
	case *RecordVal:
		vb, ok := b.(*RecordVal)
		if !ok {
			return false
		}
		if va == vb {
			return true
		}
		var bufA, bufB [8]RecordField
		fieldsA := va.snapshotFields(&bufA)
		fieldsB := vb.snapshotFields(&bufB)
		if len(fieldsA) != len(fieldsB) {
			return false
		}
		for i := range fieldsA {
			fa := &fieldsA[i]
			if recordFieldKeyMatch(fa, &fieldsB[i]) {
				if !ValuesEqual(fa.Val, fieldsB[i].Val) {
					return false
				}
				continue
			}
			matched := false
			for j := range fieldsB {
				if j == i {
					continue
				}
				fb := &fieldsB[j]
				if recordFieldKeyMatch(fa, fb) {
					if !ValuesEqual(fa.Val, fb.Val) {
						return false
					}
					matched = true
					break
				}
			}
			if !matched {
				return false
			}
		}
		return true
	default:
		return a == b
	}
}

// CompareValuesOrdered structurally compares two FML values, returning
// (cmp, true) where cmp is -1, 0, or +1 when ordered, or (0, false) when
// unordered under IEEE-754 semantics (e.g. either side contains NaN).
func CompareValuesOrdered(a, b Value) (int, bool) {
	return compareValuesImpl(a, b, false)
}

// CompareValues structurally orders two FML values (-1 if a < b, 0 if a == b,
// +1 if a > b) using a deterministic total order (NaN < non-NaN) suitable for
// sorting and ordered collections.
func CompareValues(a, b Value) int {
	c, _ := compareValuesImpl(a, b, true)
	return c
}

// ValuesLt reports whether a < b under structural ordering with IEEE-754 NaN semantics.
func ValuesLt(a, b Value) bool {
	c, ok := CompareValuesOrdered(a, b)
	return ok && c < 0
}

// ValuesLe reports whether a <= b under structural ordering with IEEE-754 NaN semantics.
func ValuesLe(a, b Value) bool {
	c, ok := CompareValuesOrdered(a, b)
	return ok && c <= 0
}

// ValuesGt reports whether a > b under structural ordering with IEEE-754 NaN semantics.
func ValuesGt(a, b Value) bool {
	c, ok := CompareValuesOrdered(a, b)
	return ok && c > 0
}

// ValuesGe reports whether a >= b under structural ordering with IEEE-754 NaN semantics.
func ValuesGe(a, b Value) bool {
	c, ok := CompareValuesOrdered(a, b)
	return ok && c >= 0
}

func compareValuesImpl(a, b Value, totalOrder bool) (int, bool) {
	a = Deref(a)
	b = Deref(b)
	switch va := a.(type) {
	case UnitVal:
		if _, ok := b.(UnitVal); ok {
			return 0, true
		}
	case BoolVal:
		if vb, ok := b.(BoolVal); ok {
			if va.V == vb.V {
				return 0, true
			}
			if !va.V && vb.V {
				return -1, true
			}
			return 1, true
		}
	case IntVal:
		if vb, ok := b.(IntVal); ok {
			return cmp.Compare(va.V, vb.V), true
		}
	case FloatVal:
		if vb, ok := b.(FloatVal); ok {
			if math.IsNaN(va.V) || math.IsNaN(vb.V) {
				if !totalOrder {
					return 0, false
				}
				return cmp.Compare(va.V, vb.V), true
			}
			if va.V < vb.V {
				return -1, true
			}
			if va.V > vb.V {
				return 1, true
			}
			return 0, true
		}
	case StringVal:
		if vb, ok := b.(StringVal); ok {
			return strings.Compare(va.V, vb.V), true
		}
	case *BytesVal:
		if vb, ok := b.(*BytesVal); ok {
			return bytes.Compare(va.Data, vb.Data), true
		}
	case TupleVal:
		if vb, ok := b.(TupleVal); ok {
			n := len(va.Elems)
			if len(vb.Elems) < n {
				n = len(vb.Elems)
			}
			for i := 0; i < n; i++ {
				c, ok := compareValuesImpl(va.Elems[i], vb.Elems[i], totalOrder)
				if !ok {
					return 0, false
				}
				if c != 0 {
					return c, true
				}
			}
			return cmp.Compare(len(va.Elems), len(vb.Elems)), true
		}
	case *ListVal:
		if vb, ok := b.(*ListVal); ok {
			ca, cb := va, vb
			for ca != nil && !ca.Empty && cb != nil && !cb.Empty {
				c, ok := compareValuesImpl(ca.Head, cb.Head, totalOrder)
				if !ok {
					return 0, false
				}
				if c != 0 {
					return c, true
				}
				ca = ca.Tail
				cb = cb.Tail
			}
			aEmpty := ca == nil || ca.Empty
			bEmpty := cb == nil || cb.Empty
			if aEmpty && bEmpty {
				return 0, true
			}
			if aEmpty {
				return -1, true
			}
			return 1, true
		}
	case *ArrayVal:
		if vb, ok := b.(*ArrayVal); ok {
			n := len(va.Elems)
			if len(vb.Elems) < n {
				n = len(vb.Elems)
			}
			for i := 0; i < n; i++ {
				c, ok := compareValuesImpl(va.Elems[i], vb.Elems[i], totalOrder)
				if !ok {
					return 0, false
				}
				if c != 0 {
					return c, true
				}
			}
			return cmp.Compare(len(va.Elems), len(vb.Elems)), true
		}
	case ADTVal:
		if vb, ok := b.(ADTVal); ok {
			if va.TagName != vb.TagName {
				return strings.Compare(va.TagName, vb.TagName), true
			}
			if va.TagName == "" && va.Tag != vb.Tag {
				return cmp.Compare(va.Tag, vb.Tag), true
			}
			if va.Payload == nil && vb.Payload == nil {
				return 0, true
			}
			if va.Payload == nil {
				return -1, true
			}
			if vb.Payload == nil {
				return 1, true
			}
			return compareValuesImpl(va.Payload, vb.Payload, totalOrder)
		}
	case *RecordVal:
		if vb, ok := b.(*RecordVal); ok {
			if va == vb && totalOrder {
				return 0, true
			}
			var bufA, bufB [8]RecordField
			fa := va.snapshotFields(&bufA)
			fb := vb.snapshotFields(&bufB)
			if !isRecordFieldsSortedByName(fa) {
				if len(fa) <= len(bufA) {
					// If va was immutable, fa aliases va.Fields; copy onto stack bufA before sorting.
					if va.Immutable {
						copy(bufA[:len(fa)], fa)
						fa = bufA[:len(fa)]
					}
				} else if va.Immutable {
					fa = append([]RecordField(nil), fa...)
				}
				slices.SortFunc(fa, compareRecordFieldByName)
			}
			if !isRecordFieldsSortedByName(fb) {
				if len(fb) <= len(bufB) {
					if vb.Immutable {
						copy(bufB[:len(fb)], fb)
						fb = bufB[:len(fb)]
					}
				} else if vb.Immutable {
					fb = append([]RecordField(nil), fb...)
				}
				slices.SortFunc(fb, compareRecordFieldByName)
			}
			n := len(fa)
			if len(fb) < n {
				n = len(fb)
			}
			for i := 0; i < n; i++ {
				if fa[i].Name != fb[i].Name {
					return strings.Compare(fa[i].Name, fb[i].Name), true
				}
				c, ok := compareValuesImpl(fa[i].Val, fb[i].Val, totalOrder)
				if !ok {
					return 0, false
				}
				if c != 0 {
					return c, true
				}
			}
			return cmp.Compare(len(fa), len(fb)), true
		}
	}
	if ValuesEqual(a, b) {
		return 0, true
	}
	return strings.Compare(a.String(), b.String()), true
}

func recordFieldKeyMatch(fa, fb *RecordField) bool {
	return (fa.Name != "" && fb.Name != "" && fa.Name == fb.Name) ||
		(fa.Name == "" && fb.Name == "" && fa.ID != token.NoString && fa.ID == fb.ID)
}

func isRecordFieldsSortedByName(fields []RecordField) bool {
	for i := 1; i < len(fields); i++ {
		if fields[i-1].Name > fields[i].Name {
			return false
		}
	}
	return true
}

func compareRecordFieldByName(a, b RecordField) int {
	return strings.Compare(a.Name, b.Name)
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

// DerefCell unwraps mutable RefCell slots while preserving DisposableVal
// wrappers so resources passed through closures, ADTs, or computation
// expression builders can still be deterministically disposed.
func DerefCell(v Value) Value {
	for {
		cell, ok := v.(*RefCell)
		if !ok {
			return v
		}
		v = cell.Get()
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

// ExtractExceptionValueWithTag unwraps a RaisedException or converts a
// recoverable Go error into a `Failure(msg)` ADTVal using a pre-interned
// "Failure" StringID.
func ExtractExceptionValueWithTag(failureTag token.StringID, err error) Value {
	if re, ok := err.(*RaisedException); ok && re != nil && re.Val != nil {
		if sv, isStr := re.Val.(StringVal); isStr {
			return ADTVal{
				Tag:     failureTag,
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
	return ADTVal{
		Tag:     failureTag,
		TagName: "Failure",
		Payload: StringVal{V: msg},
	}
}

// ExtractExceptionValue unwraps a RaisedException or converts a recoverable Go
// error (such as an I/O or runtime failure) into a `Failure(msg)` ADTVal for
// `try...with` pattern matching.
func ExtractExceptionValue(strings *token.StringTable, err error) Value {
	if re, ok := err.(*RaisedException); ok && re != nil && re.Val != nil {
		if _, isStr := re.Val.(StringVal); !isStr {
			return re.Val
		}
	}
	var tag token.StringID
	if strings != nil {
		tag = strings.InternString("Failure")
	}
	return ExtractExceptionValueWithTag(tag, err)
}

func appendTupleString(sb *strings.Builder, t TupleVal) {
	sb.WriteByte('(')
	for i, e := range t.Elems {
		if i > 0 {
			sb.WriteString(", ")
		}
		appendValueString(sb, e)
	}
	sb.WriteByte(')')
}

func appendListString(sb *strings.Builder, l *ListVal) {
	if l == nil || l.Empty {
		sb.WriteString("[]")
		return
	}
	sb.WriteByte('[')
	curr := l
	first := true
	for curr != nil && !curr.Empty {
		if !first {
			sb.WriteString("; ")
		}
		first = false
		appendValueString(sb, curr.Head)
		curr = curr.Tail
	}
	sb.WriteByte(']')
}

func appendValueString(sb *strings.Builder, v Value) {
	var buf [64]byte
	switch tv := v.(type) {
	case nil:
		sb.WriteString("()")
	case UnitVal:
		sb.WriteString("()")
	case BoolVal:
		if tv.V {
			sb.WriteString("true")
		} else {
			sb.WriteString("false")
		}
	case IntVal:
		sb.Write(strconv.AppendInt(buf[:0], tv.V, 10))
	case FloatVal:
		sb.Write(strconv.AppendFloat(buf[:0], tv.V, 'g', -1, 64))
	case StringVal:
		sb.WriteString(tv.V)
	case TupleVal:
		appendTupleString(sb, tv)
	case *ListVal:
		appendListString(sb, tv)
	case *ArrayVal:
		elems := tv.Snapshot()
		sb.WriteString("[|")
		for i, e := range elems {
			if i > 0 {
				sb.WriteString("; ")
			}
			appendValueString(sb, e)
		}
		sb.WriteString("|]")
	case ADTVal:
		sb.WriteString(tv.TagName)
		if tv.Payload != nil {
			sb.WriteByte('(')
			appendValueString(sb, tv.Payload)
			sb.WriteByte(')')
		}
	default:
		sb.WriteString(v.String())
	}
}

func appendPaddedInt(sb *strings.Builder, iv int64, base int, width int, upper bool) {
	var buf [64]byte
	b := strconv.AppendInt(buf[:0], iv, base)
	if upper {
		for i := range b {
			if b[i] >= 'a' && b[i] <= 'f' {
				b[i] -= 'a' - 'A'
			}
		}
	}
	if width <= len(b) {
		sb.Write(b)
		return
	}
	pad := width - len(b)
	if len(b) > 0 && b[0] == '-' {
		sb.WriteByte('-')
		for i := 0; i < pad; i++ {
			sb.WriteByte('0')
		}
		sb.Write(b[1:])
		return
	}
	for i := 0; i < pad; i++ {
		sb.WriteByte('0')
	}
	sb.Write(b)
}

func appendFormattedNumeric(sb *strings.Builder, spec string, isInt bool, iv int64, fv float64) bool {
	var buf [64]byte
	asFloat := func() float64 {
		if isInt {
			return float64(iv)
		}
		return fv
	}
	asInt := func() int64 {
		if isInt {
			return iv
		}
		return int64(fv)
	}

	// Fixed decimal format: `0.0`, `0.00`, `0.000`, ...
	if strings.HasPrefix(spec, "0.") && len(spec) >= 3 {
		prec := len(spec) - 2
		sb.Write(strconv.AppendFloat(buf[:0], asFloat(), 'f', prec, 64))
		return true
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
			appendPaddedInt(sb, asInt(), 10, len(spec), false)
			return true
		}
	}

	// Precision float format: `.2f`, `.3F`
	if len(spec) >= 3 && spec[0] == '.' && (spec[len(spec)-1] == 'f' || spec[len(spec)-1] == 'F') {
		if prec, err := strconv.Atoi(spec[1 : len(spec)-1]); err == nil && prec >= 0 {
			sb.Write(strconv.AppendFloat(buf[:0], asFloat(), 'f', prec, 64))
			return true
		}
	}

	// Standard .NET / F# single-letter specifiers
	lead := spec[0]
	prec := 2
	hasPrec := false
	if len(spec) > 1 {
		if p, err := strconv.Atoi(spec[1:]); err == nil && p >= 0 {
			prec = p
			hasPrec = true
		}
	}
	switch lead {
	case 'f', 'F', 'n', 'N':
		sb.Write(strconv.AppendFloat(buf[:0], asFloat(), 'f', prec, 64))
		return true
	case 'p', 'P':
		sb.Write(strconv.AppendFloat(buf[:0], asFloat()*100.0, 'f', prec, 64))
		sb.WriteByte('%')
		return true
	case 'd', 'D':
		if hasPrec {
			appendPaddedInt(sb, asInt(), 10, prec, false)
		} else {
			sb.Write(strconv.AppendInt(buf[:0], asInt(), 10))
		}
		return true
	case 'x':
		if hasPrec {
			appendPaddedInt(sb, asInt(), 16, prec, false)
		} else {
			sb.Write(strconv.AppendInt(buf[:0], asInt(), 16))
		}
		return true
	case 'X':
		if hasPrec {
			appendPaddedInt(sb, asInt(), 16, prec, true)
		} else {
			appendPaddedInt(sb, asInt(), 16, 0, true)
		}
		return true
	}
	return false
}

func appendFormattedValue(sb *strings.Builder, v Value, spec string) {
	v = Deref(v)
	spec = strings.TrimSpace(spec)
	if spec == "" {
		appendValueString(sb, v)
		return
	}

	// Raw Go printf verb
	if spec[0] == '%' {
		switch nv := v.(type) {
		case IntVal:
			fmt.Fprintf(sb, spec, nv.V)
		case FloatVal:
			fmt.Fprintf(sb, spec, nv.V)
		case BoolVal:
			fmt.Fprintf(sb, spec, nv.V)
		case StringVal:
			fmt.Fprintf(sb, spec, nv.V)
		default:
			fmt.Fprintf(sb, spec, v.String())
		}
		return
	}

	switch nv := v.(type) {
	case IntVal:
		if appendFormattedNumeric(sb, spec, true, nv.V, 0) {
			return
		}
	case FloatVal:
		if appendFormattedNumeric(sb, spec, false, 0, nv.V) {
			return
		}
	}
	appendValueString(sb, v)
}

func appendFormattedBCVal(sb *strings.Builder, bv bcVal, spec string) {
	if bv.kind == bcBoxed {
		appendFormattedValue(sb, bv.obj, spec)
		return
	}
	spec = strings.TrimSpace(spec)
	var buf [64]byte
	if spec == "" {
		switch bv.kind {
		case bcInt:
			sb.Write(strconv.AppendInt(buf[:0], bv.bits, 10))
		case bcFloat:
			sb.Write(strconv.AppendFloat(buf[:0], math.Float64frombits(uint64(bv.bits)), 'g', -1, 64))
		case bcBool:
			if bv.bits != 0 {
				sb.WriteString("true")
			} else {
				sb.WriteString("false")
			}
		default:
			sb.WriteString("()")
		}
		return
	}
	if spec[0] == '%' {
		switch bv.kind {
		case bcInt:
			fmt.Fprintf(sb, spec, bv.bits)
		case bcFloat:
			fmt.Fprintf(sb, spec, math.Float64frombits(uint64(bv.bits)))
		case bcBool:
			fmt.Fprintf(sb, spec, bv.bits != 0)
		default:
			fmt.Fprintf(sb, spec, "()")
		}
		return
	}
	switch bv.kind {
	case bcInt:
		if appendFormattedNumeric(sb, spec, true, bv.bits, 0) {
			return
		}
		sb.Write(strconv.AppendInt(buf[:0], bv.bits, 10))
	case bcFloat:
		f := math.Float64frombits(uint64(bv.bits))
		if appendFormattedNumeric(sb, spec, false, 0, f) {
			return
		}
		sb.Write(strconv.AppendFloat(buf[:0], f, 'g', -1, 64))
	case bcBool:
		if bv.bits != 0 {
			sb.WriteString("true")
		} else {
			sb.WriteString("false")
		}
	default:
		sb.WriteString("()")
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
	var sb strings.Builder
	sb.Grow(16)
	appendFormattedValue(&sb, v, spec)
	return sb.String()
}
