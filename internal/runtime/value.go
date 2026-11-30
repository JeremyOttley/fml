// Package runtime implements the closed-interface Value representation and
// tail-call-optimized IR execution engine for FML.
//
// Jaime says: Go doesn't have sum types, so we build our own with a closed
// interface and an unexported `isValue()` marker method. Then a Go type switch
// is as close to a hardware jump table as the runtime will give us.
package runtime

import (
	"fmt"
	"strconv"
	"strings"
	"sync"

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
type RecordVal struct {
	Fields map[token.StringID]Value
	ByName map[string]Value
}

func (*RecordVal) isValue() {}
func (r *RecordVal) String() string {
	if len(r.ByName) == 0 {
		return "{}"
	}
	var parts []string
	for k, v := range r.ByName {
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
func (c *ClosureVal) String() string { return "<fun>" }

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
		if !ok || len(va.ByName) != len(vb.ByName) {
			return false
		}
		for k, fv := range va.ByName {
			other, exists := vb.ByName[k]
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
