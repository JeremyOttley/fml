// Package token defines the compact lexical token layout and contiguous
// string interning table for the FML compiler.
// It stores bytes in one flat buffer, hashes slices in place, and passes
// 32-bit StringID indices to avoid heap strings and GC scanning.
package token

import (
	"bytes"
	"sync"
	"unsafe"
)

// StringID is a 1-based index into a StringTable span array.
// A uint32 index uses half the space of a 64-bit pointer and avoids GC mark work.
type StringID uint32

// NoString represents the zero/empty StringID.
const NoString StringID = 0

// spanEntry records the byte offset and length of an interned symbol inside
// StringTable.buf.
type spanEntry struct {
	offset uint32
	length uint32
}

// bucketEntry stores an inline 32-bit FNV-1a hash tag alongside its StringID
// so linear-probe collision rejection stays inside the L1 cache line (8 bytes,
// 8 entries per 64-byte cache line, pointer-free).
type bucketEntry struct {
	hash uint32
	id   StringID
}

// StringTable stores unique byte sequences in one contiguous byte arena
// with an open-addressed FNV-1a index table.
// It uses one byte slice for raw bytes, one slice of 8-byte spans, and a
// power-of-two hash table of inline-hash bucket entries.
type StringTable struct {
	mu      sync.RWMutex
	buf     []byte
	spans   []spanEntry
	buckets []bucketEntry
	count   uint32
}

// NewStringTable pre-allocates a StringTable with capacities tuned for typical
// compilation units so lexing and parsing run without resizing.
func NewStringTable(byteCap, symbolCap int) *StringTable {
	if byteCap < 1024 {
		byteCap = 1024
	}
	if symbolCap < 128 {
		symbolCap = 128
	}
	bucketCap := nextPow2(uint32(symbolCap * 2))
	st := &StringTable{
		buf:     make([]byte, 0, byteCap),
		spans:   make([]spanEntry, 1, symbolCap+1), // index 0 reserved for NoString
		buckets: make([]bucketEntry, bucketCap),
	}
	return st
}

func nextPow2(v uint32) uint32 {
	if v < 16 {
		return 16
	}
	v--
	v |= v >> 1
	v |= v >> 2
	v |= v >> 4
	v |= v >> 8
	v |= v >> 16
	return v + 1
}

func fnv1a(b []byte) uint32 {
	h := uint32(2166136261)
	for i := 0; i < len(b); i++ {
		h ^= uint32(b[i])
		h *= 16777619
	}
	return h
}

// Intern returns a canonical StringID for the byte slice b.
// Looking up an existing slice allocates zero heap memory.
func (st *StringTable) Intern(b []byte) StringID {
	if len(b) == 0 {
		return NoString
	}
	h := fnv1a(b)

	// Fast path: read-locked lookup for already-interned slices.
	st.mu.RLock()
	if id, ok := st.lookupLocked(b, h); ok {
		st.mu.RUnlock()
		return id
	}
	st.mu.RUnlock()

	// Slow path: write-locked double-checked insert.
	st.mu.Lock()
	defer st.mu.Unlock()
	if len(st.buckets) == 0 {
		st.grow()
	}
	mask := uint32(len(st.buckets) - 1)
	idx := h & mask
	for {
		e := st.buckets[idx]
		if e.id == NoString {
			break
		}
		if e.hash == h {
			sp := st.spans[e.id]
			if int(sp.length) == len(b) && bytes.Equal(st.buf[sp.offset:sp.offset+sp.length], b) {
				return e.id
			}
		}
		idx = (idx + 1) & mask
	}

	if (st.count+1)*4 >= uint32(len(st.buckets))*3 {
		st.grow()
		mask = uint32(len(st.buckets) - 1)
		idx = h & mask
		for st.buckets[idx].id != NoString {
			idx = (idx + 1) & mask
		}
	}

	off := uint32(len(st.buf))
	st.buf = append(st.buf, b...)
	newID := StringID(len(st.spans))
	st.spans = append(st.spans, spanEntry{
		offset: off,
		length: uint32(len(b)),
	})
	st.buckets[idx] = bucketEntry{hash: h, id: newID}
	st.count++
	return newID
}

func (st *StringTable) lookupLocked(b []byte, h uint32) (StringID, bool) {
	if len(st.buckets) == 0 {
		return NoString, false
	}
	mask := uint32(len(st.buckets) - 1)
	idx := h & mask
	for {
		e := st.buckets[idx]
		if e.id == NoString {
			return NoString, false
		}
		if e.hash == h {
			sp := st.spans[e.id]
			if int(sp.length) == len(b) && bytes.Equal(st.buf[sp.offset:sp.offset+sp.length], b) {
				return e.id, true
			}
		}
		idx = (idx + 1) & mask
	}
}

// Lookup returns the StringID for b if already interned, without mutating the table.
func (st *StringTable) Lookup(b []byte) (StringID, bool) {
	if len(b) == 0 {
		return NoString, false
	}
	h := fnv1a(b)
	st.mu.RLock()
	id, ok := st.lookupLocked(b, h)
	st.mu.RUnlock()
	return id, ok
}

// LookupString looks up a Go string without allocating or interning.
func (st *StringTable) LookupString(s string) (StringID, bool) {
	if len(s) == 0 {
		return NoString, false
	}
	return st.Lookup(unsafe.Slice(unsafe.StringData(s), len(s)))
}

// InternString interns a Go string without copying or heap-allocating a byte slice.
func (st *StringTable) InternString(s string) StringID {
	if len(s) == 0 {
		return NoString
	}
	return st.Intern(unsafe.Slice(unsafe.StringData(s), len(s)))
}

// Bytes returns the underlying byte slice for id. The returned slice aliases
// the arena buffer. Callers must not mutate it.
func (st *StringTable) Bytes(id StringID) []byte {
	st.mu.RLock()
	if id == NoString || int(id) >= len(st.spans) {
		st.mu.RUnlock()
		return nil
	}
	sp := st.spans[id]
	b := st.buf[sp.offset : sp.offset+sp.length : sp.offset+sp.length]
	st.mu.RUnlock()
	return b
}

// String returns a Go string for id (for diagnostics and formatting).
func (st *StringTable) String(id StringID) string {
	st.mu.RLock()
	if id == NoString || int(id) >= len(st.spans) {
		st.mu.RUnlock()
		return ""
	}
	sp := st.spans[id]
	if sp.length == 0 {
		st.mu.RUnlock()
		return ""
	}
	s := string(st.buf[sp.offset : sp.offset+sp.length])
	st.mu.RUnlock()
	return s
}

// Len returns the number of unique interned symbols.
func (st *StringTable) Len() int {
	st.mu.RLock()
	n := int(st.count)
	st.mu.RUnlock()
	return n
}

func (st *StringTable) grow() {
	if len(st.spans) == 0 {
		st.spans = make([]spanEntry, 1, 129)
	}
	newCap := uint32(len(st.buckets)) * 2
	if newCap == 0 {
		newCap = 256
	}
	newBuckets := make([]bucketEntry, newCap)
	mask := newCap - 1
	for _, e := range st.buckets {
		if e.id == NoString {
			continue
		}
		idx := e.hash & mask
		for newBuckets[idx].id != NoString {
			idx = (idx + 1) & mask
		}
		newBuckets[idx] = e
	}
	st.buckets = newBuckets
}
