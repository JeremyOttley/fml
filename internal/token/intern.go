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

// defaultSlabSize is the immutable byte-slab chunk size (16 KB) used for
// storing interned symbol bytes without reallocating previously written bytes.
const defaultSlabSize = 16 * 1024

// spanEntry records the slab index, byte offset, and length of an interned
// symbol inside StringTable.slabs (12 bytes, pointer-free).
type spanEntry struct {
	slabIdx uint32
	offset  uint32
	length  uint32
}

// bucketEntry stores an inline 32-bit FNV-1a hash tag alongside its StringID
// so linear-probe collision rejection stays inside the L1 cache line (8 bytes,
// 8 entries per 64-byte cache line, pointer-free).
type bucketEntry struct {
	hash uint32
	id   StringID
}

// StringTable stores unique byte sequences in immutable byte slabs with an
// open-addressed FNV-1a index table.
// It uses immutable byte slabs (preventing relocation so String() is zero-alloc),
// one pointer-free slice of 12-byte spans, and a power-of-two hash table of
// inline-hash bucket entries.
type StringTable struct {
	mu       sync.RWMutex
	unshared bool
	slabs    [][]byte
	spans    []spanEntry
	buckets  []bucketEntry
	count    uint32
}

// NewStringTable pre-allocates a synchronized StringTable with capacities tuned
// for typical compilation units so lexing and parsing run without resizing.
func NewStringTable(byteCap, symbolCap int) *StringTable {
	return newStringTable(byteCap, symbolCap, false)
}

// NewLocalStringTable pre-allocates a lock-free single-owner StringTable for
// single-goroutine compilation pipelines. Call SetConcurrent(true) before
// sharing the table across goroutines (e.g. VM execution or worker cloning).
func NewLocalStringTable(byteCap, symbolCap int) *StringTable {
	return newStringTable(byteCap, symbolCap, true)
}

func newStringTable(byteCap, symbolCap int, unshared bool) *StringTable {
	if byteCap <= 0 {
		byteCap = 1024
	} else if byteCap < 256 {
		byteCap = 256
	}
	if symbolCap <= 0 {
		symbolCap = 128
	} else if symbolCap < 32 {
		symbolCap = 32
	}
	bucketCap := nextPow2(uint32(symbolCap * 2))
	st := &StringTable{
		unshared: unshared,
		slabs:    [][]byte{make([]byte, 0, byteCap)},
		spans:    make([]spanEntry, 1, symbolCap+1), // index 0 reserved for NoString
		buckets:  make([]bucketEntry, bucketCap),
	}
	return st
}

// SetConcurrent switches synchronization on or off. Must be called by the
// owning goroutine before spawning concurrent readers or writers.
func (st *StringTable) SetConcurrent(concurrent bool) {
	if st == nil {
		return
	}
	wantUnshared := !concurrent
	if st.unshared != wantUnshared {
		st.unshared = wantUnshared
	}
}

// IsConcurrent reports whether the StringTable currently synchronizes access.
func (st *StringTable) IsConcurrent() bool {
	return st != nil && !st.unshared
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
	if st.unshared {
		return st.internUnlocked(b, h)
	}

	// Fast path: read-locked lookup for already-interned slices.
	st.mu.RLock()
	id, emptyIdx, seenCount, ok := st.lookupWithSlotLocked(b, h)
	st.mu.RUnlock()
	if ok {
		return id
	}

	// Slow path: write-locked insert. If no concurrent writer changed st.count
	// since our read-locked probe, reuse emptyIdx without re-probing.
	st.mu.Lock()
	defer st.mu.Unlock()
	if len(st.buckets) > 0 && st.count == seenCount {
		idx := emptyIdx
		if (st.count+1)*4 >= uint32(len(st.buckets))*3 {
			st.grow()
			mask := uint32(len(st.buckets) - 1)
			idx = h & mask
			for st.buckets[idx].id != NoString {
				idx = (idx + 1) & mask
			}
		}
		return st.insertAtLocked(b, h, idx)
	}

	// Table was empty or a concurrent writer intervened: ensure load factor
	// first so we perform at most a single probe pass under Lock.
	if len(st.buckets) == 0 || (st.count+1)*4 >= uint32(len(st.buckets))*3 {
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
			if int(sp.length) == len(b) {
				slab := st.slabs[sp.slabIdx]
				if bytes.Equal(slab[sp.offset:sp.offset+sp.length], b) {
					return e.id
				}
			}
		}
		idx = (idx + 1) & mask
	}
	return st.insertAtLocked(b, h, idx)
}

func (st *StringTable) internUnlocked(b []byte, h uint32) StringID {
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
			if int(sp.length) == len(b) {
				slab := st.slabs[sp.slabIdx]
				if bytes.Equal(slab[sp.offset:sp.offset+sp.length], b) {
					return e.id
				}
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
	return st.insertAtLocked(b, h, idx)
}

func (st *StringTable) appendBytesLocked(b []byte) (uint32, uint32) {
	n := len(b)
	if len(st.slabs) > 0 {
		last := len(st.slabs) - 1
		slab := st.slabs[last]
		if len(slab)+n <= cap(slab) {
			off := uint32(len(slab))
			st.slabs[last] = append(slab, b...)
			return uint32(last), off
		}
	}
	slabCap := defaultSlabSize
	if n > slabCap {
		slabCap = n
	}
	slab := make([]byte, n, slabCap)
	copy(slab, b)
	slabIdx := uint32(len(st.slabs))
	st.slabs = append(st.slabs, slab)
	return slabIdx, 0
}

func (st *StringTable) insertAtLocked(b []byte, h uint32, idx uint32) StringID {
	slabIdx, off := st.appendBytesLocked(b)
	newID := StringID(len(st.spans))
	st.spans = append(st.spans, spanEntry{
		slabIdx: slabIdx,
		offset:  off,
		length:  uint32(len(b)),
	})
	st.buckets[idx] = bucketEntry{hash: h, id: newID}
	st.count++
	return newID
}

func (st *StringTable) lookupWithSlotLocked(b []byte, h uint32) (StringID, uint32, uint32, bool) {
	if len(st.buckets) == 0 {
		return NoString, 0, st.count, false
	}
	mask := uint32(len(st.buckets) - 1)
	idx := h & mask
	for {
		e := st.buckets[idx]
		if e.id == NoString {
			return NoString, idx, st.count, false
		}
		if e.hash == h {
			sp := st.spans[e.id]
			if int(sp.length) == len(b) {
				slab := st.slabs[sp.slabIdx]
				if bytes.Equal(slab[sp.offset:sp.offset+sp.length], b) {
					return e.id, idx, st.count, true
				}
			}
		}
		idx = (idx + 1) & mask
	}
}

func (st *StringTable) lookupLocked(b []byte, h uint32) (StringID, bool) {
	id, _, _, ok := st.lookupWithSlotLocked(b, h)
	return id, ok
}

// Lookup returns the StringID for b if already interned, without mutating the table.
func (st *StringTable) Lookup(b []byte) (StringID, bool) {
	if len(b) == 0 {
		return NoString, false
	}
	h := fnv1a(b)
	if st.unshared {
		return st.lookupLocked(b, h)
	}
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
// an immutable slab buffer. Callers must not mutate it.
func (st *StringTable) Bytes(id StringID) []byte {
	if id == NoString {
		return nil
	}
	if st.unshared {
		if int(id) >= len(st.spans) {
			return nil
		}
		sp := st.spans[id]
		slab := st.slabs[sp.slabIdx]
		return slab[sp.offset : sp.offset+sp.length : sp.offset+sp.length]
	}
	st.mu.RLock()
	if int(id) >= len(st.spans) {
		st.mu.RUnlock()
		return nil
	}
	sp := st.spans[id]
	slab := st.slabs[sp.slabIdx]
	st.mu.RUnlock()
	return slab[sp.offset : sp.offset+sp.length : sp.offset+sp.length]
}

// String returns a zero-allocation Go string for id backed by immutable byte slabs.
func (st *StringTable) String(id StringID) string {
	if id == NoString {
		return ""
	}
	if st.unshared {
		if int(id) >= len(st.spans) {
			return ""
		}
		sp := st.spans[id]
		if sp.length == 0 {
			return ""
		}
		slab := st.slabs[sp.slabIdx]
		return unsafe.String(&slab[sp.offset], sp.length)
	}
	st.mu.RLock()
	if int(id) >= len(st.spans) {
		st.mu.RUnlock()
		return ""
	}
	sp := st.spans[id]
	if sp.length == 0 {
		st.mu.RUnlock()
		return ""
	}
	slab := st.slabs[sp.slabIdx]
	st.mu.RUnlock()
	return unsafe.String(&slab[sp.offset], sp.length)
}

// Len returns the number of unique interned symbols.
func (st *StringTable) Len() int {
	if st.unshared {
		return int(st.count)
	}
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
