package token

import (
	"bytes"
	"fmt"
	"testing"
)

func TestStringTable(t *testing.T) {
	st := NewStringTable(2048, 256)

	if id := st.Intern(nil); id != NoString {
		t.Fatalf("expected NoString for nil slice, got %d", id)
	}
	if b := st.Bytes(NoString); b != nil {
		t.Fatalf("expected nil bytes for NoString, got %v", b)
	}

	words := [][]byte{
		[]byte("let"),
		[]byte("mutable"),
		[]byte("rec"),
		[]byte("match"),
		[]byte("MailboxProcessor"),
		[]byte("x"),
		[]byte("y"),
	}

	ids := make([]StringID, len(words))
	for i, w := range words {
		ids[i] = st.Intern(w)
		if ids[i] == NoString {
			t.Fatalf("unexpected NoString for %q", w)
		}
	}

	// Verify deduplication and byte retrieval
	for i, w := range words {
		dup := st.Intern(w)
		if dup != ids[i] {
			t.Fatalf("expected identical StringID %d for %q, got %d", ids[i], w, dup)
		}
		if !bytes.Equal(st.Bytes(ids[i]), w) {
			t.Fatalf("expected %q, got %q", w, st.Bytes(ids[i]))
		}
		if st.String(ids[i]) != string(w) {
			t.Fatalf("expected string %q, got %q", w, st.String(ids[i]))
		}
	}

	// Stress grow
	for i := 0; i < 500; i++ {
		s := fmt.Sprintf("ident_%d", i)
		id := st.InternString(s)
		if st.String(id) != s {
			t.Fatalf("grow mismatch for %q: got %q", s, st.String(id))
		}
	}

	// Verify zero allocations on existing lookup and InternString
	probe := []byte("MailboxProcessor")
	allocs := testing.AllocsPerRun(100, func() {
		_ = st.Intern(probe)
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op on existing Intern lookup, got %v", allocs)
	}
	probeStr := "MailboxProcessor"
	strAllocs := testing.AllocsPerRun(100, func() {
		_ = st.InternString(probeStr)
	})
	if strAllocs != 0 {
		t.Fatalf("expected 0 allocs/op on existing InternString lookup, got %v", strAllocs)
	}

	// Verify read-only Lookup does not mutate the table
	beforeLen := st.Len()
	if id, ok := st.Lookup([]byte("MailboxProcessor")); !ok || id == NoString {
		t.Fatalf("expected Lookup hit for MailboxProcessor, got (%d, %v)", id, ok)
	}
	if id, ok := st.Lookup([]byte("never_interned_symbol")); ok || id != NoString {
		t.Fatalf("expected Lookup miss, got (%d, %v)", id, ok)
	}
	if st.Len() != beforeLen {
		t.Fatalf("Lookup mutated table length: %d -> %d", beforeLen, st.Len())
	}

	// Verify zero-value StringTable works safely
	var zeroST StringTable
	if id, ok := zeroST.Lookup([]byte("x")); ok || id != NoString {
		t.Fatalf("expected zero-value Lookup miss, got (%d, %v)", id, ok)
	}
	zid := zeroST.InternString("alpha")
	if zid == NoString || zeroST.String(zid) != "alpha" {
		t.Fatalf("zero-value InternString failed: id=%d str=%q", zid, zeroST.String(zid))
	}
}

func BenchmarkInternExisting(b *testing.B) {
	st := NewStringTable(4096, 512)
	sample := []byte("computePipelineTransform")
	_ = st.Intern(sample)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = st.Intern(sample)
	}
}
