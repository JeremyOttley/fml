package token

import (
	"bytes"
	"fmt"
	"sync"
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

func TestStringTableConcurrent(t *testing.T) {
	st := NewStringTable(64, 16)
	const workers = 16
	const perWorker = 200

	var wg sync.WaitGroup
	wg.Add(workers)
	for g := 0; g < workers; g++ {
		go func(gid int) {
			defer wg.Done()
			for i := 0; i < perWorker; i++ {
				shared := fmt.Sprintf("shared_%d", i%32)
				uniq := fmt.Sprintf("uniq_%d_%d", gid, i)

				sid := st.InternString(shared)
				uid := st.Intern([]byte(uniq))
				if sid == NoString || uid == NoString {
					t.Errorf("got NoString for non-empty symbol")
					return
				}
				if got := st.String(sid); got != shared {
					t.Errorf("String(%d) = %q, want %q", sid, got, shared)
					return
				}
				if got := string(st.Bytes(uid)); got != uniq {
					t.Errorf("Bytes(%d) = %q, want %q", uid, got, uniq)
					return
				}
				if lid, ok := st.LookupString(shared); !ok || lid != sid {
					t.Errorf("LookupString(%q) = (%d, %v), want (%d, true)", shared, lid, ok, sid)
					return
				}
				if lid, ok := st.Lookup([]byte(uniq)); !ok || lid != uid {
					t.Errorf("Lookup(%q) = (%d, %v), want (%d, true)", uniq, lid, ok, uid)
					return
				}
				_, _ = st.LookupString(fmt.Sprintf("absent_%d_%d", gid, i))
				_ = st.Len()
			}
		}(g)
	}
	wg.Wait()

	// Verify canonical deduplication across all goroutines.
	for i := 0; i < 32; i++ {
		shared := fmt.Sprintf("shared_%d", i)
		id, ok := st.LookupString(shared)
		if !ok || st.String(id) != shared {
			t.Fatalf("post-concurrency lookup mismatch for %q: id=%d ok=%v", shared, id, ok)
		}
	}
}
