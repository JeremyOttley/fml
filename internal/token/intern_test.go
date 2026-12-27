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

func TestM1F02LocalModeSlabsAndConcurrentTransition(t *testing.T) {
	st := NewLocalStringTable(1024, 128)
	if st.IsConcurrent() {
		t.Fatalf("expected NewLocalStringTable to start non-concurrent")
	}

	// Fill across multiple 16 KB slabs and include an oversized (>16 KB) symbol.
	big := make([]byte, defaultSlabSize+1024)
	for i := range big {
		big[i] = byte('a' + (i % 26))
	}
	bigID := st.Intern(big)
	bigStr := st.String(bigID)
	if len(bigStr) != len(big) || !bytes.Equal([]byte(bigStr), big) {
		t.Fatalf("oversized symbol mismatch")
	}

	ids := make([]StringID, 0, 1200)
	vals := make([]string, 0, 1200)
	for i := 0; i < 1200; i++ {
		s := fmt.Sprintf("local_slab_symbol_%04d_padding_for_slab_rollover", i)
		id := st.InternString(s)
		ids = append(ids, id)
		vals = append(vals, s)
	}
	if len(st.slabs) < 3 {
		t.Fatalf("expected multiple immutable slabs, got %d", len(st.slabs))
	}
	// Earlier strings must remain intact after slab rollovers.
	if st.String(bigID) != bigStr {
		t.Fatalf("oversized symbol mutated after slab rollover")
	}
	for i, id := range ids {
		if got := st.String(id); got != vals[i] {
			t.Fatalf("symbol %d mismatch: got %q, want %q", i, got, vals[i])
		}
	}

	// Verify String(id) is zero-alloc in both local and concurrent modes.
	probeID := ids[42]
	localStrAllocs := testing.AllocsPerRun(100, func() {
		_ = st.String(probeID)
	})
	if localStrAllocs != 0 {
		t.Fatalf("expected 0 allocs/op on local String(id), got %v", localStrAllocs)
	}

	// Transition to concurrent mode before spawning goroutines.
	st.SetConcurrent(true)
	if !st.IsConcurrent() {
		t.Fatalf("expected SetConcurrent(true) to enable concurrency")
	}
	concStrAllocs := testing.AllocsPerRun(100, func() {
		_ = st.String(probeID)
	})
	if concStrAllocs != 0 {
		t.Fatalf("expected 0 allocs/op on concurrent String(id), got %v", concStrAllocs)
	}

	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(gid int) {
			defer wg.Done()
			for i := 0; i < 200; i++ {
				if st.String(ids[i]) != vals[i] {
					t.Errorf("concurrent read mismatch at %d", i)
					return
				}
				sym := fmt.Sprintf("post_transition_%d_%d", gid, i)
				id := st.InternString(sym)
				if st.String(id) != sym {
					t.Errorf("concurrent intern mismatch for %q", sym)
					return
				}
			}
		}(g)
	}
	wg.Wait()
}

func BenchmarkInternLocalExisting(b *testing.B) {
	st := NewLocalStringTable(4096, 512)
	sample := []byte("computePipelineTransform")
	_ = st.Intern(sample)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = st.Intern(sample)
	}
}

func BenchmarkStringZeroAllocM1F02(b *testing.B) {
	st := NewLocalStringTable(4096, 512)
	id := st.InternString("computePipelineTransform")
	b.Run("Local", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			_ = st.String(id)
		}
	})
	st.SetConcurrent(true)
	b.Run("Concurrent", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			_ = st.String(id)
		}
	})
}

func BenchmarkInternMissM1F02(b *testing.B) {
	syms := make([][]byte, 1024)
	for i := range syms {
		syms[i] = []byte(fmt.Sprintf("fresh_symbol_name_%04d", i))
	}
	b.Run("Local", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			st := NewLocalStringTable(4096, 128)
			for _, s := range syms {
				_ = st.Intern(s)
			}
		}
	})
	b.Run("Concurrent", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			st := NewStringTable(4096, 128)
			for _, s := range syms {
				_ = st.Intern(s)
			}
		}
	})
}
