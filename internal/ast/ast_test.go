package ast

import (
	"testing"
	"unsafe"

	"fml/internal/token"
)

func TestASTNodeSizeAndArenaZeroAlloc(t *testing.T) {
	sz := unsafe.Sizeof(Node{})
	if sz > 32 {
		t.Fatalf("ast.Node size %d exceeds 32-byte limit", sz)
	}

	st := token.NewStringTable(1024, 128)
	arena := NewArena(1024, 1024, st)

	// Verify index 0 is NoNode
	if len(arena.Nodes) != 1 || arena.Nodes[0].Kind != KindInvalid {
		t.Fatalf("expected index 0 to be reserved NoNode")
	}

	lhs := arena.Add(Node{Kind: KindInt, Data: 10})
	rhs := arena.Add(Node{Kind: KindInt, Data: 20})
	sum := arena.Add(Node{
		Kind:  KindInfix,
		Op:    uint16(token.TokenPlus),
		Left:  uint32(lhs),
		Right: uint32(rhs),
	})

	if arena.Get(sum).Left != uint32(lhs) || arena.Get(sum).Right != uint32(rhs) {
		t.Fatalf("unexpected children on sum node: %+v", arena.Get(sum))
	}

	start, count := arena.AddExtra([]NodeID{lhs, rhs, sum})
	children := arena.ExtraSlice(start, count)
	if len(children) != 3 || NodeID(children[2]) != sum {
		t.Fatalf("unexpected extra slice: %v", children)
	}

	// Verify 0 allocations when adding to pre-allocated Arena
	allocs := testing.AllocsPerRun(100, func() {
		if len(arena.Nodes) >= cap(arena.Nodes)-2 {
			arena.Nodes = arena.Nodes[:1]
		}
		_ = arena.Add(Node{Kind: KindInt, Data: 42})
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op on pre-allocated Arena.Add, got %v", allocs)
	}

	// Cover default capacities, nil StringTable, empty slices, AddExtraRaw, and AddExtra3
	small := NewArena(0, 0, nil)
	if small.Strings == nil || cap(small.Nodes) < 256 || cap(small.Extra) < 256 {
		t.Fatalf("expected default Arena capacities and non-nil Strings")
	}
	if s, c := small.AddExtra(nil); c != 0 || small.ExtraSlice(s, c) != nil {
		t.Fatalf("expected empty AddExtra / ExtraSlice")
	}
	if s, c := small.AddExtraRaw(nil); c != 0 || small.ExtraSlice(s, c) != nil {
		t.Fatalf("expected empty AddExtraRaw")
	}
	n1 := small.Add(Node{Kind: KindInt, Data: 1})
	n2 := small.Add(Node{Kind: KindInt, Data: 2})
	n3 := small.Add(Node{Kind: KindInt, Data: 3})
	rawStart, rawCnt := small.AddExtraRaw([]uint32{uint32(n1), uint32(n2)})
	if rawCnt != 2 || len(small.ExtraSlice(rawStart, rawCnt)) != 2 {
		t.Fatalf("unexpected AddExtraRaw result")
	}
	s3 := small.AddExtra3(n1, n2, n3)
	if got := small.ExtraSlice(s3, 3); len(got) != 3 || NodeID(got[2]) != n3 {
		t.Fatalf("unexpected AddExtra3 result: %v", got)
	}
}

func TestArenaSourceTableLookup(t *testing.T) {
	arena := NewArena(16, 16, nil)
	toksA := []token.Token{
		{Kind: token.TokenLet, Line: 1, Col: 1},
		{Kind: token.TokenIdent, Line: 1, Col: 5},
	}
	toksB := []token.Token{
		{Kind: token.TokenInt, Line: 3, Col: 1},
	}
	offA := arena.AddSource("a.fml", []byte("let x"), toksA)
	offEmpty := arena.AddSource("empty.fml", nil, nil)
	offB := arena.AddSource("b.fml", []byte("\n\n42"), toksB)

	if offA != 0 || offEmpty != 2 || offB != 2 {
		t.Fatalf("unexpected token offsets: a=%d empty=%d b=%d", offA, offEmpty, offB)
	}
	if sf, ok := arena.Sources.Lookup(0); !ok || sf.Path != "a.fml" {
		t.Fatalf("expected a.fml for tok 0, got %+v (%v)", sf, ok)
	}
	if sf, ok := arena.Sources.Lookup(1); !ok || sf.Path != "a.fml" {
		t.Fatalf("expected a.fml for tok 1, got %+v (%v)", sf, ok)
	}
	if sf, ok := arena.Sources.Lookup(2); !ok || sf.Path != "b.fml" {
		t.Fatalf("expected b.fml for tok 2, got %+v (%v)", sf, ok)
	}
	if _, ok := arena.Sources.Lookup(3); ok {
		t.Fatalf("expected out-of-range tok 3 lookup to fail")
	}
	if _, ok := arena.Sources.Lookup(NoToken); ok {
		t.Fatalf("expected NoToken lookup to fail")
	}
}

func TestM1F03AddOwnedSourceZeroCopy(t *testing.T) {
	arena := NewArena(64, 64, nil)
	toks := []token.Token{
		{Kind: token.TokenInt, Line: 1, Col: 1},
		{Kind: token.TokenEOF, Line: 1, Col: 2},
	}
	off := arena.AddOwnedSource("a.fml", []byte("1"), toks)
	if off != 0 {
		t.Fatalf("expected offset 0, got %d", off)
	}
	if len(arena.Tokens) != len(toks) || &arena.Tokens[0] != &toks[0] {
		t.Fatalf("expected AddOwnedSource to adopt token slice backing array without copying")
	}
	// Second file appends without corrupting first file's metadata.
	toks2 := []token.Token{{Kind: token.TokenInt, Line: 1, Col: 1}}
	off2 := arena.AddOwnedSource("b.fml", []byte("2"), toks2)
	if off2 != 2 {
		t.Fatalf("expected second offset 2, got %d", off2)
	}
	if sf, ok := arena.Sources.Lookup(0); !ok || sf.Path != "a.fml" {
		t.Fatalf("expected a.fml at tok 0, got %+v (%v)", sf, ok)
	}
	if sf, ok := arena.Sources.Lookup(2); !ok || sf.Path != "b.fml" {
		t.Fatalf("expected b.fml at tok 2, got %+v (%v)", sf, ok)
	}
}

func BenchmarkArenaAddAndExtra(b *testing.B) {
	st := token.NewStringTable(4096, 512)
	arena := NewArena(4096, 4096, st)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		arena.Nodes = arena.Nodes[:1]
		arena.Extra = arena.Extra[:0]
		for j := 0; j < 64; j++ {
			a := arena.Add(Node{Kind: KindInt, Data: uint64(j)})
			c := arena.Add(Node{Kind: KindInt, Data: uint64(j + 1)})
			_ = arena.AddExtra3(a, c, a)
		}
	}
}
