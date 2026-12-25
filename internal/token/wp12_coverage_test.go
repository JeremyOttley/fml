package token

import (
	"testing"
)

func TestWP12TokenAndInternCoverage(t *testing.T) {
	t.Parallel()

	t.Run("nextPow2_small", func(t *testing.T) {
		t.Parallel()
		if got := nextPow2(0); got != 16 {
			t.Fatalf("nextPow2(0) = %d, want 16", got)
		}
		if got := nextPow2(15); got != 16 {
			t.Fatalf("nextPow2(15) = %d, want 16", got)
		}
		if got := nextPow2(17); got != 32 {
			t.Fatalf("nextPow2(17) = %d, want 32", got)
		}
	})

	t.Run("LookupString_and_empty_inputs", func(t *testing.T) {
		t.Parallel()
		st := NewStringTable(0, 0)

		if id, ok := st.LookupString(""); ok || id != NoString {
			t.Fatalf("LookupString(\"\") = (%d, %v), want (0, false)", id, ok)
		}
		if id, ok := st.Lookup(nil); ok || id != NoString {
			t.Fatalf("Lookup(nil) = (%d, %v), want (0, false)", id, ok)
		}
		if id, ok := st.Lookup([]byte{}); ok || id != NoString {
			t.Fatalf("Lookup(empty) = (%d, %v), want (0, false)", id, ok)
		}
		if id := st.InternString(""); id != NoString {
			t.Fatalf("InternString(\"\") = %d, want 0", id)
		}
		if id, ok := st.LookupString("missing"); ok || id != NoString {
			t.Fatalf("LookupString(missing) = (%d, %v), want (0, false)", id, ok)
		}

		fooID := st.InternString("foo")
		barID := st.InternString("bar")
		if fooID == NoString || barID == NoString || fooID == barID {
			t.Fatalf("unexpected IDs: foo=%d bar=%d", fooID, barID)
		}
		if gotID, ok := st.LookupString("foo"); !ok || gotID != fooID {
			t.Fatalf("LookupString(foo) = (%d, %v), want (%d, true)", gotID, ok, fooID)
		}
		if gotID, ok := st.LookupString("bar"); !ok || gotID != barID {
			t.Fatalf("LookupString(bar) = (%d, %v), want (%d, true)", gotID, ok, barID)
		}
		if got := st.String(fooID); got != "foo" {
			t.Fatalf("String(fooID) = %q, want %q", got, "foo")
		}
		if got := st.String(NoString); got != "" {
			t.Fatalf("String(NoString) = %q, want empty", got)
		}
		if got := st.String(StringID(9999)); got != "" {
			t.Fatalf("String(9999) = %q, want empty", got)
		}
		// Zero-length span edge case inside String()
		st.spans = append(st.spans, spanEntry{offset: 0, length: 0})
		emptySpanID := StringID(len(st.spans) - 1)
		if got := st.String(emptySpanID); got != "" {
			t.Fatalf("String(emptySpanID) = %q, want empty", got)
		}
	})

	t.Run("zero_value_StringTable", func(t *testing.T) {
		t.Parallel()
		var st StringTable
		if id, ok := st.LookupString("x"); ok || id != NoString {
			t.Fatalf("zero-value LookupString = (%d, %v), want (0, false)", id, ok)
		}
		id := st.InternString("x")
		if id == NoString {
			t.Fatalf("zero-value InternString returned NoString")
		}
		if gotID, ok := st.LookupString("x"); !ok || gotID != id {
			t.Fatalf("LookupString after zero-value Intern = (%d, %v), want (%d, true)", gotID, ok, id)
		}
	})

	t.Run("Token_Slice_and_Kind_String", func(t *testing.T) {
		t.Parallel()
		src := []byte("let x = 42")
		tok := Token{Kind: TokenLet, Start: 0, End: 3}
		if got := string(tok.Slice(src)); got != "let" {
			t.Fatalf("Slice valid = %q, want %q", got, "let")
		}
		if got := (Token{Start: 5, End: 2}).Slice(src); got != nil {
			t.Fatalf("Slice inverted = %q, want nil", got)
		}
		if got := (Token{Start: 0, End: uint32(len(src) + 5)}).Slice(src); got != nil {
			t.Fatalf("Slice out-of-bounds = %q, want nil", got)
		}
		if got := TokenLet.String(); got != "let" {
			t.Fatalf("TokenLet.String() = %q, want %q", got, "let")
		}
		if got := TokenKind(255).String(); got != "Unknown" {
			t.Fatalf("TokenKind(255).String() = %q, want %q", got, "Unknown")
		}
	})
}
