package codegen

import (
	"testing"
)

func TestWP10_ST07_AOTSubstringOverflowSafe(t *testing.T) {
	t.Parallel()
	src := `
let rec subRec n (s: string) =
    if n == 0 then String.substring 1 9223372036854775807 s
    else subRec (n - 1) s
subRec 1 "abc"
`
	aotOut := runAOTSource(t, "wp10_st07", src)
	if aotOut != "bc" {
		t.Fatalf("AOT aotSubstring overflow got %q, want \"bc\"", aotOut)
	}
}
