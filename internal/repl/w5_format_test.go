package repl

import (
	"strings"
	"testing"
)

func TestW5FormatStepRangeAndRecordPunning(t *testing.T) {
	cases := []struct {
		name     string
		src      string
		contains string
	}{
		{
			name:     "step_range_list",
			src:      "let xs = [1..2..10]\n",
			contains: "[1 .. 2 .. 10]",
		},
		{
			name:     "step_range_negative",
			src:      "let xs = [10..-2..1]\n",
			contains: "[10 .. -2 .. 1]",
		},
		{
			name:     "record_punning",
			src:      "let x = 1\nlet y = 2\nlet p = { x; y }\n",
			contains: "{ x = x; y = y }",
		},
		{
			name:     "slice_full_and_open_bounds",
			src:      "let a = xs.[1..3]\nlet b = xs.[2..]\nlet c = xs.[..4]\nlet d = xs.[..]\n",
			contains: "let a = xs.[1..3]\nlet b = xs.[2..]\nlet c = xs.[..4]\nlet d = xs.[..]",
		},
		{
			name:     "lazy_expr_and_type",
			src:      "let x: int lazy = lazy (1 + 2)\n",
			contains: "let x = (lazy (1 + 2): lazy<int>)",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := FormatSource([]byte(tc.src), 80)
			if err != nil {
				t.Fatalf("FormatSource failed: %v", err)
			}
			if !strings.Contains(got, tc.contains) {
				t.Fatalf("expected formatted output to contain %q, got:\n%s", tc.contains, got)
			}
			// Idempotency check
			got2, err := FormatSource([]byte(got), 80)
			if err != nil {
				t.Fatalf("second FormatSource failed: %v", err)
			}
			if got != got2 {
				t.Fatalf("formatter not idempotent:\nfirst:\n%s\nsecond:\n%s", got, got2)
			}
		})
	}
}
