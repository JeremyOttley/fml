package repl

import (
	"bytes"
	"strings"
	"testing"

	"fml/internal/parser"
)

func assertFormatIdempotentAndEvalEqual(t *testing.T, src string) string {
	t.Helper()
	fmt1, err := FormatSource([]byte(src), 80)
	if err != nil {
		t.Fatalf("FormatSource pass 1 failed for:\n%s\nerr: %v", src, err)
	}
	fmt2, err := FormatSource([]byte(fmt1), 80)
	if err != nil {
		t.Fatalf("FormatSource pass 2 failed for:\n%s\nerr: %v", fmt1, err)
	}
	if fmt1 != fmt2 {
		t.Fatalf("FormatSource not idempotent:\n--- orig ---\n%s\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", src, fmt1, fmt2)
	}
	var outOrig, outFmt bytes.Buffer
	resOrig, err := NewSession(&outOrig).EvalLine(src)
	if err != nil {
		t.Fatalf("EvalLine original failed for:\n%s\nerr: %v", src, err)
	}
	resFmt, err := NewSession(&outFmt).EvalLine(fmt1)
	if err != nil {
		t.Fatalf("EvalLine formatted failed for:\n%s\norig:\n%s\nerr: %v", fmt1, src, err)
	}
	if resOrig != resFmt {
		t.Fatalf("formatter corrupted semantics!\n--- orig ---\n%s\norig eval: %s\n--- formatted ---\n%s\nfmt eval:  %s", src, resOrig, fmt1, resFmt)
	}
	return fmt1
}

func TestFormatOperatorPrecedenceAndAssociativity_ST01(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name        string
		src         string
		wantContain string
	}{
		{
			name:        "add_inside_mul_left",
			src:         "let x = (1 + 2) * 3\nx\n",
			wantContain: "(1 + 2) * 3",
		},
		{
			name:        "add_inside_mul_right",
			src:         "let x = 3 * (1 + 2)\nx\n",
			wantContain: "3 * (1 + 2)",
		},
		{
			name:        "sub_right_assoc_override",
			src:         "let x = 1 - (2 - 3)\nx\n",
			wantContain: "1 - (2 - 3)",
		},
		{
			name:        "sub_left_assoc_preserved",
			src:         "let x = (1 - 2) - 3\nx\n",
			wantContain: "1 - 2 - 3",
		},
		{
			name:        "add_right_of_sub",
			src:         "let x = 1 - (2 + 3)\nx\n",
			wantContain: "1 - (2 + 3)",
		},
		{
			name:        "div_right_of_div",
			src:         "let x = 24 / (6 / 2)\nx\n",
			wantContain: "24 / (6 / 2)",
		},
		{
			name:        "mul_right_of_div",
			src:         "let x = 24 / (3 * 2)\nx\n",
			wantContain: "24 / (3 * 2)",
		},
		{
			name:        "unary_minus_on_add",
			src:         "let x = -(1 + 2)\nx\n",
			wantContain: "-(1 + 2)",
		},
		{
			name:        "unary_minus_on_mul",
			src:         "let x = -(2 * 3)\nx\n",
			wantContain: "-(2 * 3)",
		},
		{
			name:        "double_unary_minus",
			src:         "let x = -(-5)\nx\n",
			wantContain: "-(-5)",
		},
		{
			name:        "sub_unary_minus",
			src:         "let x = 1 - (-2)\nx\n",
			wantContain: "1 - (-2)",
		},
		{
			name:        "not_on_and",
			src:         "let x = not (true && false)\nx\n",
			wantContain: "not (true && false)",
		},
		{
			name:        "not_on_or",
			src:         "let x = not (false || true)\nx\n",
			wantContain: "not (false || true)",
		},
		{
			name:        "not_on_eq",
			src:         "let x = not (1 == 2)\nx\n",
			wantContain: "not (1 == 2)",
		},
		{
			name:        "or_inside_and_left",
			src:         "let x = (true || false) && false\nx\n",
			wantContain: "(true || false) && false",
		},
		{
			name:        "or_inside_and_right",
			src:         "let x = false && (false || true)\nx\n",
			wantContain: "false && (false || true)",
		},
		{
			name:        "compare_right_of_eq",
			src:         "let x = false == (1 == 2)\nx\n",
			wantContain: "false == (1 == 2)",
		},
		{
			name:        "right_assoc_caret_left_grouped",
			src:         "let x = (\"a\" ^ \"b\") ^ \"c\"\nx\n",
			wantContain: "(\"a\" ^ \"b\") ^ \"c\"",
		},
		{
			name:        "right_assoc_caret_right_natural",
			src:         "let x = \"a\" ^ (\"b\" ^ \"c\")\nx\n",
			wantContain: "\"a\" ^ \"b\" ^ \"c\"",
		},
		{
			name:        "right_assoc_cons_left_grouped",
			src:         "let x = (1 :: []) :: []\nx\n",
			wantContain: "(1 :: []) :: []",
		},
		{
			name:        "right_assoc_append_left_grouped",
			src:         "let x = ([1] @ [2]) @ [3]\nx\n",
			wantContain: "([1] @ [2]) @ [3]",
		},
		{
			name:        "pipe_right_with_lambdas",
			src:         "let x = 10 |> (fn a -> a + 1) |> (fn b -> b * 2)\nx\n",
			wantContain: "(fn a -> a + 1)",
		},
		{
			name:        "pipe_left_inside_pipe_right",
			src:         "let x = ((fn a -> a + 1) <| 10) |> (fn b -> b * 2)\nx\n",
			wantContain: "((fn a -> a + 1) <| 10)",
		},
		{
			name:        "nested_pipe_left",
			src:         "let x = (fn b -> b * 2) <| ((fn a -> a + 1) <| 10)\nx\n",
			wantContain: "<|",
		},
		{
			name:        "nested_compose_right_grouped",
			src:         "let f = (fn x -> x + 1) >> ((fn x -> x * 2) >> (fn x -> x - 3))\nf 10\n",
			wantContain: ">> ((fn x -> x * 2) >> (fn x -> x - 3))",
		},
		{
			name:        "mixed_compose_right_and_left",
			src:         "let f = (fn x -> x + 1) >> ((fn x -> x * 2) << (fn x -> x - 3))\nf 10\n",
			wantContain: ">> ((fn x -> x * 2) << (fn x -> x - 3))",
		},
		{
			name:        "if_inside_add",
			src:         "let x = (if true then 1 else 2) + 10\nx\n",
			wantContain: "(if true then 1 else 2) + 10",
		},
		{
			name:        "if_in_middle_of_add",
			src:         "let x = 10 + (if true then 1 else 2) + 5\nx\n",
			wantContain: "10 + (if true then 1 else 2) + 5",
		},
		{
			name:        "let_in_middle_of_add",
			src:         "let x = 1 + (let a = 2 in a) + 3\nx\n",
			wantContain: "(let a = 2 in a)",
		},
		{
			name:        "unary_minus_on_if",
			src:         "let x = -(if true then 5 else 3)\nx\n",
			wantContain: "-(if true then 5 else 3)",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := assertFormatIdempotentAndEvalEqual(t, tc.src)
			if tc.wantContain != "" && !strings.Contains(got, tc.wantContain) {
				t.Fatalf("expected formatted output to contain %q, got:\n%s", tc.wantContain, got)
			}
		})
	}
}

func TestLSPFormattingPreservesPrecedence_ST01(t *testing.T) {
	t.Parallel()
	var out bytes.Buffer
	srv := NewLSPServer(&out)
	uri := "file:///prec.fml"
	srv.Docs[uri] = "let x = (1 + 2) * 3\nlet y = 1 - (2 - 3)\n"
	edits := srv.computeFormatting(uri)
	if len(edits) != 1 {
		t.Fatalf("expected 1 edit, got %d", len(edits))
	}
	got := edits[0].NewText
	if !strings.Contains(got, "(1 + 2) * 3") || !strings.Contains(got, "1 - (2 - 3)") {
		t.Fatalf("LSP formatting corrupted precedence:\n%s", got)
	}
}

func TestFormatCommentsStayInContainers_ST14(t *testing.T) {
	t.Parallel()

	t.Run("comments_inside_adt_not_relocated_to_eof", func(t *testing.T) {
		src := `type Shape =
    // circle variant
    | Circle of int
    // rectangle variant
    | Rect of int * int
let after = 42
`
		fmt1, err := FormatSource([]byte(src), 80)
		if err != nil {
			t.Fatalf("FormatSource failed: %v", err)
		}
		idxCircleComment := strings.Index(fmt1, "// circle variant")
		idxCircle := strings.Index(fmt1, "Circle of int")
		idxRectComment := strings.Index(fmt1, "// rectangle variant")
		idxRect := strings.Index(fmt1, "Rect of int * int")
		idxAfter := strings.Index(fmt1, "let after = 42")
		if idxCircleComment < 0 || idxRectComment < 0 || idxAfter < 0 {
			t.Fatalf("missing expected content:\n%s", fmt1)
		}
		if !(idxCircleComment < idxCircle && idxCircle < idxRectComment && idxRectComment < idxRect && idxRect < idxAfter) {
			t.Fatalf("ADT comments were relocated!\n%s", fmt1)
		}
		fmt2, err := FormatSource([]byte(fmt1), 80)
		if err != nil || fmt1 != fmt2 {
			t.Fatalf("not idempotent (err=%v):\n--- 1 ---\n%s\n--- 2 ---\n%s", err, fmt1, fmt2)
		}
	})

	t.Run("comments_inside_record_type_and_literal_and_list", func(t *testing.T) {
		src := `type Person = {
    // full name
    Name: string
    // years old
    Age: int
}
let p = {
    // set name
    Name = "Ada"
    // set age
    Age = 36
}
let xs = [
    // first
    1;
    // second
    2
]
let endVal = p.Age + List.length xs
endVal
`
		fmt1 := assertFormatIdempotentAndEvalEqual(t, src)
		order := []string{
			"type Person =",
			"// full name",
			"Name: string",
			"// years old",
			"Age: int",
			"let p =",
			"// set name",
			`Name = "Ada"`,
			"// set age",
			"Age = 36",
			"let xs =",
			"// first",
			"// second",
			"let endVal =",
		}
		prev := -1
		for _, tok := range order {
			idx := strings.Index(fmt1, tok)
			if idx < 0 {
				t.Fatalf("missing %q in formatted output:\n%s", tok, fmt1)
			}
			if idx <= prev {
				t.Fatalf("comment/token %q out of order (at %d <= prev %d):\n%s", tok, idx, prev, fmt1)
			}
			prev = idx
		}
	})

	t.Run("comments_inside_sig_and_struct_and_if_and_try_finally", func(t *testing.T) {
		src := `module type S = sig
    // abstract type
    type t
    // constructor
    val mk : int -> t
    // accessor
    val get : t -> int
end
module M : S = struct
    // concrete type
    type t = int
    let mk x = x
    // impl
    let get x =
        // check positive
        if x > 0 then
            // positive branch
            x
        else
            // fallback branch
            0
end
let res =
    try
        // body comment
        M.get (M.mk 7)
    finally
        // cleanup comment
        ()
res
`
		fmt1 := assertFormatIdempotentAndEvalEqual(t, src)
		order := []string{
			"module type S = sig",
			"// abstract type",
			"type t",
			"// accessor",
			"val get : t -> int",
			"module M : S = struct",
			"// concrete type",
			"// impl",
			"// check positive",
			"// positive branch",
			"// fallback branch",
			"end",
			"try",
			"// body comment",
			"finally",
			"// cleanup comment",
		}
		prev := 0
		for _, tok := range order {
			rel := strings.Index(fmt1[prev:], tok)
			if rel < 0 {
				t.Fatalf("missing %q after offset %d in formatted output:\n%s", tok, prev, fmt1)
			}
			prev += rel + len(tok)
		}
	})
}

func TestExtractCommentsInterpolatedStrings_ST14(t *testing.T) {
	t.Parallel()

	src := `// header
let paid = true
let name = "FML"
let s1 = $"url=http://example.com/{name}" // trailing1
let s2 = $"status={if paid then "PAID" else "DUE"}" // trailing2
let s3 = $"rec={({ X = "http://a//b" }).X}" // trailing3
let s4 = $"{{\"k\": \"{name}\"}}" // trailing4
let s5 = $"nested={$"{name}"}" // trailing5
let q = '"' // char quote
`
	comments := extractComments([]byte(src))
	want := []string{
		"// header",
		"// trailing1",
		"// trailing2",
		"// trailing3",
		"// trailing4",
		"// trailing5",
		"// char quote",
	}
	if len(comments) != len(want) {
		var got []string
		for _, c := range comments {
			got = append(got, c.text)
		}
		t.Fatalf("extractComments got %d comments %v, want %d %v", len(comments), got, len(want), want)
	}
	for i, w := range want {
		if comments[i].text != w {
			t.Fatalf("comment[%d] = %q, want %q", i, comments[i].text, w)
		}
	}

	// Also ensure full FormatSource round-trips cleanly with interpolated strings + comments
	fmtSrc := `// top comment
let paid = true
let name = "FML"
let s = $"Status={if paid then "PAID" else "DUE"} url=http://example.com/{name}" // real trailing
let after = s
after
`
	got := assertFormatIdempotentAndEvalEqual(t, fmtSrc)
	if strings.Index(got, "// real trailing") > strings.Index(got, "let after = s") {
		t.Fatalf("trailing comment after interpolated string was relocated:\n%s", got)
	}
}

func TestFormatPreservesUnderscoreShorthandAndStructEnd_ST14(t *testing.T) {
	t.Parallel()

	t.Run("underscore_shorthand_preserved", func(t *testing.T) {
		src := `type Vec2 = { X: int; Y: int }
let isPositive = (_ > 0: int -> bool)
let double = _ * 2
let xs = [1; 2; 3; 4] |> List.filter (_ > 1) |> List.map (_ * 2)
let ys = [{ X = 3; Y = 4 }; { X = 7; Y = 8 }] |> List.map _.X
(isPositive 5, double 6, xs, ys)
`
		got := assertFormatIdempotentAndEvalEqual(t, src)
		if strings.Contains(got, "__arg0") {
			t.Fatalf("formatter desugared _ shorthand to __arg0:\n%s", got)
		}
		for _, want := range []string{"_ > 0", "_ * 2", "_ > 1", "_.X"} {
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q preserved in formatted output, got:\n%s", want, got)
			}
		}
	})

	t.Run("struct_end_preserved", func(t *testing.T) {
		src := `module type VAL = sig
    val v : int
end
module A = struct
    let v = 10
    let dbl x = x * 2
end
module B : VAL = struct
    let v = 20
end
module Make (X: VAL) = struct
    let answer = X.v + 1
end
module C = Make(A)
A.dbl B.v + C.answer
`
		got := assertFormatIdempotentAndEvalEqual(t, src)
		for _, want := range []string{
			"module A = struct",
			"module B : VAL = struct",
			"module Make (X: VAL) = struct",
			"\nend",
		} {
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q preserved in formatted output, got:\n%s", want, got)
			}
		}
		// Ensure formatted output parses back cleanly as well
		if _, _, err := parser.ParseSource([]byte(got), nil); err != nil {
			t.Fatalf("formatted struct...end failed to re-parse: %v\n%s", err, got)
		}
	})
}
