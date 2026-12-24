package repl

import (
	"bytes"
	"strings"
	"testing"
)

func evalWP06(src string) (string, error) {
	var out bytes.Buffer
	return NewSession(&out).EvalLine(src)
}

func TestWP06_EndToEndAndFormatterCompatibility(t *testing.T) {
	t.Parallel()

	t.Run("first_class_option_and_result_constructors", func(t *testing.T) {
		src := `
let opts = List.map Some [1; 2; 3]
let oks = List.map Ok [10; 20]
let errs = List.map Error ["a"; "b"]
let piped = 42 |> Some
let wrap = Some
let poly = (wrap 7, wrap "hi")
let sumOpts =
    opts
    |> List.map (function | Some x -> x | None -> 0)
    |> List.fold (_ + _) 0
(sumOpts, List.length oks, List.length errs, piped, poly)
`
		got := assertFormatIdempotentAndEvalEqual(t, src)
		if strings.Contains(got, "__arg0") || strings.Contains(got, "__arg1") {
			t.Fatalf("formatter leaked synthetic placeholder param:\n%s", got)
		}
		if !strings.Contains(got, "List.map Some") || !strings.Contains(got, "_ + _") {
			t.Fatalf("formatter did not preserve Some or _ + _:\n%s", got)
		}
		val, err := evalWP06(src)
		if err != nil {
			t.Fatalf("eval error: %v", err)
		}
		if !strings.Contains(val, "= (6, 2, 2, Some(42), (Some(7), Some(hi)))") {
			t.Fatalf("unexpected eval result: %s", val)
		}
	})

	t.Run("rec_and_return_type_checked", func(t *testing.T) {
		badSrc := `
let rec isEven (n: int) : bool =
    if n == 0 then true else isOdd (n - 1)
and isOdd (n: int) : int =
    if n == 0 then false else isEven (n - 1)
isEven 4
`
		if _, err := evalWP06(badSrc); err == nil {
			t.Fatalf("expected type error when `and` return type `: int` mismatches bool body")
		}
	})

	t.Run("static_member_without_self_eval_and_format", func(t *testing.T) {
		src := `
type Box(v: int) =
    static member Make x = Box x
    static member Zero = 0
    member this.Get () = v
let b = Box.Make 42
b.Get () + Box.Zero
`
		got := assertFormatIdempotentAndEvalEqual(t, src)
		if !strings.Contains(got, "static member Make x =") || !strings.Contains(got, "static member Zero =") {
			t.Fatalf("formatter did not preserve static member without self:\n%s", got)
		}
		val, err := evalWP06(src)
		if err != nil {
			t.Fatalf("eval error: %v", err)
		}
		if !strings.HasSuffix(val, "= 42") {
			t.Fatalf("expected = 42, got %s", val)
		}
	})

	t.Run("multiline_obj_expr_and_offside_continuations", func(t *testing.T) {
		src := `
type ICalc =
    abstract member Eval : int -> int
let c = {
    new ICalc with
        member _.Eval x =
            let y = x + 1
            y * 2
}
let xs = 1 ::
    [2; 3]
let ys = xs @
    [4]
c.Eval 5 + List.length ys
`
		val, err := evalWP06(src)
		if err != nil {
			t.Fatalf("eval error: %v", err)
		}
		if !strings.HasSuffix(val, "= 16") {
			t.Fatalf("expected = 16, got %s", val)
		}
	})
}
