package parser

import (
	"testing"

	"fml/internal/lexer"
)

func FuzzLexerAndParser(f *testing.F) {
	seeds := []string{
		`let x = 42`,
		`let rec fact n = if n <= 1 then 1 else n * fact (n - 1)`,
		`type Point = { mutable x: int; y: float }`,
		`type Shape = Circle of float | Rect of float * float | Point`,
		`let describe s = match s with | Circle r when r > 0.0 -> $"r={r:0.00}" | _ -> "none"`,
		`exception Boom of string
try raise (Boom "x") with | Boom m -> m | :? System.Exception as e -> "err"`,
		`module type S = sig type t; val id : t -> t end
module F = functor (X: S) -> struct let run x = X.id x end`,
		`let scores = [1; 2; 3] |> List.filter (_ > 1) |> List.map (_ * 2)`,
		`let bump (?step: int) x = match step with | Some s -> x + s | None -> x + 1`,
		`let (a, b) = (1, 2)
let first :: rest = [1; 2; 3]`,
		`type IShow = abstract member Show : int -> string
type Box(v: int) =
    val mutable count : int
    member this.Get () = v + this.count`,
		`let (|Even|Odd|) n = if n % 2 == 0 then Even else Odd`,
		`let q = <@ 1 + 2 * 3 @>`,
		`$"nested {$"inner {1 + 2:0000}"} {{braces}}"`,
		`function | -1 -> "neg" | x & y -> "both" | Some v as whole -> "some"`,
		// Malformed / boundary seeds
		``,
		`   ` + "\t\n\r\n",
		`let x = "unterminated`,
		`let s = $"unterminated {1 +`,
		`(* unclosed (* nested comment`,
		`(((((((((([[[[[{{{{{`,
		`let a = 1.5e-3 + 2.0E+4`,
		"\xff\xfe\xfd let \x00 = 1",
	}
	for _, s := range seeds {
		f.Add([]byte(s))
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		// Guard extreme input sizes so pathological deep nesting does not blow test memory.
		if len(data) > 4096 {
			data = data[:4096]
		}
		l := lexer.New(data, nil)
		_ = l.ScanAll()
		l.Reset(data, false)
		_ = l.ScanAll()
		_, _, _ = ParseSource(data, nil)
	})
}
