package types

import (
	"os"
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
)

func FuzzTypeInfer(f *testing.F) {
	seeds := []string{
		// Basic let-polymorphism and recursion
		`let id x = x
let a = id 42
let b = id "ok"
(a, b)`,
		`let rec fact n = if n <= 1 then 1 else n * fact (n - 1)
fact 5`,
		// Occurs-check / self-application / infinite types
		`let f x = x x`,
		`let rec loop x = loop`,
		`let bad = fn x -> [x] :: x`,
		// Level clamping and value restriction
		`let mutable box = None
box <- Some 10
box <- Some "bad"`,
		`let outer x =
    let inner y = (x, y)
    (inner 1, inner "a")`,
		`let compose f g x = f (g x)
let inc x = x + 1
let dbl x = x * 2
compose inc dbl 21`,
		// Aerospace units of measure and dimensional algebra
		`[<Measure>] type kg
[<Measure>] type m
[<Measure>] type s
[<Measure>] type N
let g0 = 9.80665<m/s^2>
let exhaustVelocity (isp: float<s>) = isp * g0
let thrust (mdot: float<kg/s>) (ve: float<m/s>) = mdot * ve * 1.0<N*s^2/kg/m>
let sq (x: float<'u>) = x * x
thrust 285.0<kg/s> (exhaustVelocity 348.0<s>)`,
		`[<Measure>] type m
[<Measure>] type s
let bad = 1.0<m> + 1.0<s>`,
		// Modules, signatures, functors, and opaque types
		`module type S = sig
    type t
    val zero : t
    val add : t -> t -> t
end
module IntMonoid : S = struct
    type t = int
    let zero = 0
    let add a b = a + b
end
module Double = functor (M: S) -> struct
    let twice x = M.add x x
end
module D = Double(IntMonoid)
D.twice IntMonoid.zero`,
		// Records, updates, mutable fields, and type aliases (valid and cyclic)
		`type Waypoint = { East: float; North: float; mutable Alt: float }
let wp = { East = 0.0; North = 100.0; Alt = 500.0 }
wp.Alt <- 550.0
let wp2 = { wp with East = 25.0 }
wp2.East + wp2.Alt`,
		`type A = A list`,
		`type A = B
type B = A`,
		// ADTs, patterns, guards, active patterns, exhaustiveness, exceptions
		`type Corridor = Nominal | Caution of float | Abort of string * int
let (|High|Low|) x = if x > 100.0 then High else Low
let classify c =
    match c with
    | Nominal -> 0
    | Caution d when d > 50.0 -> 1
    | Caution _ -> 2
    | Abort (_, code) as full -> code
classify (Caution 75.0)`,
		`exception GuidanceFault of string
try
    raise (GuidanceFault "drift")
with
| GuidanceFault msg -> msg
| :? System.Exception as e -> "sys"`,
		// Computation expressions: async, seq, and custom builder
		`let workflow =
    async {
        let! a = async { return 20 }
        let! b = async { return 22 }
        return a + b
    }
Async.runSync workflow`,
		`let nums =
    seq {
        yield 1
        yield! [2; 3]
    }
Seq.toList nums`,
		`type MaybeBuilder = {
    Bind: option<'a> * ('a -> option<'b>) -> option<'b>
    Return: 'a -> option<'a>
}
let maybe = {
    Bind = fn (m, f) -> match m with | Some v -> f v | None -> None
    Return = fn x -> Some x
}
maybe {
    let! x = Some 10
    let! y = Some 32
    return x + y
}`,
		// OOP: interfaces, classes, inheritance, overrides
		`type ISensor =
    abstract member Read : unit -> int
type Altimeter(baseAlt: int) =
    val mutable offset : int
    member this.Read () = baseAlt + this.offset
let a = Altimeter(100)
a.Read ()`,
		// Type providers (served via synthetic in-memory ReadFile)
		`type Svc = JsonProvider<"service.json">
type Metrics = CsvProvider<"metrics.csv">
type Cfg = EnvProvider<".env">`,
		// Quotations, placeholder lambdas, optional/labeled params
		`let q = <@ 1 + 2 * 3 @>
let xs = [1; 2; 3] |> List.filter (_ > 1) |> List.map (_ * 2)
let step (?delta: int) x = match delta with | Some d -> x + d | None -> x + 1
(q, xs, step 41)`,
		// Malformed / adversarial inputs
		``,
		`let =`,
		`match with | ->`,
		`((((((((((fn x -> x))))))))))`,
		`let f a b c d e = a b c d e in f f f f f`,
	}

	for _, s := range seeds {
		f.Add([]byte(s))
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 4096 {
			data = data[:4096]
		}
		p, root, _ := parser.ParseSource(data, nil)
		if p == nil || p.Arena == nil || root == ast.NoNode {
			return
		}
		chk := NewChecker(p.Arena, nil)
		chk.AttachSource(p.Source(), p.Tokens())
		// Prevent fuzz inputs from touching the real filesystem via type providers.
		chk.ReadFile = func(path string) ([]byte, error) {
			switch {
			case strings.HasSuffix(path, ".json"):
				return []byte(`{"host":"localhost","port":8080,"ok":true}`), nil
			case strings.HasSuffix(path, ".csv"):
				return []byte("id,value,ok\n1,2.5,true\n"), nil
			case strings.HasSuffix(path, ".env"):
				return []byte("PORT=8080\nDEBUG=true\n"), nil
			default:
				return nil, os.ErrNotExist
			}
		}
		_, _ = chk.Infer(root)
	})
}
