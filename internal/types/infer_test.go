package types

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/token"
)

func TestAlgorithmW(t *testing.T) {
	t.Parallel()
	// 1. Polymorphic let, recursive let rec, curried pipelines
	src := []byte(`
let identity x = x
let a = identity 42
let b = identity "hello"
let rec fact n = if n <= 1 then 1 else n * fact (n - 1)
let add x y = x + y
let res = 10 |> add 5
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	if err != nil {
		t.Fatalf("Algorithm W inference failed: %v", err)
	}
	if chk.Types.Find(ty) != TypeInt {
		t.Fatalf("expected final expression type int, got %s", chk.Types.Format(ty))
	}

	// 2. Value Restriction: `let mutable` must remain monomorphic and reject conflicting uses
	unsoundSrc := []byte(`
let mutable box = None
box <- Some 10
box <- Some "unsound"
`)
	p2, root2, err := parser.ParseSource(unsoundSrc, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk2 := NewChecker(p2.Arena, nil)
	if _, err := chk2.Infer(root2); err == nil {
		t.Fatalf("expected Value Restriction to reject polymorphic mutation on `let mutable box = None`")
	}

	// 3. Reject mutation of immutable `let` binding
	immutSrc := []byte(`
let x = 10
x <- 20
`)
	p3, root3, err := parser.ParseSource(immutSrc, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk3 := NewChecker(p3.Arena, nil)
	if _, err := chk3.Infer(root3); err == nil {
		t.Fatalf("expected error mutating immutable binding x")
	}
}

func TestTransparentTypeAliases(t *testing.T) {
	t.Parallel()
	// 1. Simple, tuple, function, parameterized, and nested type aliases + module-qualified aliases
	src := []byte(`
type UserID = string
type Milliseconds = int
type Point = float * float
type Transform = Point -> Point
type Predicate<'a> = 'a -> bool
type AsyncResult<'a> = Async<Result<'a, string>>

module M =
    type ID = int

let origin: Point = (0.0, 0.0)
let translate (dx: float) (dy: float) : Transform =
    fn (x, y) -> (x + dx, y + dy)
let isSeniorUser: Predicate<int> =
    fn age -> age >= 65
let getUser (id: UserID) : AsyncResult<string> =
    async { return Ok ("User:" ^ id) }
let modId (x: M.ID) : int = x + 1
modId 41
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	if err != nil {
		t.Fatalf("type alias inference failed: %v", err)
	}
	if chk.Types.Find(ty) != TypeInt {
		t.Fatalf("expected final expression type int, got %s", chk.Types.Format(ty))
	}

	// 2. Direct self-referential cycle detection: `type A = A list`
	cycle1 := []byte(`
type A = A list
`)
	pC1, rC1, err := parser.ParseSource(cycle1, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chkC1 := NewChecker(pC1.Arena, nil)
	if _, err := chkC1.Infer(rC1); err == nil {
		t.Fatalf("expected cycle error for self-referential alias `type A = A list`")
	}

	// 3. Mutually cyclic aliases: `type A = B` and `type B = A`
	cycle2 := []byte(`
type A = B
type B = A
`)
	pC2, rC2, err := parser.ParseSource(cycle2, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chkC2 := NewChecker(pC2.Arena, nil)
	if _, err := chkC2.Infer(rC2); err == nil {
		t.Fatalf("expected cycle error for mutually recursive aliases `type A = B; type B = A`")
	}
}

func TestGeneralizedPatternDestructuringInferenceAndRefutability(t *testing.T) {
	t.Parallel()
	// 1. Irrefutable patterns (record, nested record, tuple, single-case DU) produce 0 warnings
	irrefutableSrc := []byte(`
type CityInfo = { City: string }
type User = { Name: string; Age: int; Address: CityInfo }
type Pt = { X: int; Y: int }
type UserID = UserID of int

let u = { Name = "Alice"; Age = 30; Address = { City = "NYC" } }
let { Name = name; Age = age; Address = { City = city } } = u
let getDistSq { X = x1; Y = y1 } { X = x2; Y = y2 } =
    (x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1)
let UserID uid = UserID 42
let d = getDistSq { X = 1; Y = 2 } { X = 4; Y = 6 }
d + age + uid
`)
	p1, r1, err := parser.ParseSource(irrefutableSrc, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk1 := NewChecker(p1.Arena, nil)
	ty1, err := chk1.Infer(r1)
	if err != nil {
		t.Fatalf("inference failed: %v", err)
	}
	if chk1.Types.Find(ty1) != TypeInt {
		t.Fatalf("expected TypeInt, got %s", chk1.Types.Format(ty1))
	}
	if len(chk1.Warnings) != 0 {
		t.Fatalf("expected 0 refutability warnings on irrefutable patterns, got %v", chk1.Warnings)
	}

	// 2. Refutable patterns (list cons, list elements, Option Some) typecheck and emit refutability warnings
	refutableSrc := []byte(`
let head :: tail = [10; 20; 30]
let [first; second; third] = [1; 2; 3]
let Some score = Some 50
head + first + second + third + score
`)
	p2, r2, err := parser.ParseSource(refutableSrc, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk2 := NewChecker(p2.Arena, nil)
	ty2, err := chk2.Infer(r2)
	if err != nil {
		t.Fatalf("inference failed: %v", err)
	}
	if chk2.Types.Find(ty2) != TypeInt {
		t.Fatalf("expected TypeInt, got %s", chk2.Types.Format(ty2))
	}
	if len(chk2.Warnings) != 3 {
		t.Fatalf("expected 3 refutability warnings, got %d (%v)", len(chk2.Warnings), chk2.Warnings)
	}
}

func TestTypedExceptionsInference(t *testing.T) {
	t.Parallel()
	src := []byte(`
exception EmptyStack
exception NotFound of string
exception HttpError of int * string
exception ValidationFailed of string list

let fetchAccount id =
    if id == 0 then raise (NotFound "Account 0")
    elif id < 0 then raise (ValidationFailed ["ID must be positive"])
    elif id == 999 then raise EmptyStack
    else "ok"

let safeFetch id =
    try
        fetchAccount id
    with
    | NotFound msg -> msg
    | HttpError (status, body) when status == 404 -> body
    | HttpError (status, _) -> string status
    | ValidationFailed errs -> String.join ", " errs
    | EmptyStack -> "empty"
    | Failure msg -> msg
    | _ -> "unexpected"

safeFetch 1
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	if err != nil {
		t.Fatalf("typed exception inference failed: %v", err)
	}
	if chk.Types.Find(ty) != TypeString {
		t.Fatalf("expected TypeString, got %s", chk.Types.Format(ty))
	}

	// Type mismatch in exception handler arm body must fail
	badBodySrc := []byte(`
exception NotFound of string
try
    "ok"
with
| NotFound _ -> 42
`)
	pBad, rBad, err := parser.ParseSource(badBodySrc, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	if _, err := NewChecker(pBad.Arena, nil).Infer(rBad); err == nil {
		t.Fatalf("expected type mismatch error when try body is string and with arm returns int")
	}

	// Non-exception DU constructor in try...with arm must fail
	badPatSrc := []byte(`
type Color = Red | Blue
try
    1
with
| Red -> 2
`)
	pPat, rPat, err := parser.ParseSource(badPatSrc, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	if _, err := NewChecker(pPat.Arena, nil).Infer(rPat); err == nil {
		t.Fatalf("expected type error when matching non-exn constructor in try...with")
	}
}

func TestInterpolatedStringInference(t *testing.T) {
	t.Parallel()
	src := []byte(`
type Order = { Id: int; Customer: string; TotalAmount: float; IsPaid: bool }
let renderOrder (order: Order) =
    $"Order #{order.Id} for {order.Customer}: ${order.TotalAmount:0.00} ({if order.IsPaid then "PAID" else "PENDING"})"
renderOrder { Id = 7; Customer = "Alice"; TotalAmount = 42.5; IsPaid = true }
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	if err != nil {
		t.Fatalf("interpolated string inference failed: %v", err)
	}
	if chk.Types.Find(ty) != TypeString {
		t.Fatalf("expected TypeString, got %s", chk.Types.Format(ty))
	}

	// Applying numeric format specifier to a string must fail type checking
	badFmt := []byte(`
let name = "Alice"
$"Bad: {name:0.00}"
`)
	pBad, rBad, err := parser.ParseSource(badFmt, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	if _, err := NewChecker(pBad.Arena, nil).Infer(rBad); err == nil {
		t.Fatalf("expected format specifier type error for string with :0.00")
	}
}

func TestPhase3DictStringBuilderAndChanInference(t *testing.T) {
	t.Parallel()
	src := []byte(`
let d: Dict<string, int> = Dict.create 16
Dict.add d "hits" 1
let hits: int = Dict.tryFind d "hits" |> Option.defaultValue 0
let m: Map<string, int> = Dict.toMap d

let sb: StringBuilder = StringBuilder.create ()
StringBuilder.append sb "hello"
StringBuilder.appendLine sb "!"
let text: string = StringBuilder.toString sb

let ch: Chan<int> = Chan.create 4
Chan.send ch hits
let msg: string =
    Chan.select [
        Chan.onReceive ch (fn n -> $"got {n}");
        Chan.onTimeout 100 (fn () -> "timeout");
        Chan.onDefault (fn () -> "none")
    ]
(text, msg, Map.count m)
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	if err != nil {
		t.Fatalf("Phase 3 inference failed: %v", err)
	}
	if got := chk.Types.Format(ty); got != "(string * string * int)" {
		t.Fatalf("expected (string * string * int), got %s", got)
	}

	// Value restriction must prevent mixing key/value types on a mutable Dict
	badDict := []byte(`
let d = Dict.create 8
Dict.add d "k" 1
Dict.add d 42 2
`)
	pBD, rBD, err := parser.ParseSource(badDict, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	if _, err := NewChecker(pBD.Arena, nil).Infer(rBD); err == nil {
		t.Fatalf("expected type error when inserting int key into Dict<string, int>")
	}

	// Mixing element types on a Chan must fail type checking
	badChan := []byte(`
let ch = Chan.create 4
Chan.send ch 10
Chan.send ch "oops"
`)
	pBC, rBC, err := parser.ParseSource(badChan, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	if _, err := NewChecker(pBC.Arena, nil).Infer(rBC); err == nil {
		t.Fatalf("expected type error when sending string on Chan<int>")
	}

	// Mismatched handler return types in Chan.select must fail type checking
	badSelect := []byte(`
let ch = Chan.create 4
Chan.select [
    Chan.onReceive ch (fn (n: int) -> n + 1);
    Chan.onTimeout 50 (fn () -> "string-mismatch")
]
`)
	pBS, rBS, err := parser.ParseSource(badSelect, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	if _, err := NewChecker(pBS.Arena, nil).Infer(rBS); err == nil {
		t.Fatalf("expected type error when Chan.select branches return int vs string")
	}
}

func TestMutableRecordFieldTypeChecking(t *testing.T) {
	t.Parallel()
	// 1. Valid direct, polymorphic, and sealed-module mutable record field updates
	goodSrc := []byte(`
type Counter = { mutable count: int; label: string }
let bump c n = c.count <- c.count + n
let c = { count = 0; label = "hits" }
c.count <- 5
bump c 3

module type COUNTER = sig
    type t
    val create : unit -> t
    val increment : t -> int -> unit
    val read : t -> int
end

module ModCounter : COUNTER =
    type t = { mutable count: int }
    let validateStep step = if step <= 0 then 1 else step
    let create () = { count = 0 }
    let increment c step = c.count <- c.count + (validateStep step)
    let read c = c.count

let mc = ModCounter.create ()
ModCounter.increment mc 4
ModCounter.read mc
`)
	p, root, err := parser.ParseSource(goodSrc, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	if err != nil {
		t.Fatalf("expected valid mutable record program to type-check, got: %v", err)
	}
	if got := chk.Types.Format(ty); got != "int" {
		t.Fatalf("expected int, got %s", got)
	}

	// 2. Reject mutating immutable nominal record field
	badCases := []struct {
		name string
		src  string
	}{
		{
			name: "immutable nominal field",
			src: `
type Point = { x: int; y: int }
let p = { x = 1; y = 2 }
p.x <- 10
`,
		},
		{
			name: "immutable field alongside mutable field",
			src: `
type Counter = { mutable count: int; label: string }
let c = { count = 0; label = "a" }
c.label <- "b"
`,
		},
		{
			name: "anonymous record field is immutable",
			src: `
let r = { a = 1; b = 2 }
r.a <- 99
`,
		},
		{
			name: "polymorphic mutator called on immutable record",
			src: `
type ReadOnly = { count: int }
let bump c = c.count <- c.count + 1
let r = { count = 0 }
bump r
`,
		},
		{
			name: "type mismatch on mutable field assignment",
			src: `
type Counter = { mutable count: int }
let c = { count = 0 }
c.count <- "not-an-int"
`,
		},
		{
			name: "mutating field on sealed abstract type",
			src: `
module type COUNTER = sig
    type t
    val create : unit -> t
end
module Counter : COUNTER =
    type t = { mutable count: int }
    let create () = { count = 0 }
let c = Counter.create ()
c.count <- 10
`,
		},
		{
			name: "signature mismatch on field mutability",
			src: `
module type S = sig
    type t = { mutable count: int }
end
module M : S =
    type t = { count: int }
`,
		},
	}

	for _, tc := range badCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			pBad, rBad, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("%s: parse failed: %v", tc.name, err)
			}
			if _, err := NewChecker(pBad.Arena, nil).Infer(rBad); err == nil {
				t.Fatalf("%s: expected type error, got nil", tc.name)
			}
		})
	}
}

func TestInferJSONValueTypeAllVariants(t *testing.T) {
	t.Parallel()
	arena := ast.NewArena(32, 32, nil)
	chk := NewChecker(arena, nil)

	if got := chk.inferJSONValueType("n", json.Number("42")); got != TypeInt {
		t.Fatalf("json.Number int -> %s", chk.Types.Format(got))
	}
	if got := chk.inferJSONValueType("f", json.Number("3.14")); got != TypeFloat {
		t.Fatalf("json.Number float -> %s", chk.Types.Format(got))
	}
	if got := chk.inferJSONValueType("f64", float64(2.5)); got != TypeFloat {
		t.Fatalf("float64 -> %s", chk.Types.Format(got))
	}
	if got := chk.inferJSONValueType("s", "hello"); got != TypeString {
		t.Fatalf("string -> %s", chk.Types.Format(got))
	}
	if got := chk.inferJSONValueType("b", true); got != TypeBool {
		t.Fatalf("bool -> %s", chk.Types.Format(got))
	}
	nonEmptyList := chk.inferJSONValueType("arr", []any{json.Number("1")})
	if chk.Types.Nodes[chk.Types.Find(nonEmptyList)].Kind != TyList {
		t.Fatalf("expected TyList for non-empty array, got %s", chk.Types.Format(nonEmptyList))
	}
	emptyList := chk.inferJSONValueType("empty", []any{})
	if chk.Types.Nodes[chk.Types.Find(emptyList)].Kind != TyList {
		t.Fatalf("expected TyList for empty array, got %s", chk.Types.Format(emptyList))
	}
	objTy := chk.inferJSONValueType("obj", map[string]any{"k": "v"})
	if chk.Types.Nodes[chk.Types.Find(objTy)].Kind != TyRecord {
		t.Fatalf("expected TyRecord for object, got %s", chk.Types.Format(objTy))
	}
	nullTy := chk.inferJSONValueType("null", nil)
	if chk.Types.Nodes[chk.Types.Find(nullTy)].Kind != TyOption {
		t.Fatalf("expected TyOption for nil/default JSON value, got %s", chk.Types.Format(nullTy))
	}
}

func TestSemanticsOptimizationsInvariants(t *testing.T) {
	// 1. Rémy level soundness: outer lambda param x must NOT generalize inside inner let y = x
	badOuterGen := `
let f x =
    let y = x
    (y + 1, String.length y)
`
	p, root, err := parser.ParseSource([]byte(badOuterGen), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err == nil {
		t.Fatalf("expected type error: outer lambda param x must not generalize inside inner let")
	}

	// 2. Polymorphic inner let DOES generalize its own fresh vars
	goodInnerGen := `
let f x =
    let id2 a = a
    (id2 x, id2 42, id2 "ok")
`
	p2, root2, err := parser.ParseSource([]byte(goodInnerGen), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk2 := NewChecker(p2.Arena, nil)
	if _, err := chk2.Infer(root2); err != nil {
		t.Fatalf("expected valid polymorphic inner let, got: %v", err)
	}

	// 3. Record field access does not pollute StringTable with "p.x"
	recSrc := `
type Point = { x: float; y: float }
let dist a b = (a.x - b.x) + (a.y - b.y)
`
	p3, root3, err := parser.ParseSource([]byte(recSrc), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk3 := NewChecker(p3.Arena, nil)
	if _, err := chk3.Infer(root3); err != nil {
		t.Fatalf("infer error: %v", err)
	}
	if _, leaked := p3.Arena.Strings.Lookup([]byte("a.x")); leaked {
		t.Fatalf("record field access a.x should not intern into StringTable")
	}

	// 4. Measure cancellation fast path returns 0 with 0 allocs
	ta := NewTypeArena(64, nil)
	m := ta.AddMeasure([]MeasureTerm{{Unit: ta.Strings.InternString("m"), Exp: 1}})
	if got := ta.MultiplyMeasures(m, m, true); got != 0 {
		t.Fatalf("expected m / m = 0, got %d", got)
	}
	allocs := testing.AllocsPerRun(50, func() {
		_ = ta.MultiplyMeasures(m, m, false)
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs on cached MultiplyMeasures hit, got %v", allocs)
	}
}

func TestStdlibSignaturesAndStrictLookup(t *testing.T) {
	t.Parallel()

	// 1. Valid usages of newly typed stdlib modules + failwith / List.reduce / Option.get
	validCases := []struct {
		name string
		src  string
	}{
		{"format_valid", `let d = Format.group (Format.cat (Format.text "a") (Format.nest 2 Format.line))` + "\n" + `Format.pretty 80 d`},
		{"mailbox_reply_valid", `
let w = Mailbox.Start (fn inbox ->
    let req = Mailbox.Receive inbox
    let v = fst req
    let ch = snd req
    ReplyChannel.Reply ch (v + 1)
)
Mailbox.Post w 1
Mailbox.PostAndAsyncReply w 41
`},
		{"quote_valid", `let q = <@ 1 + 2 @>` + "\n" + `let _s : string = Quote.toString q` + "\n" + `let v : int = Quote.eval q` + "\n" + `v`},
		{"csv_env_valid", `let _rows = Csv.decode "a,b\n1,2"` + "\n" + `let _env = Env.decode "X=1"` + "\n" + `()`},
		{"failwith_and_reduce_get", `
let x = if false then failwith "boom" else List.reduce (fn a b -> a + b) [1; 2; 3]
x + Option.get (Some 36)
`},
		{"module_alias", `
module A =
    let inc x = x + 1
module B = A
B.inc 41
`},
	}
	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("expected valid typecheck, got: %v", err)
			}
		})
	}

	// 2. Invalid usages that MUST be rejected statically
	invalidCases := []struct {
		name    string
		src     string
		wantSub string
	}{
		{"unbound_ident", `let x = totallyUndefinedVar + 1`, `unbound identifier "totallyUndefinedVar"`},
		{"typoed_stdlib_call", `List.mapp (fn x -> x + 1) [1; 2]`, `module "List" has no member "mapp"`},
		{"unknown_module", `NoSuchModule.foo 1`, `unbound identifier "NoSuchModule"`},
		{"non_record_field_int", `(42).noSuchField`, `has no field or member "noSuchField"`},
		{"non_record_field_string", `"hello".nope`, `has no field or member "nope"`},
		{"non_record_field_list", `[1; 2].foo`, `has no field or member "foo"`},
		{"format_pretty_bad_args", `Format.pretty "not_int" 123`, `cannot unify`},
		{"quote_toString_bad_arg", `Quote.toString 42`, `cannot unify`},
		{"mailbox_post_bad_actor", `Mailbox.Post 123 "msg"`, `cannot unify`},
		{"csv_decode_bad_arg", `Csv.decode 42`, `cannot unify`},
		{"env_decode_bad_arg", `Env.decode 42`, `cannot unify`},
		{"http_serve_bad_addr", `Http.serve 42 (fn req -> "ok")`, `cannot unify`},
		{"http_serve_bad_handler", `Http.serve "127.0.0.1:0" 42`, `cannot unify`},
		{"http_serve_url_not_int", `let use s = Http.serve "127.0.0.1:0" (fn req -> "ok")` + "\n" + `s.url + 1`, `cannot unify`},
		{"http_serve_stop_bad_arg", `let use s = Http.serve "127.0.0.1:0" (fn req -> "ok")` + "\n" + `s.stop 42`, `cannot unify`},
		{"http_serve_unknown_field", `let use s = Http.serve "127.0.0.1:0" (fn req -> "ok")` + "\n" + `s.unknownField`, `has no field 'unknownField'`},
	}
	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error containing %q, got nil", tc.wantSub)
			} else if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("expected error containing %q, got: %v", tc.wantSub, err)
			}
		})
	}
}

func TestPolymorphicRecordsDUsAndSharedFields(t *testing.T) {
	t.Parallel()
	validCases := []struct {
		name     string
		src      string
		wantType string
	}{
		{
			name: "generic_record_dual_instantiation",
			src: `
type Box<'a> = { Value: 'a }
let b1 = { Value = 42 }
let b2 = { Value = "hello" }
let unbox (b: Box<'a>) : 'a = b.Value
let unboxPoly b = b.Value
let b3 = { b1 with Value = 99 }
let x = unbox b1 + unboxPoly b3
let y = unbox b2 ^ unboxPoly b2
(x, y)
`,
			wantType: "(int * string)",
		},
		{
			name: "generic_record_pattern_and_recursive",
			src: `
type Node<'a> = { Val: 'a; Next: Node<'a> option }
let n1 = { Val = 1; Next = None }
let n2 = { Val = 2; Next = Some n1 }
let s1 = { Val = "hi"; Next = None }
let v = match n2.Next with
    | Some { Val = inner } -> inner + n2.Val
    | None -> 0
(v, s1.Val)
`,
			wantType: "(int * string)",
		},
		{
			name: "generic_du_tree_dual_instantiation",
			src: `
type Tree<'a> =
    | Leaf
    | Node of 'a * Tree<'a> * Tree<'a>
let tInt = Node (1, Leaf, Node (2, Leaf, Leaf))
let tStr = Node ("a", Leaf, Node ("b", Leaf, Leaf))
let rec size t =
    match t with
    | Leaf -> 0
    | Node (_, l, r) -> 1 + size l + size r
size tInt + size tStr
`,
			wantType: "int",
		},
		{
			name: "generic_du_multi_param_either",
			src: `
type Either<'a, 'b> =
    | Left of 'a
    | Right of 'b
let e1 : Either<int, string> = Left 10
let e2 : Either<int, string> = Right "ok"
let e3 : Either<bool, float> = Left true
let f (e: Either<int, string>) =
    match e with
    | Left n -> n + 1
    | Right s -> String.length s
(f e1 + f e2, match e3 with | Left b -> b | Right _ -> false)
`,
			wantType: "(int * bool)",
		},
		{
			name: "shared_record_field_disambiguation",
			src: `
type A = { X: int }
type B = { X: string }
let a = { X = 1 }
let b = { X = "hi" }
let getX r = r.X
let a2 = { a with X = 2 }
let b2 = { b with X = "bye" }
let vA = match a2 with | { X = x } -> x + getX a
let vB = match b2 with | { X = s } -> s ^ getX b
(vA, vB)
`,
			wantType: "(int * string)",
		},
		{
			name: "shared_record_field_identical_types_annotated",
			src: `
type P1 = { X: int }
type P2 = { X: int }
let p1 = ({ X = 1 } : P1)
let p2 = ({ X = 2 } : P2)
let takeP1 (p: P1) = p.X
let takeP2 (p: P2) = p.X
takeP1 p1 + takeP2 p2
`,
			wantType: "int",
		},
	}

	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			ty, err := chk.Infer(root)
			if err != nil {
				t.Fatalf("unexpected type error: %v", err)
			}
			got := chk.Types.Format(ty)
			if got != tc.wantType {
				t.Fatalf("expected type %s, got %s", tc.wantType, got)
			}
		})
	}

	invalidCases := []struct {
		name    string
		src     string
		wantSub string
	}{
		{
			name: "generic_record_type_mismatch",
			src: `
type Box<'a> = { Value: 'a }
let b : Box<int> = { Value = "nope" }
`,
			wantSub: "cannot unify",
		},
		{
			name: "generic_du_heterogeneous_tree",
			src: `
type Tree<'a> =
    | Leaf
    | Node of 'a * Tree<'a> * Tree<'a>
let bad = Node (1, Leaf, Node ("oops", Leaf, Leaf))
`,
			wantSub: "cannot unify",
		},
		{
			name: "generic_du_non_exhaustive",
			src: `
type Tree<'a> =
    | Leaf
    | Node of 'a * Tree<'a> * Tree<'a>
let t = Node (1, Leaf, Leaf)
match t with
| Node (x, _, _) -> x
`,
			wantSub: "non-exhaustive",
		},
		{
			name: "shared_record_nominal_mismatch",
			src: `
type P1 = { X: int }
type P2 = { X: int }
let p1 = ({ X = 1 } : P1)
let takeP2 (p: P2) = p.X
takeP2 p1
`,
			wantSub: "nominal type mismatch",
		},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error containing %q, got nil", tc.wantSub)
			} else if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("expected error containing %q, got: %v", tc.wantSub, err)
			}
		})
	}
}

func TestOOPProvidersExtMethodsOptionalTypeTestAndParityUnit(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	csvFile := filepath.Join(dir, "sample.csv")
	envFile := filepath.Join(dir, "sample.env")
	jsonFile := filepath.Join(dir, "sample.json")
	if err := os.WriteFile(csvFile, []byte("name,count,rate,active\nalpha,10,2.5,true\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(envFile, []byte("# comment\nHOST=localhost\nPORT=8080\nDEBUG=true\nRATIO=1.5\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(jsonFile, []byte(`{"host":"127.0.0.1","port":9000,"ok":true,"ratio":1.25,"tags":["a"],"nested":{"k":1}}`), 0o600); err != nil {
		t.Fatal(err)
	}

	src := `
type IPrintable =
    abstract member Format : unit -> string

type Base(id: int) =
    member this.Id () = id

type Widget(name: string) =
    inherit Base(1)
    val mutable count : int
    static member Widget.DefaultName () = "widget"
    member this.Label () = name
    member this.Bump (d: int) = count <- count + d

let obj = { new IPrintable with member _.Format () = "ok" }
let objStr = obj.Format ()

type System.Int32 with
    member this.IsEven () = this % 2 == 0

let evenFlag = (42).IsEven ()

type CsvData = CsvProvider<"sample.csv">
type EnvData = EnvProvider<"sample.env">
type JsonData = JsonProvider<"sample.json">
type InlineCsv = CsvProvider<"k,v\na,42">
type InlineEnv = EnvProvider<"A=1\nB=false\nC=2.5\nD=txt">
type InlineJson = JsonProvider<"{\"x\":1,\"y\":true}">

let cRows = CsvData.Sample
let eCfg = EnvData.Sample
let jCfg = JsonData.Sample
let _ic = InlineCsv.Sample
let _ie = InlineEnv.Sample
let _ij = InlineJson.Sample

// Optional parameter direct, wrapped, and omitted default calls
let greet (?prefix: string) (name: string) =
    match prefix with
    | Some p -> p ^ name
    | None -> name

let g1 = greet (Some "Dr. ") "Ada"
let g2 = greet "Ms. " "Grace"
let g3 = greet () "Alan"

// Type-test patterns (:? exn, :? CustomExn, :? int)
exception CustomBoom of string
let handleExn (e: exn) =
    match e with
    | :? CustomBoom -> 1
    | :? exn -> 2

let checkInt (n: int) =
    match n with
    | :? int -> 1

// Interpolated string format specifiers
let fmtStr = $"d={42:d}, x={255:x}, pad={42:0000}, dec={3.14:0.00}, f={3.14:.2f}, s={"hi":%s}"

// Lazy seq with for/while/yield/yield!
let s = seq {
    for i = 1 to 3 do
        yield i
    yield! [4; 5]
}

// Mutually recursive types + parameterized active patterns + array patterns + & patterns
type AstExpr =
    | ALit of int
    | ABind of AstBind
and AstBind = { Name: string; Val: AstExpr }

let (|DivBy|_|) d n = if n % d == 0 then Some (n / d) else None
let (|PairMatch|_|) pair n = if n == fst pair + snd pair then Some n else None
let (|ListArg|_|) xs n = if List.length xs == n then Some n else None
let (|ArrArg|_|) arr n = if Array.length arr == n then Some n else None

let testPats n arr r =
    let a =
        match n with
        | DivBy 3 q -> q
        | PairMatch (1, 2) v -> v
        | ListArg [1; 2] v -> v
        | ArrArg [| 1; 2 |] v -> v
        | _ -> 0
    let b =
        match arr with
        | [| x; y |] -> x + y
        | _ -> 0
    let c =
        match r with
        | { Name = n1 } & { Val = ALit v1 } -> String.length n1 + v1
        | _ -> 0
    a + b + c

// Large polymorphic tuple (>8 type vars) to exercise smallSubst overflow
let bigTuple a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)
let bt = bigTuple 1 2 3 4 5 6 7 8 9 10

let w = Widget("demo")
let res = (w.Label (), Widget.DefaultName (), objStr, evenFlag, cRows, eCfg.PORT, jCfg.port, g1, g2, g3, handleExn, checkInt, fmtStr, s, testPats, bt)
1
`
	p, root, err := parser.ParseSourceInDir([]byte(src), dir, nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	chk.BaseDir = dir
	chk.AttachSource(p.Source(), p.Tokens())
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}

	// Verify TypeArena helpers directly (OccursIn, ClampLevel, GetTypeTestKind, GetOptionalCall, GetExtMethodCall)
	tv1 := chk.Types.FreshVar()
	listTv1 := chk.Types.Add(TypeNode{Kind: TyList, Left: uint32(tv1)})
	if !chk.Types.OccursIn(tv1, listTv1) {
		t.Fatalf("expected OccursIn(tv1, list<tv1>) = true")
	}
	chk.Types.ClampLevel(listTv1, 1)
	if len(chk.Types.TypeTestKinds) == 0 || len(chk.Types.OptionalCalls) == 0 || len(chk.Types.ExtMethodCalls) == 0 {
		t.Fatalf("expected TypeTestKinds, OptionalCalls, and ExtMethodCalls to be populated")
	}
	for nid := range chk.Types.TypeTestKinds {
		if _, ok := chk.Types.GetTypeTestKind(nid); !ok {
			t.Fatalf("GetTypeTestKind missing recorded node")
		}
	}
	for nid := range chk.Types.OptionalCalls {
		_ = chk.Types.GetOptionalCall(nid)
	}
	for nid := range chk.Types.ExtMethodCalls {
		if _, ok := chk.Types.GetExtMethodCall(nid); !ok {
			t.Fatalf("GetExtMethodCall missing recorded node")
		}
	}

	// Verify provider error paths & bad format specifiers
	badCases := []string{
		`type MissingCsv = CsvProvider<"no_such.csv">`,
		`type MissingEnv = EnvProvider<"no_such.env">`,
		`type MissingJson = JsonProvider<"no_such.json">`,
		`type BadProv = UnknownProvider<"x">`,
		`let s = $"{"text":d}"`,
		`let s = $"{"text":f}"`,
		`let s = $"{"text":0.00}"`,
		`let s = $"{"text":0000}"`,
		`let s = $"{42:z}"`,
	}
	for _, bad := range badCases {
		bp, broot, err := parser.ParseSourceInDir([]byte(bad), dir, nil)
		if err != nil {
			t.Fatalf("parse bad case %q failed: %v", bad, err)
		}
		bchk := NewChecker(bp.Arena, nil)
		bchk.BaseDir = dir
		if _, err := bchk.Infer(broot); err == nil {
			t.Fatalf("expected error for %q, got nil", bad)
		}
	}

	// Direct unit coverage for typesCompatible across all TypeKinds
	ta := chk.Types
	lInt := ta.Add(TypeNode{Kind: TyList, Left: uint32(TypeInt)})
	lStr := ta.Add(TypeNode{Kind: TyList, Left: uint32(TypeString)})
	arrInt := ta.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeInt), Right: uint32(TypeBool)})
	arrStr := ta.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(TypeBool)})
	arrIntStr := ta.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeInt), Right: uint32(TypeString)})
	ts1, tc1 := ta.AddExtra([]TypeID{TypeInt, TypeBool})
	ts2, tc2 := ta.AddExtra([]TypeID{TypeInt, TypeString})
	ts3, tc3 := ta.AddExtra([]TypeID{TypeInt})
	tup1 := ta.Add(TypeNode{Kind: TyTuple, Left: ts1, Right: tc1})
	tup2 := ta.Add(TypeNode{Kind: TyTuple, Left: ts2, Right: tc2})
	tup3 := ta.Add(TypeNode{Kind: TyTuple, Left: ts3, Right: tc3})
	kgID := ta.AddMeasure([]MeasureTerm{{Unit: p.Arena.Strings.InternString("kg"), Exp: 1}})
	mFloat := ta.MakeMeasureType(TypeFloat, kgID)
	mInt := ta.MakeMeasureType(TypeInt, kgID)
	adtA := ta.Add(TypeNode{Kind: TyADT, Name: p.Arena.Strings.InternString("AdtA"), Left: ts3, Right: tc3})
	adtB := ta.Add(TypeNode{Kind: TyADT, Name: p.Arena.Strings.InternString("AdtB"), Left: ts3, Right: tc3})
	adtA2 := ta.Add(TypeNode{Kind: TyADT, Name: p.Arena.Strings.InternString("AdtA"), Left: ts1, Right: tc1})
	adtAStr := ta.Add(TypeNode{Kind: TyADT, Name: p.Arena.Strings.InternString("AdtA"), Left: ts2, Right: 1})
	compatPairs := []struct {
		a, b   TypeID
		wantOK bool
	}{
		{TypeInt, TypeInt, true},
		{TypeInt, TypeString, false},
		{TypeInt, ta.FreshVar(), true},
		{lInt, lInt, true},
		{lInt, lStr, false},
		{arrInt, arrInt, true},
		{arrInt, arrStr, false},
		{arrInt, arrIntStr, false},
		{tup1, tup1, true},
		{tup1, tup2, false},
		{tup1, tup3, false},
		{mFloat, mFloat, true},
		{mFloat, mInt, false},
		{adtA, adtA, true},
		{adtA, adtB, false},
		{adtA, adtA2, false},
		{adtA, adtAStr, true},
	}
	for _, cp := range compatPairs {
		_, ok := chk.typesCompatible(cp.a, cp.b, 0)
		if ok != cp.wantOK {
			t.Fatalf("typesCompatible(%s, %s) = %v, want %v", ta.Format(cp.a), ta.Format(cp.b), ok, cp.wantOK)
		}
	}
	if _, ok := chk.typesCompatible(TypeInt, TypeString, 20); !ok {
		t.Fatalf("expected depth > 16 to return conservative true")
	}

	// Direct unit coverage for mergeAndMPat (tuple, record, wildcard, opaque)
	w := mPat{kind: mpWild}
	pInt1 := mPat{kind: mpIntLit, val: 1}
	pInt2 := mPat{kind: mpIntLit, val: 2}
	if mergeAndMPat(w, pInt1).kind != mpIntLit || mergeAndMPat(pInt1, w).kind != mpIntLit {
		t.Fatalf("mergeAndMPat wildcard reduction failed")
	}
	tMerge := mergeAndMPat(mPat{kind: mpTuple, subs: []mPat{pInt1, w}}, mPat{kind: mpTuple, subs: []mPat{w, pInt2}})
	if tMerge.kind != mpTuple || tMerge.subs[0].val != 1 || tMerge.subs[1].val != 2 {
		t.Fatalf("mergeAndMPat tuple merge failed: %+v", tMerge)
	}
	if mergeAndMPat(mPat{kind: mpTuple, subs: []mPat{w, w}}, mPat{kind: mpTuple, subs: []mPat{w, w}}).kind != mpWild {
		t.Fatalf("mergeAndMPat all-wild tuple should reduce to mpWild")
	}
	fX := p.Arena.Strings.InternString("X")
	fY := p.Arena.Strings.InternString("Y")
	rMerge := mergeAndMPat(
		mPat{kind: mpRecord, fields: map[token.StringID]mPat{fX: pInt1}},
		mPat{kind: mpRecord, fields: map[token.StringID]mPat{fX: w, fY: pInt2}},
	)
	if rMerge.kind != mpRecord || len(rMerge.fields) != 2 {
		t.Fatalf("mergeAndMPat record merge failed: %+v", rMerge)
	}
	if mergeAndMPat(pInt1, pInt2).kind != mpOpaque {
		t.Fatalf("mergeAndMPat incompatible patterns should return mpOpaque")
	}

	// Signature sealing error paths (record/DU/abstract/val mismatches)
	sigErrorCases := []string{
		`module type S = sig type t = { X: int; Y: int } end
module M : S = struct type t = { X: int } end`,
		`module type S = sig type t = { X: int } end
module M : S = struct type t = { Y: int } end`,
		`module type S = sig type t = { mutable X: int } end
module M : S = struct type t = { X: int } end`,
		`module type S = sig type t = { X: int } end
module M : S = struct type t = { X: string } end`,
		`module type S = sig type t = { X: int } end
module M : S = struct type t = int end`,
		`module type S = sig type u = | A of int | B end
module M : S = struct type u = int end`,
		`module type S = sig type u = | A of int | B end
module M : S = struct type u = | A of int end`,
		`module type S = sig type u = | A of int end
module M : S = struct type u = | A end`,
		`module type S = sig type u = | A end
module M : S = struct type u = | A of int end`,
		`module type S = sig type u = | A of int end
module M : S = struct type u = | A of string end`,
		`module type S = sig val x : int end
module M : S = struct let y = 1 end`,
		`module type S = sig val x : int end
module M : S = struct let x = "no" end`,
		`module M : UnknownSig = struct let x = 1 end`,
	}
	for _, sc := range sigErrorCases {
		sp, sroot, err := parser.ParseSource([]byte(sc), nil)
		if err != nil {
			t.Fatalf("parse sig error case failed: %v\n%s", err, sc)
		}
		schk := NewChecker(sp.Arena, nil)
		if _, err := schk.Infer(sroot); err == nil {
			t.Fatalf("expected signature error for:\n%s", sc)
		}
	}

	// Comprehensive type-error paths across inferNode, bindPattern, and record/control/loop expressions
	typeErrCases := []string{
		`if 42 then 1 else 2`,
		`if true then 1 else "str"`,
		`while 42 do ()`,
		`for i = "a" to 10 do ()`,
		`for i = 1 to "b" do ()`,
		`let x = 1` + "\n" + `x <- 2`,
		`type R = { X: int }` + "\n" + `let r = { X = 1 }` + "\n" + `r.X <- 2`,
		`type R = { X: int }` + "\n" + `let r = { X = 1 }` + "\n" + `{ r with Y = 2 }`,
		`type R = { X: int }` + "\n" + `let r = { X = 1 }` + "\n" + `match r with | { Y = y } -> y`,
		`match 42 with | { X = x } -> x`,
		`match 42 with | (a, b) -> a + b`,
		`match 42 with | h :: t -> h`,
		`match 42 with | [a] -> a`,
		`match 42 with | [| a |] -> a`,
		`match 42 with | :? NoSuchType -> 1`,
		`let _ = [1; "two"]`,
		`let _ = [| 1; "two" |]`,
		`let _ = 1 :: 2`,
		`let _ = not 42`,
		`let _ = -"hi"`,
		`let _ = "a" + 1`,
		`let _ = true && 1`,
		`let _ = 42 1`,
		`let _ = raise 42`,
		`let _ = (1 : string)`,
		`let s = seq { yield 1; yield "bad" }`,
		`let s = seq { yield 1; yield! ["bad"] }`,
		`type CycA = CycB` + "\n" + `type CycB = CycA`,
		`let (|DivBy|_|) d n = if n % d == 0 then Some (n / d) else None` + "\n" + `match 6 with | DivBy -> 1 | _ -> 0`,
		`let (|DivBy|_|) d n = if n % d == 0 then Some (n / d) else None` + "\n" + `match 6 with | DivBy "bad" q -> q | _ -> 0`,
		`let (|DivBy|_|) d n = if n % d == 0 then Some (n / d) else None` + "\n" + `match 6 with | DivBy unknownVar q -> q | _ -> 0`,
		`open MissingStdMod` + "\n" + `1`,
	}
	for _, tc := range typeErrCases {
		tp, troot, err := parser.ParseSource([]byte(tc), nil)
		if err != nil {
			continue
		}
		tchk := NewChecker(tp.Arena, nil)
		if _, err := tchk.Infer(troot); err == nil {
			t.Fatalf("expected type error for:\n%s", tc)
		}
	}

	// Open stdlib module (`open Math`) imports unqualified members
	op, oroot, err := parser.ParseSource([]byte("open Math\nsqrt 16.0\n"), nil)
	if err != nil {
		t.Fatalf("parse open Math failed: %v", err)
	}
	ochk := NewChecker(op.Arena, nil)
	if ty, err := ochk.Infer(oroot); err != nil || ochk.Types.Format(ty) != "float" {
		t.Fatalf("open Math failed: ty=%v err=%v", ty, err)
	}

	// Class constructor variants: unit, unannotated ident, optional, tuple pattern, abstract & override members
	classSrc := `
type Base(x: int) =
    val mutable Count: int
    abstract member Label : int -> string
    member this.Get () = x

type UnitCtor() =
    member this.Val () = 1

type IdentCtor(x) =
    member this.Get () = x

type OptCtor(?x: int) =
    member this.Get () = x

type OptIdentCtor(?x) =
    member this.Get () = x

type TupleCtor(a, b) =
    inherit Base(a)
    member this.Get () = a + b

let u = UnitCtor ()
let ic = IdentCtor 10
let oc = OptCtor (Some 5)
let oic = OptIdentCtor (Some "hi")
let tc = TupleCtor (1, 2)
(u.Val (), ic.Get (), oc.Get (), oic.Get (), tc.Get ())
`
	cp, croot, err := parser.ParseSource([]byte(classSrc), nil)
	if err != nil {
		t.Fatalf("parse classSrc failed: %v", err)
	}
	cchk := NewChecker(cp.Arena, nil)
	if _, err := cchk.Infer(croot); err != nil {
		t.Fatalf("infer classSrc failed: %v", err)
	}

	// Module signature validation error branches in validateAndSealModule
	modSigErrCases := []string{
		// Missing required type
		"module type S = sig\n    type t\nend\nmodule M : S = struct\n    let x = 1\nend",
		// Type alias arity mismatch
		"module type S = sig\n    type box<'a> = 'a list\nend\nmodule M : S = struct\n    type box<'a, 'b> = 'a * 'b\nend",
		// Type alias body mismatch
		"module type S = sig\n    type t = int\nend\nmodule M : S = struct\n    type t = string\nend",
		// Expected record type, got alias
		"module type S = sig\n    type r = { X: int }\nend\nmodule M : S = struct\n    type r = int\nend",
		// Record field count mismatch
		"module type S = sig\n    type r = { X: int; Y: int }\nend\nmodule M : S = struct\n    type r = { X: int }\nend",
		// Record missing field
		"module type S = sig\n    type r = { X: int }\nend\nmodule M : S = struct\n    type r = { Z: int }\nend",
		// Record mutability mismatch
		"module type S = sig\n    type r = { mutable X: int }\nend\nmodule M : S = struct\n    type r = { X: int }\nend",
		// Record field type mismatch
		"module type S = sig\n    type r = { X: int }\nend\nmodule M : S = struct\n    type r = { X: string }\nend",
		// Expected DU type, got alias
		"module type S = sig\n    type d = | A | B of int\nend\nmodule M : S = struct\n    type d = int\nend",
		// DU missing constructor
		"module type S = sig\n    type d = | A | B of int\nend\nmodule M : S = struct\n    type d = | A\nend",
		// DU expected payload, got nullary
		"module type S = sig\n    type d = | A of int\nend\nmodule M : S = struct\n    type d = | A\nend",
		// DU payload type mismatch
		"module type S = sig\n    type d = | A of int\nend\nmodule M : S = struct\n    type d = | A of string\nend",
		// DU expected nullary, got payload
		"module type S = sig\n    type d = | A\nend\nmodule M : S = struct\n    type d = | A of int\nend",
		// Missing required member
		"module type S = sig\n    val f : int -> int\nend\nmodule M : S = struct\n    let g x = x\nend",
		// Polymorphic member mismatch (Skolem violation)
		"module type S = sig\n    val id : 'a -> 'a\nend\nmodule M : S = struct\n    let id (x: int) = x + 1\nend",
	}
	for i, ms := range modSigErrCases {
		mp, mroot, err := parser.ParseSource([]byte(ms), nil)
		if err != nil {
			t.Fatalf("modSigErrCases[%d] parse error: %v\n%s", i, err, ms)
		}
		mchk := NewChecker(mp.Arena, nil)
		if _, err := mchk.Infer(mroot); err == nil {
			t.Fatalf("modSigErrCases[%d] expected signature error, got nil:\n%s", i, ms)
		}
	}
}

func TestAsyncAndTaskBuilderStaticTypes(t *testing.T) {
	validCases := []struct {
		name   string
		src    string
		wantTy string
	}{
		{
			name:   "async_return_pipe_run_sync",
			src:    `async.Return 42 |> Async.RunSynchronously`,
			wantTy: "int",
		},
		{
			name:   "async_bind_chain",
			src:    `async.Bind (async.Return 10) (fn x -> async.Return (x + 32)) |> Async.RunSynchronously`,
			wantTy: "int",
		},
		{
			name:   "async_delay_and_return_from",
			src:    `async.Delay (fn () -> async.ReturnFrom (async { return "ok" })) |> Async.RunSynchronously`,
			wantTy: "string",
		},
		{
			name:   "async_zero",
			src:    `async.Zero () |> Async.RunSynchronously`,
			wantTy: "unit",
		},
		{
			name:   "task_return_and_bind",
			src:    `task.Bind (task.Return "fml") (fn s -> task.Return (String.length s)) |> Async.RunSynchronously`,
			wantTy: "int",
		},
		{
			name:   "task_delay_and_return_from",
			src:    `task.Delay (fn () -> task.ReturnFrom (task { return true })) |> Async.RunSynchronously`,
			wantTy: "bool",
		},
		{
			name:   "task_zero",
			src:    `task.Zero () |> Async.RunSynchronously`,
			wantTy: "unit",
		},
		{
			name:   "async_parallel_with_direct_builder_calls",
			src:    `Async.Parallel [async.Return 1; task.Return 2; async { return 3 }] |> Async.RunSynchronously`,
			wantTy: "int list",
		},
	}

	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			ty, err := chk.Infer(root)
			if err != nil {
				t.Fatalf("expected valid inference, got error: %v", err)
			}
			if got := chk.Types.Format(ty); got != tc.wantTy {
				t.Fatalf("type mismatch: got %q, want %q", got, tc.wantTy)
			}
		})
	}

	invalidCases := []struct {
		name string
		src  string
	}{
		{
			name: "async_return_result_type_mismatch",
			src:  `(async.Return "hi" |> Async.RunSynchronously) + 1`,
		},
		{
			name: "async_bind_non_function_cont",
			src:  `async.Bind (async.Return 1) 42`,
		},
		{
			name: "async_bind_cont_param_mismatch",
			src:  `async.Bind (async.Return "abc") (fn n -> async.Return (n + 1))`,
		},
		{
			name: "async_delay_non_thunk",
			src:  `async.Delay 42`,
		},
		{
			name: "async_delay_wrong_thunk_arg",
			src:  `async.Delay (fn x -> x + 1)`,
		},
		{
			name: "async_zero_non_unit_arg",
			src:  `async.Zero 42`,
		},
		{
			name: "task_return_result_type_mismatch",
			src:  `(task.Return false |> Async.RunSynchronously) + 1`,
		},
		{
			name: "task_bind_cont_param_mismatch",
			src:  `task.Bind (task.Return 5) (fn s -> task.Return (String.length s))`,
		},
		{
			name: "task_delay_wrong_thunk_arg",
			src:  `task.Delay (fn x -> x + 1)`,
		},
		{
			name: "task_zero_non_unit_arg",
			src:  `task.Zero "bad"`,
		},
		{
			name: "task_return_from_type_mismatch",
			src:  `(task.ReturnFrom (task { return "no" }) |> Async.RunSynchronously) + 1`,
		},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if ty, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error for %q, got type %s", tc.src, chk.Types.Format(ty))
			}
		})
	}
}

func BenchmarkTypeInferProgram(b *testing.B) {
	src := []byte(`
type Box<'a> = { Value: 'a }
type Tree<'a> = | Leaf | Node of 'a * Tree<'a> * Tree<'a>
let rec sumTree t =
    match t with
    | Leaf -> 0
    | Node (v, l, r) -> v + sumTree l + sumTree r
let b1 = { Value = 10 }
let b2 = { Value = "hi" }
let t = Node (b1.Value, Leaf, Node (20, Leaf, Leaf))
(sumTree t, String.length b2.Value)
`)
	p, root, err := parser.ParseSource(src, nil)
	if err != nil {
		b.Fatal(err)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatal(err)
		}
	}
}

func TestHttpServeTypeInference(t *testing.T) {
	t.Parallel()
	src := `
let run () =
    let use srv = Http.serve "127.0.0.1:0" (fn req ->
        { Status = 200; Body = req.Method + ":" + req.Path + ":" + req.Body }
    )
    let u : string = srv.url
    let doneUnit : unit = srv.stop ()
    (u, doneUnit)
run ()
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	if err != nil {
		t.Fatalf("expected Http.serve program to typecheck, got: %v", err)
	}
	if got := chk.Types.Format(ty); got != "(string * unit)" {
		t.Fatalf("expected inferred type (string * unit), got %s", got)
	}
}

func TestFE01RowPolyUnificationSoundness(t *testing.T) {
	t.Parallel()

	invalidCases := []struct {
		name string
		src  string
	}{
		{
			name: "rhs_row_constraint_not_dropped_on_if",
			src: `
let f x y =
    let a = y.Y
    if true then x else y
f 42 42
`,
		},
		{
			name: "lhs_row_constraint_not_dropped_on_if",
			src: `
let f x y =
    let a = x.Y
    if true then x else y
f 42 42
`,
		},
		{
			name: "rhs_mutability_constraint_not_dropped_on_if",
			src: `
type ReadOnly = { Y: int }
let f x y =
    y.Y <- 1
    if true then x else y
let r = { Y = 0 }
f r r
`,
		},
		{
			name: "row_self_cycle_rejected_by_occurs_check",
			src: `
let f x =
    if true then x else x.Next
`,
		},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if ty, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error for %s, got type %s", tc.name, chk.Types.Format(ty))
			}
		})
	}

	validSrc := `
type Rec = { Y: int }
let f x y =
    let a = y.Y
    if true then x else y
let r = f { Y = 1 } { Y = 2 }
r.Y
`
	p, root, err := parser.ParseSource([]byte(validSrc), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	ty, err := chk.Infer(root)
	if err != nil {
		t.Fatalf("expected valid row-polymorphic call to succeed, got: %v", err)
	}
	if got := chk.Types.Format(ty); got != "int" {
		t.Fatalf("expected int, got %s", got)
	}
}

func TestFE02ArithmeticAndOperatorTypeSoundness(t *testing.T) {
	t.Parallel()

	invalidCases := []struct {
		name string
		src  string
	}{
		{"bool_plus_bool", `true + false`},
		{"unit_plus_unit", `() + ()`},
		{"list_plus_list", `[1] + [2]`},
		{"string_minus_string", `"a" - "b"`},
		{"bool_minus_bool", `true - false`},
		{"string_mul_string", `"a" * "b"`},
		{"bool_mul_bool", `true * false`},
		{"string_div_string", `"a" / "b"`},
		{"bool_div_bool", `true / false`},
		{"unary_neg_string", `-"x"`},
		{"unary_neg_bool", `-true`},
		{"unary_neg_unit", `-()`},
		{"int_append_int", `1 @ 2`},
		{"string_append_string", `"a" @ "b"`},
		{"list_append_int", `[1] @ 2`},
		{"int_caret_string", `2 ^ "oops"`},
		{"string_caret_int", `"oops" ^ 2`},
		{"int_caret_int", `2 ^ 3`},
		{"bool_caret_bool", `true ^ false`},
		{"poly_add_bool", "let add x y = x + y\nadd true false"},
		{"poly_neg_string", "let neg x = -x\nneg \"x\""},
		{"poly_sub_string", "let sub x y = x - y\nsub \"a\" \"b\""},
		{"poly_append_int", "let cat xs ys = xs @ ys\ncat 1 2"},
		{"row_then_add_conflict", "let f x = let a = x.A in x + x"},
		{"add_then_row_conflict", "let f x = let a = x + x in x.A"},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if ty, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error for %q, got type %s", tc.src, chk.Types.Format(ty))
			}
		})
	}

	validCases := []struct {
		name   string
		src    string
		wantTy string
	}{
		{"int_add", `1 + 2`, "int"},
		{"float_add", `1.5 + 2.5`, "float"},
		{"string_add", `"a" + "b"`, "string"},
		{"int_sub", `10 - 3`, "int"},
		{"float_sub", `5.0 - 2.5`, "float"},
		{"int_mul", `3 * 4`, "int"},
		{"float_div", `6.0 / 2.0`, "float"},
		{"int_neg", `-42`, "int"},
		{"float_neg", `-3.14`, "float"},
		{"list_append", `[1; 2] @ [3; 4]`, "int list"},
		{"string_caret", `"hello" ^ " world"`, "string"},
		{"measure_add_neg", "[<Measure>] type m\nlet a = 1.0<m> + 2.0<m>\n-a", "float<m>"},
		{"poly_add_valid", "let add x y = x + y\n(add 1 2, add 1.5 2.5, add \"a\" \"b\")", "(int * float * string)"},
		{"poly_neg_valid", "let neg x = -x\n(neg 1, neg 2.5)", "(int * float)"},
	}

	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			ty, err := chk.Infer(root)
			if err != nil {
				t.Fatalf("expected valid inference for %q, got: %v", tc.src, err)
			}
			if got := chk.Types.Format(ty); got != tc.wantTy {
				t.Fatalf("type mismatch for %q: got %q, want %q", tc.src, got, tc.wantTy)
			}
		})
	}
}

func TestFE03BranchlessIfUnitSoundness(t *testing.T) {
	t.Parallel()

	invalidCases := []struct {
		name string
		src  string
	}{
		{"branchless_if_int_assigned", "let x : int = if false then 42\nx + 1"},
		{"branchless_if_int_bare", `if true then 42`},
		{"branchless_if_string", `if false then "hello"`},
		{"branchless_if_in_fn", "let f c = if c then 1\nf false + 1"},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if ty, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error for %q, got type %s", tc.src, chk.Types.Format(ty))
			}
		})
	}

	validCases := []struct {
		name   string
		src    string
		wantTy string
	}{
		{"branchless_if_unit", `if true then ()`, "unit"},
		{"branchless_if_mutate", "let mutable x = 0\nif true then x <- 1", "unit"},
		{"branchless_if_printfn", `if false then printfn "hi"`, "unit"},
		{"branchless_if_raise", `if false then raise (Failure "boom")`, "unit"},
		{"if_with_else_int", `if true then 1 else 2`, "int"},
	}

	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			ty, err := chk.Infer(root)
			if err != nil {
				t.Fatalf("expected valid inference for %q, got: %v", tc.src, err)
			}
			if got := chk.Types.Format(ty); got != tc.wantTy {
				t.Fatalf("type mismatch for %q: got %q, want %q", tc.src, got, tc.wantTy)
			}
		})
	}
}

func TestFE04TypeProviderPathSandboxing(t *testing.T) {
	t.Parallel()
	rootDir := t.TempDir()
	baseDir := filepath.Join(rootDir, "project")
	subDir := filepath.Join(baseDir, "schemas")
	if err := os.MkdirAll(subDir, 0o755); err != nil {
		t.Fatal(err)
	}
	outsideEnv := filepath.Join(rootDir, "secret.env")
	outsideCSV := filepath.Join(rootDir, "secret.csv")
	outsideJSON := filepath.Join(rootDir, "secret.json")
	if err := os.WriteFile(outsideEnv, []byte("SECRET=42\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(outsideCSV, []byte("col\n1\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(outsideJSON, []byte(`{"secret":1}`), 0o600); err != nil {
		t.Fatal(err)
	}
	insideJSON := filepath.Join(subDir, "cfg.json")
	if err := os.WriteFile(insideJSON, []byte(`{"port":8080}`), 0o600); err != nil {
		t.Fatal(err)
	}
	symlinkEnv := filepath.Join(baseDir, "escape.env")
	if err := os.Symlink(outsideEnv, symlinkEnv); err != nil {
		t.Fatal(err)
	}

	blockedCases := []struct {
		name string
		src  string
	}{
		{"env_traversal", `type Leak = EnvProvider<"../secret.env">`},
		{"csv_traversal", `type Leak = CsvProvider<"../secret.csv">`},
		{"json_traversal", `type Leak = JsonProvider<"schemas/../../secret.json">`},
		{"env_abs", `type Leak = EnvProvider<"` + outsideEnv + `">`},
		{"csv_abs", `type Leak = CsvProvider<"` + outsideCSV + `">`},
		{"json_abs", `type Leak = JsonProvider<"` + outsideJSON + `">`},
		{"symlink_escape", `type Leak = EnvProvider<"escape.env">`},
	}

	for _, tc := range blockedCases {
		t.Run("blocked_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			chk.BaseDir = baseDir
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected sandbox error for %s, got nil", tc.name)
			}
		})
	}

	t.Run("valid_nested_relative_path", func(t *testing.T) {
		src := `type Cfg = JsonProvider<"schemas/cfg.json">` + "\n" + `Cfg.Sample.port`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		chk.BaseDir = baseDir
		ty, err := chk.Infer(root)
		if err != nil {
			t.Fatalf("expected valid relative provider path to succeed, got: %v", err)
		}
		if got := chk.Types.Format(ty); got != "int" {
			t.Fatalf("expected int, got %s", got)
		}
	})

	t.Run("injected_readfile_hook", func(t *testing.T) {
		src := `type Cfg = EnvProvider<"virtual.env">` + "\n" + `Cfg.Sample.PORT`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		called := false
		chk := NewChecker(p.Arena, nil)
		chk.BaseDir = baseDir
		chk.ReadFile = func(path string) ([]byte, error) {
			called = true
			return []byte("PORT=9090\n"), nil
		}
		ty, err := chk.Infer(root)
		if err != nil {
			t.Fatalf("expected injected ReadFile to succeed, got: %v", err)
		}
		if !called {
			t.Fatalf("expected injected ReadFile hook to be called")
		}
		if got := chk.Types.Format(ty); got != "int" {
			t.Fatalf("expected int, got %s", got)
		}

		// Traversal must still be rejected BEFORE ReadFile is invoked
		pBad, rootBad, err := parser.ParseSource([]byte(`type Leak = EnvProvider<"../secret.env">`), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		hookCalledOnBad := false
		chkBad := NewChecker(pBad.Arena, nil)
		chkBad.BaseDir = baseDir
		chkBad.ReadFile = func(path string) ([]byte, error) {
			hookCalledOnBad = true
			return []byte("LEAK=1\n"), nil
		}
		if _, err := chkBad.Infer(rootBad); err == nil {
			t.Fatalf("expected traversal rejection even with ReadFile hook")
		}
		if hookCalledOnBad {
			t.Fatalf("ReadFile hook must not be called for paths escaping BaseDir")
		}
	})

	t.Run("opt_in_allow_external_provider_paths", func(t *testing.T) {
		src := `type Ext = EnvProvider<"../secret.env">` + "\n" + `Ext.Sample.SECRET`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		chk.BaseDir = baseDir
		chk.AllowExternalProviderPaths = true
		ty, err := chk.Infer(root)
		if err != nil {
			t.Fatalf("expected opt-in external provider path to succeed, got: %v", err)
		}
		if got := chk.Types.Format(ty); got != "int" {
			t.Fatalf("expected int, got %s", got)
		}
	})
}

func TestApplySubstDAGMemoization(t *testing.T) {
	t.Parallel()

	t.Run("shared_tuple_dag_depth_24_preserves_sharing", func(t *testing.T) {
		t.Parallel()
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		tv := chk.Types.FreshVar()
		cur := tv
		const depth = 24
		for i := 0; i < depth; i++ {
			start, count := chk.Types.AddExtra([]TypeID{cur, cur})
			cur = chk.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count})
		}
		scheme := TypeScheme{Vars: []TypeID{tv}, Body: cur}

		beforeNodes := len(chk.Types.Nodes)
		inst := chk.Instantiate(scheme)
		delta := len(chk.Types.Nodes) - beforeNodes
		// Expect 1 fresh var + depth tuple nodes = depth + 1 (not 2^depth).
		if delta > depth+4 {
			t.Fatalf("expected O(d) arena growth <= %d, got %d nodes", depth+4, delta)
		}

		// Walk down the instantiated DAG and verify sharing is preserved and leaf is fresh.
		node := chk.Types.Find(inst)
		for i := 0; i < depth; i++ {
			tn := chk.Types.Nodes[node]
			if tn.Kind != TyTuple || tn.Right != 2 {
				t.Fatalf("level %d: expected 2-tuple, got kind %v arity %d", i, tn.Kind, tn.Right)
			}
			l := chk.Types.Extra[tn.Left]
			r := chk.Types.Extra[tn.Left+1]
			if l != r {
				t.Fatalf("level %d: DAG sharing lost (left=%d != right=%d)", i, l, r)
			}
			node = chk.Types.Find(l)
		}
		if chk.Types.Nodes[node].Kind != TyVar || node == tv {
			t.Fatalf("expected fresh TyVar != %d at leaf, got %d (kind %v)", tv, node, chk.Types.Nodes[node].Kind)
		}
	})

	t.Run("monomorphic_shared_dag_cached_unchanged", func(t *testing.T) {
		t.Parallel()
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		mono := TypeInt
		const depth = 24
		for i := 0; i < depth; i++ {
			start, count := chk.Types.AddExtra([]TypeID{mono, mono})
			mono = chk.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count})
		}
		tv := chk.Types.FreshVar()
		start, count := chk.Types.AddExtra([]TypeID{mono, tv})
		root := chk.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count})
		scheme := TypeScheme{Vars: []TypeID{tv}, Body: root}

		beforeNodes := len(chk.Types.Nodes)
		inst := chk.Instantiate(scheme)
		delta := len(chk.Types.Nodes) - beforeNodes
		// Expect 1 fresh var + 1 root tuple = 2 nodes.
		if delta != 2 {
			t.Fatalf("expected exactly 2 new nodes (fresh var + root), got %d", delta)
		}
		tn := chk.Types.Nodes[inst]
		if chk.Types.Extra[tn.Left] != mono {
			t.Fatalf("expected monomorphic DAG child to be reused unchanged")
		}
		if chk.Types.Extra[tn.Left+1] == tv {
			t.Fatalf("expected polymorphic child to be replaced with fresh var")
		}
	})

	t.Run("shared_record_arrow_list_dag_preserves_rows_and_mutability", func(t *testing.T) {
		t.Parallel()
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		tv := chk.Types.FreshVar()
		fVal := arena.Strings.InternString("val")
		fPair := arena.Strings.InternString("pair")

		rec := chk.Types.Add(TypeNode{Kind: TyRecord})
		chk.Types.SetRowField(rec, fVal, tv)
		chk.Types.SetRowMutable(rec, fVal, true)

		cur := rec
		const depth = 16
		for i := 0; i < depth; i++ {
			arr := chk.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(cur), Right: uint32(cur)})
			lst := chk.Types.Add(TypeNode{Kind: TyList, Left: uint32(arr)})
			nextRec := chk.Types.Add(TypeNode{Kind: TyRecord})
			chk.Types.SetRowField(nextRec, fPair, lst)
			cur = nextRec
		}
		scheme := TypeScheme{Vars: []TypeID{tv}, Body: cur}

		before := len(chk.Types.Nodes)
		inst1 := chk.Instantiate(scheme)
		delta1 := len(chk.Types.Nodes) - before
		if delta1 > depth*4+8 {
			t.Fatalf("expected linear node growth, got %d", delta1)
		}

		// Descend to base record and verify mutability + fresh var.
		node := inst1
		for i := 0; i < depth; i++ {
			lst := chk.Types.RowFields[node][fPair]
			arr := TypeID(chk.Types.Nodes[lst].Left)
			l := TypeID(chk.Types.Nodes[arr].Left)
			r := TypeID(chk.Types.Nodes[arr].Right)
			if l != r {
				t.Fatalf("level %d: arrow sharing lost (%d != %d)", i, l, r)
			}
			node = l
		}
		if !chk.Types.IsRowMutable(node, fVal) {
			t.Fatalf("expected mutable row field flag preserved across memoized substitution")
		}
		leaf1 := chk.Types.RowFields[node][fVal]
		if leaf1 == tv {
			t.Fatalf("expected fresh var in record field")
		}

		// Second instantiation must produce a distinct fresh var.
		inst2 := chk.Instantiate(scheme)
		node2 := inst2
		for i := 0; i < depth; i++ {
			lst := chk.Types.RowFields[node2][fPair]
			arr := TypeID(chk.Types.Nodes[lst].Left)
			node2 = TypeID(chk.Types.Nodes[arr].Left)
		}
		leaf2 := chk.Types.RowFields[node2][fVal]
		if leaf2 == tv || leaf2 == leaf1 {
			t.Fatalf("expected distinct fresh var on second instantiation (leaf1=%d, leaf2=%d, tv=%d)", leaf1, leaf2, tv)
		}
	})

	t.Run("trivial_scheme_skips_memo_allocation", func(t *testing.T) {
		t.Parallel()
		p, root, err := parser.ParseSource([]byte("let id x = x\nlet a = id 1\nlet b = id \"hi\"\na"), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil {
			t.Fatalf("infer error: %v", err)
		}
		if got := chk.Types.Format(ty); got != "int" {
			t.Fatalf("expected int, got %s", got)
		}
		if len(chk.Types.substMarks) != 0 {
			t.Fatalf("expected zero substMarks allocation for trivial schemes, got len=%d", len(chk.Types.substMarks))
		}
	})

	t.Run("end_to_end_chained_poly_dag_depth_18", func(t *testing.T) {
		t.Parallel()
		var sb strings.Builder
		sb.WriteString("let f0 x = (x, x)\n")
		const depth = 18
		for i := 1; i <= depth; i++ {
			fmt.Fprintf(&sb, "let f%d x = let a = f%d x in (a, a)\n", i, i-1)
		}
		fmt.Fprintf(&sb, "f%d 42\n", depth)

		p, root, err := parser.ParseSource([]byte(sb.String()), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil {
			t.Fatalf("infer error on chained poly DAG: %v", err)
		}
		if len(chk.Types.Nodes) > 4000 {
			t.Fatalf("expected O(d^2) or O(d) total arena nodes (<4000), got %d", len(chk.Types.Nodes))
		}
		// Walk left spine depth+1 times down to int.
		cur := chk.Types.Find(ty)
		for i := 0; i <= depth; i++ {
			tn := chk.Types.Nodes[cur]
			if tn.Kind != TyTuple || tn.Right != 2 {
				t.Fatalf("spine %d: expected 2-tuple, got kind %v", i, tn.Kind)
			}
			cur = chk.Types.Find(chk.Types.Extra[tn.Left])
		}
		if cur != TypeInt {
			t.Fatalf("expected TypeInt at leaf of chained poly DAG, got %s", chk.Types.Format(cur))
		}
	})
}

func BenchmarkApplySubstM2F02(b *testing.B) {
	b.Run("DAG_Depth20", func(b *testing.B) {
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		tv := chk.Types.FreshVar()
		cur := tv
		for i := 0; i < 20; i++ {
			start, count := chk.Types.AddExtra([]TypeID{cur, cur})
			cur = chk.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count})
		}
		scheme := TypeScheme{Vars: []TypeID{tv}, Body: cur}
		baseNodes := len(chk.Types.Nodes)
		baseExtra := len(chk.Types.Extra)

		// Warm up substMarks/substCache once to measure steady-state DAG substitution.
		_ = chk.Instantiate(scheme)
		chk.Types.Nodes = chk.Types.Nodes[:baseNodes]
		chk.Types.Extra = chk.Types.Extra[:baseExtra]

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			_ = chk.Instantiate(scheme)
			chk.Types.Nodes = chk.Types.Nodes[:baseNodes]
			chk.Types.Extra = chk.Types.Extra[:baseExtra]
		}
	})

	b.Run("SmallScheme_Id", func(b *testing.B) {
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		tv := chk.Types.FreshVar()
		arr := chk.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(tv), Right: uint32(tv)})
		scheme := TypeScheme{Vars: []TypeID{tv}, Body: arr}
		baseNodes := len(chk.Types.Nodes)

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			_ = chk.Instantiate(scheme)
			chk.Types.Nodes = chk.Types.Nodes[:baseNodes]
		}
	})

	b.Run("ChainedPolyProgram_Depth16", func(b *testing.B) {
		var sb strings.Builder
		sb.WriteString("let f0 x = (x, x)\n")
		for i := 1; i <= 16; i++ {
			fmt.Fprintf(&sb, "let f%d x = let a = f%d x in (a, a)\n", i, i-1)
		}
		sb.WriteString("f16 1\n")
		p, root, err := parser.ParseSource([]byte(sb.String()), nil)
		if err != nil {
			b.Fatal(err)
		}
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				b.Fatal(err)
			}
		}
	})
}

func TestM2F05LazyTypeVarsAndPatternBinding(t *testing.T) {
	t.Parallel()

	t.Run("monomorphic_lets_and_annots_keep_activeTypeVars_nil", func(t *testing.T) {
		t.Parallel()
		src := `
let a : int = 1
let b : string = "hi"
let f (x: int) (y: int) : int = x + y
f a 2
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil {
			t.Fatalf("infer error: %v", err)
		}
		if got := chk.Types.Format(ty); got != "int" {
			t.Fatalf("expected int, got %s", got)
		}
		if chk.activeTypeVars != nil {
			t.Fatalf("expected activeTypeVars to remain nil")
		}
	})

	t.Run("shared_type_var_across_let_params", func(t *testing.T) {
		t.Parallel()
		okSrc := "let choose (x: 'a) (y: 'a) = if true then x else y\nchoose 1 2"
		p, root, err := parser.ParseSource([]byte(okSrc), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil || chk.Types.Format(ty) != "int" {
			t.Fatalf("expected int, got (%s, %v)", chk.Types.Format(ty), err)
		}

		badSrc := "let choose (x: 'a) (y: 'a) = if true then x else y\nchoose 1 \"oops\""
		p2, root2, err := parser.ParseSource([]byte(badSrc), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk2 := NewChecker(p2.Arena, nil)
		if _, err := chk2.Infer(root2); err == nil {
			t.Fatalf("expected type mismatch when 'a is shared across params")
		}
	})

	t.Run("shared_measure_var_across_let_params", func(t *testing.T) {
		t.Parallel()
		okSrc := "[<Measure>] type m\nlet addM (x: float<'u>) (y: float<'u>) = x + y\naddM 1.0<m> 2.0<m>"
		p, root, err := parser.ParseSource([]byte(okSrc), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil || chk.Types.Format(ty) != "float<m>" {
			t.Fatalf("expected float<m>, got (%s, %v)", chk.Types.Format(ty), err)
		}

		badSrc := "[<Measure>] type m\n[<Measure>] type s\nlet addM (x: float<'u>) (y: float<'u>) = x + y\naddM 1.0<m> 2.0<s>"
		p2, root2, err := parser.ParseSource([]byte(badSrc), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk2 := NewChecker(p2.Arena, nil)
		if _, err := chk2.Infer(root2); err == nil {
			t.Fatalf("expected measure mismatch when 'u is shared across params")
		}
	})

	t.Run("nested_let_scopes_independent_type_vars", func(t *testing.T) {
		t.Parallel()
		src := `
let f (x: 'a) =
    let g (y: 'a) = y
    (x, g 1)
f "ok"
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil {
			t.Fatalf("infer error: %v", err)
		}
		if got := chk.Types.Format(ty); got != "(string * int)" {
			t.Fatalf("expected (string * int), got %s", got)
		}
	})

	t.Run("non_let_polymorphic_annotation_shares_var", func(t *testing.T) {
		t.Parallel()
		src := `((fn x -> x) : 'a -> 'a) 42`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil || chk.Types.Format(ty) != "int" {
			t.Fatalf("expected int, got (%s, %v)", chk.Types.Format(ty), err)
		}

		badSrc := `((fn x -> 1) : 'a -> 'a) "hi"`
		p2, root2, err := parser.ParseSource([]byte(badSrc), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk2 := NewChecker(p2.Arena, nil)
		if _, err := chk2.Infer(root2); err == nil {
			t.Fatalf("expected type error for non-let ('a -> 'a) applied inconsistently")
		}
	})

	t.Run("pattern_binding_small_and_overflow_duplicate_checks", func(t *testing.T) {
		t.Parallel()
		valid10 := `
let sum10 t =
    match t with
    | (v1, v2, v3, v4, v5, v6, v7, v8, v9, v10) -> v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10
sum10 (1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
`
		p, root, err := parser.ParseSource([]byte(valid10), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil || chk.Types.Format(ty) != "int" {
			t.Fatalf("expected int, got (%s, %v)", chk.Types.Format(ty), err)
		}

		dupSmall := `
let bad p =
    match p with
    | (a, a) -> a
`
		p2, root2, err := parser.ParseSource([]byte(dupSmall), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk2 := NewChecker(p2.Arena, nil)
		if _, err := chk2.Infer(root2); err == nil || !strings.Contains(err.Error(), "duplicate pattern variable") {
			t.Fatalf("expected duplicate pattern variable error on small tuple, got: %v", err)
		}

		dupOverflow := `
let bad10 t =
    match t with
    | (v1, v2, v3, v4, v5, v6, v7, v8, v9, v3) -> v1
`
		p3, root3, err := parser.ParseSource([]byte(dupOverflow), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk3 := NewChecker(p3.Arena, nil)
		if _, err := chk3.Infer(root3); err == nil || !strings.Contains(err.Error(), "duplicate pattern variable") {
			t.Fatalf("expected duplicate pattern variable error on >8-var tuple, got: %v", err)
		}
	})

	t.Run("error_paths_preserve_diagnostics_without_defers", func(t *testing.T) {
		t.Parallel()
		errCases := []string{
			"let f x = (1 + \"a\")\nf 1",
			"for x in 42 do ()",
			"seq { yield 1; yield \"bad\" }",
		}
		for _, src := range errCases {
			p, root, err := parser.ParseSource([]byte(src), nil)
			if err != nil {
				t.Fatalf("parse error for %q: %v", src, err)
			}
			chk := NewChecker(p.Arena, nil)
			chk.Source = []byte(src)
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected error for %q", src)
			} else if !strings.Contains(err.Error(), "--> line ") {
				t.Fatalf("expected formatted caret diagnostic for %q, got: %v", src, err)
			}
		}
	})
}

func TestM2F06QualOpenIndex(t *testing.T) {
	t.Parallel()

	t.Run("no_open_skips_index_build", func(t *testing.T) {
		t.Parallel()
		p, root, err := parser.ParseSource([]byte("let x = 1 + 2\nx"), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer error: %v", err)
		}
		if chk.qualMembersBuilt {
			t.Fatalf("expected qualMembersBuilt == false when no open is executed")
		}
	})

	t.Run("open_multiple_stdlib_modules_and_incremental_globals", func(t *testing.T) {
		t.Parallel()
		src := `
open List
open String
open Math
let xs = map (fn x -> x + 1) [1; 2; 3]
let n = length "hello"
let r = sqrt 4.0
(xs, n, r)
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil {
			t.Fatalf("infer error: %v", err)
		}
		if got := chk.Types.Format(ty); got != "(int list * int * float)" {
			t.Fatalf("expected (int list * int * float), got %s", got)
		}
		if !chk.qualMembersBuilt {
			t.Fatalf("expected qualMembersBuilt == true after open")
		}

		// Register dynamic qualified globals AFTER index is built, including a nested 2-dot name.
		chk.defineGlobal(p.Arena.Strings.InternString("DynMod.val1"), Binding{Scheme: TypeScheme{Body: TypeInt}})
		chk.defineGlobal(p.Arena.Strings.InternString("DynMod.Sub.hidden"), Binding{Scheme: TypeScheme{Body: TypeString}})

		_, root2, err := parser.ParseSource([]byte("open DynMod\nval1"), p.Arena)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		ty2, err := chk.Infer(root2)
		if err != nil || chk.Types.Format(ty2) != "int" {
			t.Fatalf("expected incremental DynMod.val1 -> int, got (%s, %v)", chk.Types.Format(ty2), err)
		}
		if _, ok := chk.lookup(p.Arena.Strings.InternString("Sub.hidden")); ok {
			t.Fatalf("multi-dot qualified symbol DynMod.Sub.hidden must not be bound by open DynMod")
		}
	})

	t.Run("system_and_unknown_open_behavior_preserved", func(t *testing.T) {
		t.Parallel()
		p, root, err := parser.ParseSource([]byte("open System.Text\n1"), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("expected open System.Text to succeed, got: %v", err)
		}

		p2, root2, err := parser.ParseSource([]byte("open NoSuchModule\n1"), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk2 := NewChecker(p2.Arena, nil)
		if _, err := chk2.Infer(root2); err == nil || !strings.Contains(err.Error(), "unknown module \"NoSuchModule\"") {
			t.Fatalf("expected unknown module error, got: %v", err)
		}
	})
}

func BenchmarkM2F05M2F06(b *testing.B) {
	b.Run("M2F05_BindPattern_SmallArms", func(b *testing.B) {
		src := `
let f (o: (int * string) option) =
    match o with
    | Some (a, b) -> a
    | None -> 0
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			b.Fatal(err)
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatal(err)
		}
		// Locate the two arm pattern nodes.
		matchID := ast.NoNode
		for i := 1; i < len(p.Arena.Nodes); i++ {
			if p.Arena.Nodes[i].Kind == ast.KindMatch {
				matchID = ast.NodeID(i)
				break
			}
		}
		armsBlock := p.Arena.Get(ast.NodeID(p.Arena.Get(matchID).Right))
		arms := p.Arena.ExtraSlice(armsBlock.Left, armsBlock.Right)
		pat0 := ast.NodeID(p.Arena.Get(ast.NodeID(arms[0])).Left)
		pat1 := ast.NodeID(p.Arena.Get(ast.NodeID(arms[1])).Left)
		scrutTy := chk.NodeTypes[ast.NodeID(p.Arena.Get(matchID).Left)]
		baseNodes := len(chk.Types.Nodes)
		baseExtra := len(chk.Types.Extra)

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			chk.pushScope()
			if err := chk.bindPattern(pat0, scrutTy); err != nil {
				b.Fatal(err)
			}
			chk.popScope()
			chk.pushScope()
			if err := chk.bindPattern(pat1, scrutTy); err != nil {
				b.Fatal(err)
			}
			chk.popScope()
			chk.Types.Nodes = chk.Types.Nodes[:baseNodes]
			chk.Types.Extra = chk.Types.Extra[:baseExtra]
		}
	})

	b.Run("M2F05_ResolveMonoTypeAST", func(b *testing.B) {
		src := `let f (x: int) (y: string) (z: bool) : float = 1.0`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			b.Fatal(err)
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatal(err)
		}
		var typeIDs []ast.NodeID
		for i := 1; i < len(p.Arena.Nodes); i++ {
			if p.Arena.Nodes[i].Kind == ast.KindTypeIdent {
				typeIDs = append(typeIDs, ast.NodeID(i))
			}
		}
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			for _, tid := range typeIDs {
				if _, err := chk.resolveTypeAST(tid); err != nil {
					b.Fatal(err)
				}
			}
		}
	})

	b.Run("M2F06_Open10StdlibModules", func(b *testing.B) {
		src := `
open List
open Array
open Seq
open String
open Option
open Result
open Map
open Set
open Math
open File
1
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			b.Fatal(err)
		}
		// Find all KindOpen nodes to benchmark repeated open resolution in steady state.
		var openNodes []ast.NodeID
		for i := 1; i < len(p.Arena.Nodes); i++ {
			if p.Arena.Nodes[i].Kind == ast.KindOpen {
				openNodes = append(openNodes, ast.NodeID(i))
			}
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatal(err)
		}

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			chk.pushScope()
			for _, oid := range openNodes {
				if _, err := chk.inferNode(oid); err != nil {
					b.Fatal(err)
				}
			}
			chk.popScope()
		}
	})
}

func TestM2F07AndM2F09AllocFreePathsAndParity(t *testing.T) {
	t.Parallel()

	t.Run("tuples_small_and_large_expr_pat_type", func(t *testing.T) {
		t.Parallel()
		src := `
let p : (int * string * bool) = (1, "a", true)
let (x, y, z) = p
let big : (int * int * int * int * int * int * int * int * int * int) = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
let (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10) = big
x + a1 + a10
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil || chk.Types.Format(ty) != "int" {
			t.Fatalf("expected int, got (%s, %v)", chk.Types.Format(ty), err)
		}
	})

	t.Run("record_lit_small_large_dups_and_disambiguation", func(t *testing.T) {
		t.Parallel()
		src := `
type Pt2 = { X: int; Y: int }
type PtF = { X: float; Y: float }
type BigRec = { F1: int; F2: int; F3: int; F4: int; F5: int; F6: int; F7: int; F8: int; F9: int; F10: int }
let a = { X = 1; Y = 2 }
let b = { X = 1.0; Y = 2.0 }
let c = { F1 = 1; F2 = 2; F3 = 3; F4 = 4; F5 = 5; F6 = 6; F7 = 7; F8 = 8; F9 = 9; F10 = 10 }
(a.X + c.F10, b.Y)
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil || chk.Types.Format(ty) != "(int * float)" {
			t.Fatalf("expected (int * float), got (%s, %v)", chk.Types.Format(ty), err)
		}

		// Duplicate field in <=8 fields record literal.
		pDupS, rDupS, err := parser.ParseSource([]byte(`let r = { A = 1; B = 2; A = 3 }`), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		if _, err := NewChecker(pDupS.Arena, nil).Infer(rDupS); err == nil || !strings.Contains(err.Error(), "duplicate field") {
			t.Fatalf("expected duplicate field error for small record, got: %v", err)
		}

		// Duplicate field in >8 fields record literal.
		pDupL, rDupL, err := parser.ParseSource([]byte(`let r = { F1 = 1; F2 = 2; F3 = 3; F4 = 4; F5 = 5; F6 = 6; F7 = 7; F8 = 8; F9 = 9; F3 = 30 }`), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		if _, err := NewChecker(pDupL.Arena, nil).Infer(rDupL); err == nil || !strings.Contains(err.Error(), "duplicate field") {
			t.Fatalf("expected duplicate field error for large record, got: %v", err)
		}
	})

	t.Run("builtin_type_apps_and_comp_expr_sym_dispatch", func(t *testing.T) {
		t.Parallel()
		src := `
let f (xs: int list) (o: string option) (a: bool array) (r: Result<int, string>) (m: Map<string, int>) (st: Set<int>) =
    let t = async { return 42 }
    let t2 = task { return "ok" }
    let o2 = option { return 1 }
    let r2 = result { return 2 }
    (xs, o, a, r, m, st, t, t2, o2, r2)
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer error: %v", err)
		}

		// Bare builtin generic type without arg must still error cleanly.
		pBad, rBad, err := parser.ParseSource([]byte(`let f (x: list) = x`), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		if _, err := NewChecker(pBad.Arena, nil).Infer(rBad); err == nil || !strings.Contains(err.Error(), "expects 1 type argument(s), got 0") {
			t.Fatalf("expected arity error for bare list, got: %v", err)
		}
	})

	t.Run("module_signature_collectTypeVarNames_bytes_check", func(t *testing.T) {
		t.Parallel()
		src := `
[<Measure>] type m
module type S = sig
    val id : 'a -> 'a
    val scale : float<'u> -> float<'u>
end
module M : S =
    let id x = x
    let scale (x: float<'u>) = x + x
(M.id 1, M.scale 2.0<m>)
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		ty, err := chk.Infer(root)
		if err != nil || chk.Types.Format(ty) != "(int * float<m>)" {
			t.Fatalf("expected (int * float<m>), got (%s, %v)", chk.Types.Format(ty), err)
		}
	})
}

func BenchmarkM2F07M2F09(b *testing.B) {
	b.Run("M2F07_TypeAppBuiltins", func(b *testing.B) {
		src := `let f (a: int list) (b: string option) (c: Result<int, string>) (d: Map<string, int>) (e: (int * float * bool)) = a`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			b.Fatal(err)
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatal(err)
		}
		var typeNodes []ast.NodeID
		for i := 1; i < len(p.Arena.Nodes); i++ {
			k := p.Arena.Nodes[i].Kind
			if k == ast.KindTypeApp || k == ast.KindTypeTuple {
				typeNodes = append(typeNodes, ast.NodeID(i))
			}
		}
		baseNodes := len(chk.Types.Nodes)
		baseExtra := len(chk.Types.Extra)

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			for _, tid := range typeNodes {
				if _, err := chk.resolveTypeAST(tid); err != nil {
					b.Fatal(err)
				}
			}
			chk.Types.Nodes = chk.Types.Nodes[:baseNodes]
			chk.Types.Extra = chk.Types.Extra[:baseExtra]
		}
	})

	b.Run("M2F07_RecordLitNominalSmall", func(b *testing.B) {
		src := `
type Point = { X: int; Y: int; Z: int }
let mk () = { X = 1; Y = 2; Z = 3 }
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			b.Fatal(err)
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			b.Fatal(err)
		}
		recLitID := ast.NoNode
		for i := 1; i < len(p.Arena.Nodes); i++ {
			if p.Arena.Nodes[i].Kind == ast.KindRecordLit {
				recLitID = ast.NodeID(i)
				break
			}
		}
		recLitNode := *p.Arena.Get(recLitID)
		baseNodes := len(chk.Types.Nodes)
		baseExtra := len(chk.Types.Extra)

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, err := chk.inferRecordLit(recLitID, recLitNode, token.NoString); err != nil {
				b.Fatal(err)
			}
			chk.Types.Nodes = chk.Types.Nodes[:baseNodes]
			chk.Types.Extra = chk.Types.Extra[:baseExtra]
		}
	})

	b.Run("M2F09_IsAsyncType", func(b *testing.B) {
		arena := ast.NewArena(64, 64, nil)
		chk := NewChecker(arena, nil)
		asyncInt := chk.asyncOf(TypeInt)

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, ok := chk.isAsyncType(asyncInt); !ok {
				b.Fatal("expected async type")
			}
		}
	})
}

func TestW3F04NewCheckerBuiltinParityAndNoRehash(t *testing.T) {
	arena := ast.NewArena(16, 16, nil)
	chk := NewChecker(arena, nil)

	// Verify every dotted builtin in Scopes[0] has its module prefix registered in qualPrefixes.
	for symID := range chk.Scopes[0] {
		name := arena.Strings.String(symID)
		if dot := strings.IndexByte(name, '.'); dot > 0 {
			prefixID := arena.Strings.InternString(name[:dot])
			if !chk.qualPrefixes[prefixID] {
				t.Fatalf("missing qualPrefix %q for builtin %q", name[:dot], name)
			}
		}
	}

	// Verify TypeArena did not exceed its initial capacity during registerBuiltins.
	if len(chk.Types.Nodes) > 640 {
		t.Fatalf("expected deduplicated registerBuiltins TypeNodes <= 640, got %d", len(chk.Types.Nodes))
	}
	if chk.Types.measureIndex != nil {
		t.Fatalf("expected measureIndex to remain lazily nil when no measures are used")
	}

	// Verify open + lazy measureIndex work seamlessly after NewChecker.
	src := `
open List
[<Measure>] type m
let xs = map (fn x -> x * 2.0<m>) [1.0; 2.0; 3.0]
head xs
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk2 := NewChecker(p.Arena, nil)
	ty, err := chk2.Infer(root)
	if err != nil {
		t.Fatalf("infer error: %v", err)
	}
	if got := chk2.Types.Format(ty); got != "float<m>" {
		t.Fatalf("expected float<m>, got %s", got)
	}
	if chk2.Types.measureIndex == nil {
		t.Fatalf("expected measureIndex to initialize lazily when measures are used")
	}
}
