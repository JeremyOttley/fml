package types

import (
	"encoding/json"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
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
	if chk.Types.Nodes[chk.Types.Find(nullTy)].Kind != TyVar {
		t.Fatalf("expected TyVar for nil/default JSON value, got %s", chk.Types.Format(nullTy))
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
