package types

import (
	"testing"

	"fml/internal/parser"
)

func TestAlgorithmW(t *testing.T) {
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
    fun (x, y) -> (x + dx, y + dy)
let isSeniorUser: Predicate<int> =
    fun age -> age >= 65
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
