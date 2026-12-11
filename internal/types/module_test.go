package types

import (
	"strings"
	"testing"

	"fml/internal/parser"
)

func checkSource(t *testing.T, src string) (*Checker, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c := NewChecker(p.Arena, nil)
	_, err = c.Infer(root)
	return c, err
}

func TestModuleSignaturesValidAndEncapsulation(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name        string
		src         string
		wantErr     bool
		errContains string
	}{
		{
			name: "valid_constrained_module_with_abstract_type",
			src: `
module type COUNTER = sig
    type t
    val create : unit -> t
    val increment : t -> int -> t
    val read : t -> int
end

module Counter : COUNTER =
    type t = { count: int }
    let validateStep step = if step <= 0 then 1 else step
    let create () = { count = 0 }
    let increment c step = { count = c.count + (validateStep step) }
    let read c = c.count

let c0 = Counter.create ()
let c1 = Counter.increment c0 5
let n : int = Counter.read c1
let useTyped (c: Counter.t) = Counter.read c
`,
		},
		{
			name:        "private_helper_masked_outside_module",
			wantErr:     true,
			errContains: "validateStep",
			src: `
module type COUNTER = sig
    type t
    val create : unit -> t
    val read : t -> int
end

module Counter : COUNTER = struct
    type t = { count: int }
    let validateStep step = if step <= 0 then 1 else step
    let create () = { count = 0 }
    let read c = c.count
end

let x = Counter.validateStep 5
`,
		},
		{
			name:        "abstract_type_direct_field_access_fails",
			wantErr:     true,
			errContains: "abstract type",
			src: `
module type COUNTER = sig
    type t
    val create : unit -> t
    val read : t -> int
end

module Counter : COUNTER = struct
    type t = { count: int }
    let create () = { count = 0 }
    let read c = c.count
end

let c = Counter.create ()
let leaked = c.count
`,
		},
		{
			name:    "abstract_type_field_mutation_fails",
			wantErr: true,
			src: `
module type COUNTER = sig
    type t
    val create : unit -> t
end

module Counter : COUNTER = struct
    type t = { mutable count: int }
    let create () = { count = 0 }
end

let c = Counter.create ()
c.count <- 10
`,
		},
		{
			name:    "abstract_type_record_copy_update_fails",
			wantErr: true,
			src: `
module type COUNTER = sig
    type t
    val create : unit -> t
end

module Counter : COUNTER = struct
    type t = { count: int }
    let create () = { count = 0 }
end

let c = Counter.create ()
let bad = { c with count = 99 }
`,
		},
		{
			name:    "abstract_type_forged_representation_fails",
			wantErr: true,
			src: `
module type COUNTER = sig
    type t
    val read : t -> int
end

module Counter : COUNTER = struct
    type t = { count: int }
    let read c = c.count
end

let bad = Counter.read { count = 0 }
`,
		},
		{
			name:    "generative_abstract_types_are_distinct",
			wantErr: true,
			src: `
module type COUNTER = sig
    type t
    val create : unit -> t
    val read : t -> int
end

module CounterA : COUNTER = struct
    type t = int
    let create () = 0
    let read c = c
end

module CounterB : COUNTER = struct
    type t = int
    let create () = 1
    let read c = c
end

let a = CounterA.create ()
let bad = CounterB.read a
`,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			_, err := checkSource(t, tc.src)
			if tc.wantErr {
				if err == nil {
					t.Fatalf("%s: expected compile error, got nil", tc.name)
				}
				if tc.errContains != "" && !strings.Contains(err.Error(), tc.errContains) {
					t.Fatalf("%s: expected error containing %q, got: %v", tc.name, tc.errContains, err)
				}
				return
			}
			if err != nil {
				t.Fatalf("%s: expected checkSource to succeed, got: %v", tc.name, err)
			}
		})
	}
}

func TestModuleSignatureValidationAndSubtyping(t *testing.T) {
	t.Parallel()
	// 1. Missing required member.
	missingMemberSrc := `
module type MATH = sig
    val add : int -> int -> int
    val mul : int -> int -> int
end

module BadMath : MATH = struct
    let add a b = a + b
end
`
	if _, err := checkSource(t, missingMemberSrc); err == nil {
		t.Fatalf("expected error for missing required member mul")
	} else if !strings.Contains(err.Error(), "mul") {
		t.Fatalf("expected error mentioning mul, got: %v", err)
	}

	// 2. Missing required type (even when outer scope defines `type t`).
	missingTypeSrc := `
type t = string
module type BOX = sig
    type t
    val make : unit -> t
end

module BadBox : BOX = struct
    let make () = "oops"
end
`
	if _, err := checkSource(t, missingTypeSrc); err == nil {
		t.Fatalf("expected error when module omits required type t")
	} else if !strings.Contains(err.Error(), "type") {
		t.Fatalf("expected missing type error, got: %v", err)
	}

	// 3. Value signature mismatch produces side-by-side expected/got diagnostic.
	mismatchValSrc := `
module type S = sig
    val f : int -> string
end

module M : S = struct
    let f x = x + 1
end
`
	if _, err := checkSource(t, mismatchValSrc); err == nil {
		t.Fatalf("expected signature mismatch error")
	} else if !strings.Contains(err.Error(), "expected") || !strings.Contains(err.Error(), "got") {
		t.Fatalf("expected side-by-side expected/got diagnostic, got: %v", err)
	}

	// 4. Polymorphic impl satisfies monomorphic signature (structural subtyping).
	subtypingOkSrc := `
module type INT_ID = sig
    val id : int -> int
end

module PolyImpl : INT_ID = struct
    let id x = x
end

let v : int = PolyImpl.id 42
`
	if _, err := checkSource(t, subtypingOkSrc); err != nil {
		t.Fatalf("expected polymorphic impl to satisfy monomorphic sig, got: %v", err)
	}

	// 5. Monomorphic impl must NOT satisfy polymorphic signature (Skolem soundness).
	skolemFailSrc := `
module type POLY_ID = sig
    val id : 'a -> 'a
end

module MonoImpl : POLY_ID = struct
    let id (x: int) = x + 1
end
`
	if _, err := checkSource(t, skolemFailSrc); err == nil {
		t.Fatalf("expected monomorphic int -> int impl to fail polymorphic 'a -> 'a signature")
	}

	// 6. Polymorphic impl satisfies polymorphic signature and stays polymorphic outside.
	polySigOkSrc := `
module type POLY_ID = sig
    val id : 'a -> 'a
end

module PolyImpl : POLY_ID = struct
    let id x = x
end

let a : int = PolyImpl.id 10
let b : string = PolyImpl.id "hello"
`
	if _, err := checkSource(t, polySigOkSrc); err != nil {
		t.Fatalf("expected polymorphic sig export to remain polymorphic, got: %v", err)
	}
}

func TestModuleSignatureParameterizedAbstractAndTransparentTypes(t *testing.T) {
	t.Parallel()
	// 1. Parameterized abstract type Stack.t<'a>
	stackValidSrc := `
module type STACK = sig
    type t<'a>
    val empty : unit -> t<'a>
    val push : 'a -> t<'a> -> t<'a>
    val pop : t<'a> -> ('a * t<'a>) option
end

module Stack : STACK = struct
    type t<'a> = 'a list
    let empty () = []
    let push x s = x :: s
    let pop s =
        match s with
        | [] -> None
        | h :: rest -> Some (h, rest)
end

let s0 = Stack.empty ()
let s1 = Stack.push 10 s0
let s2 = Stack.push 20 s1
let top = Stack.pop s2
`
	if _, err := checkSource(t, stackValidSrc); err != nil {
		t.Fatalf("expected parameterized abstract Stack to type-check, got: %v", err)
	}

	// 2. Parameterized abstract type cannot be treated as raw list outside Stack.
	stackLeakSrc := `
module type STACK = sig
    type t<'a>
    val empty : unit -> t<'a>
    val push : 'a -> t<'a> -> t<'a>
end

module Stack : STACK = struct
    type t<'a> = 'a list
    let empty () = []
    let push x s = x :: s
end

let s = Stack.push 10 (Stack.empty ())
let bad = List.length s
`
	if _, err := checkSource(t, stackLeakSrc); err == nil {
		t.Fatalf("expected compile error passing abstract Stack.t<int> to List.length")
	}

	// 3. Transparent type spec (`type t = int`) remains transparent outside module.
	transparentSrc := `
module type SCORE = sig
    type t = int
    val zero : t
    val add : t -> t -> t
end

module Score : SCORE = struct
    type t = int
    let zero = 0
    let add a b = a + b
end

let x : Score.t = Score.add Score.zero 10
let y : int = x + 5
`
	if _, err := checkSource(t, transparentSrc); err != nil {
		t.Fatalf("expected transparent type spec to unify with int outside module, got: %v", err)
	}

	// 4. Transparent type mismatch fails.
	transparentMismatchSrc := `
module type SCORE = sig
    type t = int
    val zero : t
end

module BadScore : SCORE = struct
    type t = string
    let zero = "zero"
end
`
	if _, err := checkSource(t, transparentMismatchSrc); err == nil {
		t.Fatalf("expected error when transparent type spec t = int is implemented as string")
	}

	// 5. Inline anonymous signature + `open` only imports public symbols.
	inlineAndOpenSrc := `
module Secret : sig
    type token
    val issue : int -> token
    val verify : token -> int
end = struct
    type token = int
    let salt = 1337
    let issue x = x + salt
    let verify t = t - salt
end

open Secret
let tok = issue 42
let res : int = verify tok
`
	if _, err := checkSource(t, inlineAndOpenSrc); err != nil {
		t.Fatalf("expected inline sig and open to type-check, got: %v", err)
	}
}

func TestModuleSignatureWithFunctors(t *testing.T) {
	t.Parallel()
	// 1. Valid functor parameter and output signature checking declared in FML.
	validFunctorSrc := `
module type COMPARABLE = sig
    type t
    val compare : t -> t -> int
end

module type CHECKER = sig
    type item
    val isEqual : item -> item -> bool
end

module IntOrd = struct
    type t = int
    let compare a b = a - b
end

module MakeChecker (Ord: COMPARABLE) : CHECKER = struct
    type item = Ord.t
    let helper a b = Ord.compare a b
    let isEqual a b = (helper a b) == 0
end

module IntCheck = MakeChecker(IntOrd)
`
	if _, err := checkSource(t, validFunctorSrc); err != nil {
		t.Fatalf("expected functor with FML module type signatures to pass, got: %v", err)
	}

	// 2. Functor argument failing parameter signature must fail.
	badFunctorArgSrc := `
module type COMPARABLE = sig
    type t
    val compare : t -> t -> int
end

module BadOrd = struct
    type t = int
    let compare a b = "not-an-int"
end

module MakeChecker (Ord: COMPARABLE) = struct
    let isEqual a b = (Ord.compare a b) == 0
end

module IntCheck = MakeChecker(BadOrd)
`
	if _, err := checkSource(t, badFunctorArgSrc); err == nil {
		t.Fatalf("expected functor instantiation to fail when argument violates COMPARABLE")
	}

	// 3. Functor output signature hides internal helper.
	functorLeakSrc := `
module type COMPARABLE = sig
    type t
    val compare : t -> t -> int
end

module type CHECKER = sig
    val isEqual : int -> int -> bool
end

module IntOrd = struct
    type t = int
    let compare a b = a - b
end

module MakeChecker (Ord: COMPARABLE) : CHECKER = struct
    let helper a b = Ord.compare a b
    let isEqual a b = (helper a b) == 0
end

module IntCheck = MakeChecker(IntOrd)
let bad = IntCheck.helper 1 2
`
	if _, err := checkSource(t, functorLeakSrc); err == nil {
		t.Fatalf("expected compile error accessing private helper on functor sealed with CHECKER")
	}
}

func TestModuleSignatureTransparentRecordAndDU(t *testing.T) {
	t.Parallel()
	// Valid transparent record and DU in signature
	okSrc := `
module type GEOM = sig
    type point = { x: int; y: int }
    type color = Red | Green | Blue
    val origin : point
    val defaultColor : color
end

module Geom : GEOM = struct
    type point = { x: int; y: int }
    type color = Red | Green | Blue
    let origin = { x = 0; y = 0 }
    let defaultColor = Green
end

let ox : int = Geom.origin.x
let c = match Geom.defaultColor with
    | Red -> 1
    | Green -> 2
    | Blue -> 3
`
	if _, err := checkSource(t, okSrc); err != nil {
		t.Fatalf("expected transparent record/DU signature to pass, got: %v", err)
	}

	// Mismatched record field fails
	badRecSrc := `
module type GEOM = sig
    type point = { x: int; y: int }
    val origin : point
end

module BadGeom : GEOM = struct
    type point = { x: int; z: int }
    let origin = { x = 0; z = 0 }
end
`
	if _, err := checkSource(t, badRecSrc); err == nil {
		t.Fatalf("expected error for mismatched transparent record field")
	}

	// Missing DU constructor fails
	badDUSrc := `
module type COLOR = sig
    type color = Red | Green | Blue
    val favorite : color
end

module BadColor : COLOR = struct
    type color = Red | Green
    let favorite = Red
end
`
	if _, err := checkSource(t, badDUSrc); err == nil {
		t.Fatalf("expected error for missing constructor Blue in transparent DU")
	}
}

func TestFunctorScopedTypeAliasSubstitution(t *testing.T) {
	t.Parallel()
	// 1. Multiple instantiations, transitive aliases, parameterized aliases, and `open`.
	src := `
module type S = sig
    type t
end

module IntMod = struct
    type t = int
end

module StrMod = struct
    type t = string
end

module F (X: S) = struct
    type Alias = X.t
    type AliasList = Alias list
    type Pair<'a> = Alias * 'a
    let id (x: Alias) : Alias = x
    let mkPair (x: Alias) (y: 'a) : Pair<'a> = (x, y)
end

module R1 = F(IntMod)
module R2 = F(StrMod)

let v1 : R1.Alias = 42
let v2 : R2.Alias = "hello"
let xs1 : R1.AliasList = [1; 2; 3]
let xs2 : R2.AliasList = ["a"; "b"]
let p1 : R1.Pair<bool> = R1.mkPair v1 true
let p2 : R2.Pair<int> = R2.mkPair v2 7
let out1 : int = R1.id v1
let out2 : string = R2.id v2

open R1
let opened : Alias = 99
`
	if _, err := checkSource(t, src); err != nil {
		t.Fatalf("expected functor-scoped type alias substitution to pass, got: %v", err)
	}

	// 2. Type mismatch against instantiated alias must fail.
	mismatchSrc := `
module type S = sig
    type t
end
module IntMod = struct
    type t = int
end
module F (X: S) = struct
    type Alias = X.t
end
module R = F(IntMod)
let bad : R.Alias = "not-an-int"
`
	if _, err := checkSource(t, mismatchSrc); err == nil {
		t.Fatalf("expected type mismatch when assigning string to R.Alias (int)")
	}

	// 3. Chained functors preserve captured alias environments.
	chainedSrc := `
module type S = sig
    type t
end
module IntMod = struct
    type t = int
end
module Wrap (X: S) = struct
    type t = X.t list
end
module Wrap2 (Y: S) = struct
    type item = Y.t
end
module M1 = Wrap(IntMod)
module M2 = Wrap2(M1)
let nums : M2.item = [10; 20]
`
	if _, err := checkSource(t, chainedSrc); err != nil {
		t.Fatalf("expected chained functor type alias substitution to pass, got: %v", err)
	}

	// 4. Sealed functor exposing a transparent alias resolves cleanly outside.
	sealedSrc := `
module type S = sig
    type t
end
module type OUT = sig
    type Alias = int
    val id : Alias -> Alias
end
module IntMod = struct
    type t = int
end
module F (X: S) : OUT = struct
    type Alias = X.t
    let id (x: Alias) : Alias = x
end
module R = F(IntMod)
let n : R.Alias = R.id 123
`
	if _, err := checkSource(t, sealedSrc); err != nil {
		t.Fatalf("expected sealed functor transparent alias to pass, got: %v", err)
	}
}

func TestInstantiateFunctorDirect(t *testing.T) {
	t.Parallel()
	src := `
module type NUM = sig
    val value : int
end
module Ten = struct
    let value = 10
end
module Double (X: NUM) = struct
    let doubled = X.value * 2
end
`
	chk, err := checkSource(t, src)
	if err != nil {
		t.Fatalf("setup check failed: %v", err)
	}
	target := chk.AST.Strings.InternString("DirectInst")
	functorName := chk.AST.Strings.InternString("Double")
	argName := chk.AST.Strings.InternString("Ten")
	if err := chk.Functors.InstantiateFunctor(target, functorName, argName); err != nil {
		t.Fatalf("InstantiateFunctor failed: %v", err)
	}
	if _, ok := chk.Functors.Modules[target]; !ok {
		t.Fatalf("expected DirectInst module to be registered after InstantiateFunctor")
	}
}
