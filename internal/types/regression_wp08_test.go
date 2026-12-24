package types

import (
	"encoding/json"
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
)

func checkWP08(t *testing.T, src string) (*Checker, TypeID, error) {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	c := NewChecker(p.Arena, nil)
	c.AttachSource(p.Source(), p.Tokens())
	ty, err := c.Infer(root)
	return c, ty, err
}

func TestWP08_FE10_ModuleSignaturesAndFunctors(t *testing.T) {
	t.Parallel()

	t.Run("unregistered_functor_param_sig_errors", func(t *testing.T) {
		t.Parallel()
		src := `
module F (X: NONEXISTENT_SIG) = struct
    let y = 1
end
`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected error for unregistered functor signature NONEXISTENT_SIG")
		}
	})

	t.Run("transparent_du_extra_constructor_rejected", func(t *testing.T) {
		t.Parallel()
		src := `
module type COLOR = sig
    type color = Red | Green
    val c : color
end

module BadColor : COLOR = struct
    type color = Red | Green | SecretBlue
    let c = Red
end
`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected error when transparent DU exposes extra constructor SecretBlue")
		}
	})

	t.Run("val_mutable_preserved_and_checked", func(t *testing.T) {
		t.Parallel()
		okSrc := `
module type STATE = sig
    val mutable counter : int
end

module State : STATE = struct
    let mutable counter = 0
end

State.counter <- 42
State.counter
`
		if _, _, err := checkWP08(t, okSrc); err != nil {
			t.Fatalf("expected val mutable in signature to allow mutation, got: %v", err)
		}

		badSrc := `
module type STATE = sig
    val mutable counter : int
end

module BadState : STATE = struct
    let counter = 0
end
`
		if _, _, err := checkWP08(t, badSrc); err == nil {
			t.Fatalf("expected error when immutable let implements val mutable signature")
		}
	})

	t.Run("functor_cleanupParamTypes_preserves_outer_types", func(t *testing.T) {
		t.Parallel()
		// Outer module X declares type t = int. Instantiating F(X: S) must NOT clobber X.t!
		src := `
module X = struct
    type t = int
    let v = 1
end

module type S = sig
    type t
    val v : t
end

module Other = struct
    type t = string
    let v = "hi"
end

module F (X: S) = struct
    type item = X.t
    let get () = X.v
end

module R = F(Other)
let keepOuter : X.t = 123
keepOuter
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected outer X.t to survive functor instantiation with same param name X, got: %v", err)
		}
	})

	t.Run("functor_sealed_cleanupParamTypes_preserves_outer_types", func(t *testing.T) {
		t.Parallel()
		src := `
module X = struct
    type t = int
    let v = 1
end

module type S = sig
    type t
    val v : t
end

module type OUT = sig
    val tag : int
end

module Other = struct
    type t = string
    let v = "hi"
end

module F (X: S) : OUT = struct
    let tag = 7
end

module R = F(Other)
let keepOuter : X.t = 456
keepOuter
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected outer X.t to survive sealed functor instantiation, got: %v", err)
		}
	})

	t.Run("verifyArgModuleSignature_checks_transparent_types_records_and_dus", func(t *testing.T) {
		t.Parallel()
		badAlias := `
module type NEED_INT = sig
    type t = int
    val v : t
end
module StrMod = struct
    type t = string
    let v = "nope"
end
module F (X: NEED_INT) = struct
    let res = X.v
end
module R = F(StrMod)
`
		if _, _, err := checkWP08(t, badAlias); err == nil {
			t.Fatalf("expected functor arg mismatch when transparent type t=int is given t=string")
		}

		badRec := `
module type NEED_PT = sig
    type pt = { x: int; y: int }
    val origin : pt
end
module BadPt = struct
    type pt = { x: int; z: string }
    let origin = { x = 0; z = "bad" }
end
module F (X: NEED_PT) = struct
    let res = X.origin
end
module R = F(BadPt)
`
		if _, _, err := checkWP08(t, badRec); err == nil {
			t.Fatalf("expected functor arg mismatch when transparent record fields differ")
		}

		badDU := `
module type NEED_DU = sig
    type flag = On | Off
    val d : flag
end
module BadDU = struct
    type flag = On | Off | Extra
    let d = On
end
module F (X: NEED_DU) = struct
    let res = X.d
end
module R = F(BadDU)
`
		if _, _, err := checkWP08(t, badDU); err == nil {
			t.Fatalf("expected functor arg mismatch when transparent DU has extra constructor")
		}
	})
}

func TestWP08_FE13_ForInAndComputationExpressions(t *testing.T) {
	t.Parallel()

	t.Run("for_in_non_iterable_rejected", func(t *testing.T) {
		t.Parallel()
		for _, src := range []string{
			`for x in 42 do ()`,
			`for x in true do ()`,
			`for x in Some 1 do ()`,
		} {
			if _, _, err := checkWP08(t, src); err == nil {
				t.Fatalf("expected error for non-iterable for-in: %s", src)
			}
		}
	})

	t.Run("for_in_iterables_accepted", func(t *testing.T) {
		t.Parallel()
		src := `
let mutable sum = 0
for x in [1; 2; 3] do sum <- sum + x
for x in [| 4; 5 |] do sum <- sum + x
for x in seq { yield 6 } do sum <- sum + x
for ch in "abc" do printfn ch
sum
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected valid iterables in for-in to pass, got: %v", err)
		}
	})

	t.Run("bogus_builder_rejected", func(t *testing.T) {
		t.Parallel()
		src := `bogusBuilder { let! x = 1; return x }`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected error for unknown computation expression builder bogusBuilder")
		}
	})

	t.Run("option_ce_bind_non_option_rejected", func(t *testing.T) {
		t.Parallel()
		src := `option { let! x = "bad"; return x }`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected error when option CE binds non-option string")
		}
	})

	t.Run("result_ce_bind_non_result_rejected", func(t *testing.T) {
		t.Parallel()
		src := `result { let! x = 42; return x }`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected error when result CE binds non-result int")
		}
	})

	t.Run("result_ce_mismatched_error_types_rejected", func(t *testing.T) {
		t.Parallel()
		src := `
let a : Result<int, string> = Ok 1
let b : Result<int, int> = Error 2
result {
    let! x = a
    let! y = b
    return x + y
}
`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected error when result CE binds mismatched error types string vs int")
		}
	})

	t.Run("let_bang_and_yield_outside_ce_rejected", func(t *testing.T) {
		t.Parallel()
		for _, src := range []string{
			`let! x = Some 1 in x`,
			`yield 42`,
			`return 42`,
		} {
			if _, _, err := checkWP08(t, src); err == nil {
				t.Fatalf("expected error for CE keyword outside CE/seq: %s", src)
			}
		}
	})

	t.Run("custom_builder_and_builtin_builders_typecheck", func(t *testing.T) {
		t.Parallel()
		src := `
let doubled = { Bind = fn m f -> f (m * 2); Return = fn x -> x; ReturnFrom = fn x -> x; Zero = fn () -> 0 }
let c : int = doubled {
    let! x = 3
    let! y = 4
    return x + y
}
let o : int option = option {
    let! a = Some 10
    let! b = Some 20
    return a + b
}
let r : Result<int, string> = result {
    let! a = Ok 1
    return a + 2
}
(c, o, r)
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected valid builtin and custom CEs to pass, got: %v", err)
		}

		badCustom := `
let doubled = { Bind = fn m f -> f (m * 2); Return = fn x -> x; ReturnFrom = fn x -> x; Zero = fn () -> 0 }
doubled {
    let! x = "not_an_int"
    return x
}
`
		if _, _, err := checkWP08(t, src[:0]+badCustom); err == nil {
			t.Fatalf("expected error when custom builder Bind rejects string")
		}
	})
}

func TestWP08_FE14_UnitsOfMeasureHardening(t *testing.T) {
	t.Parallel()

	t.Run("undeclared_unit_rejected", func(t *testing.T) {
		t.Parallel()
		if _, _, err := checkWP08(t, `let x = 5.0<furlong>`); err == nil {
			t.Fatalf("expected error for undeclared unit of measure 'furlong'")
		}
		if _, _, err := checkWP08(t, `let f (x: float<fortnight>) = x`); err == nil {
			t.Fatalf("expected error for undeclared unit of measure 'fortnight' in annotation")
		}
	})

	t.Run("polymorphic_mul_soundness_unannotated_and_measure_var", func(t *testing.T) {
		t.Parallel()
		// Unannotated `let sq x = x * x in sq 3.0<m>` must NOT return float<m>!
		// Either it infers float<m^2> or rejects the unsound unification.
		unannotSrc := `
[<Measure>] type m
let sq x = x * x
sq 3.0<m>
`
		chk, ty, err := checkWP08(t, unannotSrc)
		if err == nil {
			got := chk.Types.Format(ty)
			if got != "float<m^2>" {
				t.Fatalf("unsound polymorphic square: got %s, want float<m^2> or compile error", got)
			}
		}

		// Annotated with measure variable `'u`: MUST infer float<m^2>!
		annotSrc := `
[<Measure>] type m
let sq (x: float<'u>) = x * x
sq 3.0<m>
`
		chk2, ty2, err2 := checkWP08(t, annotSrc)
		if err2 != nil {
			t.Fatalf("expected measure-polymorphic sq to pass, got: %v", err2)
		}
		if got := chk2.Types.Format(ty2); got != "float<m^2>" {
			t.Fatalf("expected float<m^2>, got %s", got)
		}

		// Measure-polymorphic division cancels identical units -> dimensionless float
		cancelSrc := `
[<Measure>] type m
let ratio (a: float<'u>) (b: float<'u>) = a / b
ratio 10.0<m> 2.0<m>
`
		chk3, ty3, err3 := checkWP08(t, cancelSrc)
		if err3 != nil {
			t.Fatalf("expected measure-polymorphic ratio to pass, got: %v", err3)
		}
		if got := chk3.Types.Format(ty3); got != "float" {
			t.Fatalf("expected dimensionless float, got %s", got)
		}

		// Measure-polymorphic mismatch must fail
		mismatchSrc := `
[<Measure>] type m
[<Measure>] type s
let ratio (a: float<'u>) (b: float<'u>) = a / b
ratio 10.0<m> 2.0<s>
`
		if _, _, err := checkWP08(t, mismatchSrc); err == nil {
			t.Fatalf("expected error passing m and s to float<'u> -> float<'u>")
		}
	})

	t.Run("negative_exponents_parens_and_nested_generics_typecheck", func(t *testing.T) {
		t.Parallel()
		src := `
[<Measure>] type kg
[<Measure>] type m
[<Measure>] type s
let a : float<m * s^-2> = 9.8<m / s^2>
let b : float<kg / (m * s)> = 1.0<kg * m^-1 * s^-1>
let xs : list<float<kg>> = [1.0<kg>; 2.0<kg>]
(a + 0.2<m / s^2>, b + 2.0<kg / (m * s)>, xs)
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected negative exponents, parens, and nested generic measures to unify, got: %v", err)
		}
	})

	t.Run("int16_exponent_range_and_overflow_check", func(t *testing.T) {
		t.Parallel()
		// Exponent > 127 (would overflow int8) must work with int16!
		okSrc := `
[<Measure>] type m
let a = 1.0<m^100>
let b = a * a
let c : float<m^200> = b
c
`
		chk, ty, err := checkWP08(t, okSrc)
		if err != nil {
			t.Fatalf("expected int16 exponent 200 to succeed without int8 overflow, got: %v", err)
		}
		if got := chk.Types.Format(ty); got != "float<m^200>" {
			t.Fatalf("expected float<m^200>, got %s", got)
		}

		// Exponent overflowing int16 (> 32767) must return an error!
		overflowSrc := `
[<Measure>] type m
let a = 1.0<m^20000>
let b = a * a
b
`
		if _, _, err := checkWP08(t, overflowSrc); err == nil {
			t.Fatalf("expected exponent overflow error for m^20000 * m^20000")
		}
	})
}

func TestWP08_FE16_ExhaustivenessHardening(t *testing.T) {
	t.Parallel()

	t.Run("and_pattern_on_lists_not_dropped", func(t *testing.T) {
		t.Parallel()
		src := `
let classify xs =
    match xs with
    | [] -> 0
    | [_] -> 1
    | (h :: t) & [_; _] -> h + List.length t
    | _ :: _ :: _ :: _ -> 3
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected exhaustive list match with (h::t) & [_;_] to pass, got: %v", err)
		}
	})

	t.Run("and_pattern_on_du_refined", func(t *testing.T) {
		t.Parallel()
		src := `
type Box = Box of bool
let f b =
    match b with
    | Box x & Box true -> 1
    | Box false -> 0
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected exhaustive DU match with & pattern to pass, got: %v", err)
		}
	})

	t.Run("neg_zero_and_pos_zero_float_redundancy", func(t *testing.T) {
		t.Parallel()
		src := `
let f x =
    match x with
    | 0.0 -> 1
    | -0.0 -> 2
    | _ -> 3
`
		_, _, err := checkWP08(t, src)
		if err == nil || !strings.Contains(err.Error(), "redundant") {
			t.Fatalf("expected redundant arm error for -0.0 after 0.0, got: %v", err)
		}
	})

	t.Run("mixed_active_pattern_redundancy_and_exhaustiveness", func(t *testing.T) {
		t.Parallel()
		redundantSrc := `
let (|Even|Odd|) n = if n % 2 == 0 then Even else Odd
let (|Small|Large|) n = if n < 10 then Small else Large
let f x =
    match x with
    | Even -> 1
    | Odd -> 2
    | Small -> 3
`
		_, _, err := checkWP08(t, redundantSrc)
		if err == nil || !strings.Contains(err.Error(), "redundant") {
			t.Fatalf("expected redundant arm error for Small after total Even|Odd, got: %v", err)
		}

		exhaustiveMixedSrc := `
let (|Even|Odd|) n = if n % 2 == 0 then Even else Odd
let (|Small|Large|) n = if n < 10 then Small else Large
let f x =
    match x with
    | Small -> 0
    | Even -> 1
    | Odd -> 2
`
		if _, _, err := checkWP08(t, exhaustiveMixedSrc); err != nil {
			t.Fatalf("expected exhaustive mixed active pattern (Small, Even, Odd) to pass, got: %v", err)
		}
	})

	t.Run("budget_exhaustion_warns_instead_of_false_error", func(t *testing.T) {
		t.Parallel()
		src := `
let f a b c =
    match (a, b, c) with
    | (true, true, true) -> 1
    | (true, true, false) -> 2
    | (true, false, true) -> 3
    | (true, false, false) -> 4
    | (false, true, true) -> 5
    | (false, true, false) -> 6
    | (false, false, true) -> 7
    | (false, false, false) -> 8
`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		chk.ExhaustiveBudget = 2 // force budget cap on an actually exhaustive match
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("expected warning (not false non-exhaustive error) on budget exhaustion, got: %v", err)
		}
		if len(chk.Warnings) == 0 {
			t.Fatalf("expected budget exhaustion warning in chk.Warnings")
		}
	})
}

func TestWP08_FE17_OOPHardening(t *testing.T) {
	t.Parallel()

	t.Run("inherit_non_record_rejected", func(t *testing.T) {
		t.Parallel()
		src := `
type Bad(x: int) =
    inherit 42
    member this.X () = x
`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected error for `inherit 42` in class declaration")
		}
	})

	t.Run("forward_member_reference_in_class_succeeds", func(t *testing.T) {
		t.Parallel()
		src := `
type Forward(x: int) =
    member this.A () = this.B () + 1
    member this.B () = x * 2
let f = Forward(20)
let n : int = f.A ()
n
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected forward this.B() call in class to resolve, got: %v", err)
		}
	})

	t.Run("unknown_interface_in_obj_expr_rejected", func(t *testing.T) {
		t.Parallel()
		src := `let x = { new NoSuchIface with member _.Run () = 1 }`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected error for unknown interface NoSuchIface in object expression")
		}
	})

	t.Run("type_ext_rollback_on_failure_and_sealed_module", func(t *testing.T) {
		t.Parallel()
		// Failed type extension must not register earlier members
		p1, r1, err := parser.ParseSource([]byte(`
type System.Int32 with
    member this.Good () = this + 1
    member this.Bad () = this + "oops"
`), nil)
		if err != nil {
			t.Fatalf("parse error: %v", err)
		}
		chk1 := NewChecker(p1.Arena, nil)
		if _, err := chk1.Infer(r1); err == nil {
			t.Fatalf("expected type error in Bad extension method")
		}
		intKey := chk1.AST.Strings.InternString("int")
		goodSym := chk1.AST.Strings.InternString("Good")
		if methods, ok := chk1.ExtensionMethods[intKey]; ok {
			if _, leaked := methods[goodSym]; leaked {
				t.Fatalf("expected failed TypeExt to rollback previously added Good extension method")
			}
		}

		// Sealed module type extension must not leak outside module
		sealedExtSrc := `
module type EMPTY = sig
    val ok : int
end

module Hidden : EMPTY = struct
    type System.Int32 with
        member this.SecretExt () = this * 2
    let ok = (5).SecretExt ()
end

let leaked = (5).SecretExt ()
`
		if _, _, err := checkWP08(t, sealedExtSrc); err == nil {
			t.Fatalf("expected extension method declared inside sealed module not to leak outside")
		}
	})
}

func TestWP08_FE18_TypeProviderHardening(t *testing.T) {
	t.Parallel()

	t.Run("unknown_provider_rejected", func(t *testing.T) {
		t.Parallel()
		src := `type DB = SqlProvider<"{\"a\": 1}">`
		if _, _, err := checkWP08(t, src); err == nil {
			t.Fatalf("expected unknown type provider SqlProvider to be rejected even with valid JSON arg")
		}
	})

	t.Run("scientific_notation_typed_as_float", func(t *testing.T) {
		t.Parallel()
		arena := ast.NewArena(32, 32, nil)
		chk := NewChecker(arena, nil)
		if got := chk.inferJSONValueType("sci", json.Number("1e-3")); got != TypeFloat {
			t.Fatalf("expected json.Number 1e-3 -> float, got %s", chk.Types.Format(got))
		}
		if got := chk.inferJSONValueType("sciPos", json.Number("1E5")); got != TypeFloat {
			t.Fatalf("expected json.Number 1E5 -> float, got %s", chk.Types.Format(got))
		}
		if got := inferScalarStringType("1e-3"); got != TypeFloat {
			t.Fatalf("expected CSV scalar 1e-3 -> float, got %s", chk.Types.Format(got))
		}

		src := `
type Sci = JsonProvider<"{\"eps\": 1e-3, \"count\": 42}">
let s = Sci.Sample
let e : float = s.eps
let c : int = s.count
(e, c)
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected JSON 1e-3 to type as float, got: %v", err)
		}
	})

	t.Run("null_mapped_to_option", func(t *testing.T) {
		t.Parallel()
		src := `
type Nullable = JsonProvider<"{\"note\": null}">
let n = Nullable.Sample
let check = match n.note with | Some _ -> 1 | None -> 0
check
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected JSON null field to type as option<'a>, got: %v", err)
		}
		badSrc := `
type Nullable = JsonProvider<"{\"note\": null}">
let n = Nullable.Sample
n.note + 1
`
		if _, _, err := checkWP08(t, badSrc); err == nil {
			t.Fatalf("expected error adding int to JSON null field (must be option<'a>, not unconstrained TyVar)")
		}
	})

	t.Run("csv_merges_schema_across_all_rows", func(t *testing.T) {
		t.Parallel()
		src := `
type MixedCsv = CsvProvider<"id,score,tag\n1,10,100\n2,2.5,abc">
let rows = MixedCsv.Sample
let r = List.head rows
let v : float = r.score
let tag : string = r.tag
(v, tag)
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected CsvProvider to widen int+float->float and int+string->string across rows, got: %v", err)
		}
	})

	t.Run("json_array_merges_schema_across_all_elements", func(t *testing.T) {
		t.Parallel()
		src := `
type MixedJson = JsonProvider<"{\"nums\": [1, 2.5], \"items\": [{\"a\": 1}, {\"a\": 2.5, \"b\": \"hi\"}]}">
let m = MixedJson.Sample
let n : float = List.head m.nums
let item = List.head m.items
let a : float = item.a
let b : string option = item.b
(n, a, b)
`
		if _, _, err := checkWP08(t, src); err != nil {
			t.Fatalf("expected JsonProvider to merge schemas across all array elements, got: %v", err)
		}
	})
}
