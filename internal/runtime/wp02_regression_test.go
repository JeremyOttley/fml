package runtime

import (
	"context"
	"errors"
	"math"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/types"
)

func compileWP02Program(t *testing.T, src string, opt bool) *ir.Program {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	if opt {
		ir.Optimize(prog)
	}
	return prog
}

func runBothEngines(t *testing.T, src string, check func(t *testing.T, mode string, val Value, err error)) {
	t.Helper()
	for _, opt := range []bool{false, true} {
		optLabel := "unopt"
		if opt {
			optLabel = "opt"
		}
		prog := compileWP02Program(t, src, opt)

		vmTree := NewVM(prog)
		vTree, errTree := vmTree.RunTreeWalk()
		check(t, "tree/"+optLabel, vTree, errTree)

		vmBC := NewVM(prog)
		vBC, errBC := vmBC.Run()
		check(t, "bytecode/"+optLabel, vBC, errBC)
	}
}

// BE-01: && and || must short-circuit in both Tree VM and Bytecode VM.
func TestWP02_BE01_LogicalShortCircuitRuntime(t *testing.T) {
	t.Parallel()
	src := `
let mutable hits = 0
let boom ret =
    hits <- hits + 1
    ret

let rec checkAnd n x = if n == 0 then x && boom true else checkAnd (n - 1) x
let rec checkOr n x = if n == 0 then x || boom false else checkOr (n - 1) x

let r1 = checkAnd 1 false
let h1 = hits
let r2 = checkOr 1 true
let h2 = hits
let r3 = checkAnd 1 true
let h3 = hits
let r4 = checkOr 1 false
let h4 = hits
(r1, h1, r2, h2, r3, h3, r4, h4)
`
	runBothEngines(t, src, func(t *testing.T, mode string, val Value, err error) {
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", mode, err)
		}
		want := "(false, 0, true, 0, true, 1, false, 2)"
		if got := val.String(); got != want {
			t.Fatalf("%s: expected %s, got %s", mode, want, got)
		}
	})
}

// BE-02: IRLet(..., Arg1 != NoInstr) and nested PrimSeqBlock must not leak inner bindings to outer scope.
func TestWP02_BE02_LetScopeLeakRuntime(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "let_in_shadow",
			src: `
let x = 10
let f () = (let x = 1 in x) + x
f ()
`,
			want: "11",
		},
		{
			name: "pattern_let_in_shadow",
			src: `
let x = 10
let f () = (let (x, _) = (1, 2) in x) + x
f ()
`,
			want: "11",
		},
		{
			name: "let_in_closure_capture",
			src: `
let x = 100
let make () =
    let a = (let x = 5 in x) + x
    let g () = (let x = 2 in x) + x + a
    g
(make ()) ()
`,
			want: "207",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			runBothEngines(t, tc.src, func(t *testing.T, mode string, val Value, err error) {
				if err != nil {
					t.Fatalf("%s: unexpected error: %v", mode, err)
				}
				if got := val.String(); got != tc.want {
					t.Fatalf("%s: expected %s, got %s", mode, tc.want, got)
				}
			})
		})
	}
}

// BE-03: CSE must not corrupt non-commutative string concatenation.
func TestWP02_BE03_StringConcatCSERuntime(t *testing.T) {
	t.Parallel()
	src := `
let f a b =
    let ab = a + b in
    let ba = b + a in
    ba
let rec g n a b =
    if n == 0 then
        let ab = a + b in
        let ba = b + a in
        (ab, ba)
    else
        g (n - 1) a b
(f "foo" "bar", g 1 "hello" "world")
`
	runBothEngines(t, src, func(t *testing.T, mode string, val Value, err error) {
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", mode, err)
		}
		want := "(barfoo, (helloworld, worldhello))"
		if got := val.String(); got != want {
			t.Fatalf("%s: expected %s, got %s", mode, want, got)
		}
	})
}

// BE-04: Float algebraic operations must preserve IEEE-754 NaN/Inf semantics and float types.
func TestWP02_BE04_FloatIEEE754SemanticsRuntime(t *testing.T) {
	t.Parallel()
	t.Run("inf_minus_inf_is_nan", func(t *testing.T) {
		src := `
let rec f n (x: float) = if n == 0 then x - x else f (n - 1) x
f 1 (1.0 / 0.0)
`
		runBothEngines(t, src, func(t *testing.T, mode string, val Value, err error) {
			if err != nil {
				t.Fatalf("%s: unexpected error: %v", mode, err)
			}
			fv, ok := val.(FloatVal)
			if !ok {
				t.Fatalf("%s: expected FloatVal(NaN), got %T (%v)", mode, val, val)
			}
			if !math.IsNaN(fv.V) {
				t.Fatalf("%s: expected NaN, got %v", mode, fv.V)
			}
		})
	})

	t.Run("nan_comparisons_and_cancel", func(t *testing.T) {
		src := `
let rec eqSelf n (x: float) = if n == 0 then x == x else eqSelf (n - 1) x
let rec neqSelf n (x: float) = if n == 0 then x <> x else neqSelf (n - 1) x
let rec cancel n (x: float) (y: float) = if n == 0 then (x - y) + y else cancel (n - 1) x y
let nanVal = 0.0 / 0.0
let infVal = 1.0 / 0.0
let c = cancel 1 1.0 infVal
(eqSelf 1 nanVal, neqSelf 1 nanVal, c <> c)
`
		runBothEngines(t, src, func(t *testing.T, mode string, val Value, err error) {
			if err != nil {
				t.Fatalf("%s: unexpected error: %v", mode, err)
			}
			want := "(false, true, true)"
			if got := val.String(); got != want {
				t.Fatalf("%s: expected %s, got %s", mode, want, got)
			}
		})
	})
}

// BE-06: 64-bit integer switch scrutinees must not alias uint32 tags.
func TestWP02_BE06_Switch64BitIntRuntime(t *testing.T) {
	t.Parallel()
	src := `
let rec f k n =
    if k == 0 then
        match n with
        | 0 -> "ZERO"
        | 1 -> "ONE"
        | 4294967295 -> "MAX32"
        | _ -> "OTHER"
    else
        f (k - 1) n

(f 1 0, f 1 1, f 1 4294967295, f 1 4294967296, f 1 4294967297, f 1 (-1))
`
	runBothEngines(t, src, func(t *testing.T, mode string, val Value, err error) {
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", mode, err)
		}
		want := "(ZERO, ONE, MAX32, OTHER, OTHER, OTHER)"
		if got := val.String(); got != want {
			t.Fatalf("%s: expected %s, got %s", mode, want, got)
		}
	})
}

// BE-07: Fatal errors inside finally must never be downgraded to catchable user exceptions,
// and non-fatal exceptions in finally must supersede non-fatal body exceptions consistently.
func TestWP02_BE07_FinallyFatalAndSupersedeRuntime(t *testing.T) {
	t.Parallel()

	t.Run("fatal_step_limit_in_finally_never_enters_catch", func(t *testing.T) {
		src := `
try
    try
        failwith "body_exn"
    finally
        let mutable i = 0
        while i < 100000 do
            i <- i + 1
with _ -> "CAUGHT"
`
		for _, opt := range []bool{false, true} {
			prog := compileWP02Program(t, src, opt)

			vmTree := NewVM(prog)
			vmTree.MaxSteps = 200
			if v, err := vmTree.RunTreeWalk(); !errors.Is(err, ErrStepLimitExceeded) {
				t.Fatalf("tree(opt=%v): expected ErrStepLimitExceeded, got val=%v err=%v", opt, v, err)
			}

			vmBC := NewVM(prog)
			vmBC.MaxSteps = 200
			if v, err := vmBC.Run(); !errors.Is(err, ErrStepLimitExceeded) {
				t.Fatalf("bytecode(opt=%v): expected ErrStepLimitExceeded, got val=%v err=%v", opt, v, err)
			}
			// Before BE-07 fix, Bytecode VM downgraded ErrStepLimitExceeded into "body_exn",
			// jumped into the outer `with` handler, and burned an extra step (vmBC.Steps == MaxSteps+2).
			if vmBC.Steps != vmBC.MaxSteps+1 {
				t.Fatalf("bytecode(opt=%v): fatal step limit in finally entered catch handler (Steps=%d, MaxSteps=%d)", opt, vmBC.Steps, vmBC.MaxSteps)
			}
		}
	})

	t.Run("fatal_context_cancel_in_finally_uncatchable", func(t *testing.T) {
		// Cancel ctx inside finally via a builtin after body raises a user exception,
		// then loop past the 1024-step ctx check boundary.
		// Before BE-07 fix, Bytecode VM downgraded ErrExecutionCancelled into "body_exn",
		// jumped to `with _ -> "CAUGHT"`, and returned "CAUGHT" with err == nil!
		src := `
try
    try
        failwith "body_exn"
    finally
        print ""
        let mutable i = 0
        while i < 5000 do
            i <- i + 1
with _ -> "CAUGHT"
`
		for _, opt := range []bool{false, true} {
			prog := compileWP02Program(t, src, opt)

			runWithCancelInFinally := func(mode string, execFn func(*VM) (Value, error)) {
				ctx, cancel := context.WithCancel(context.Background())
				defer cancel()
				vm := NewVM(prog)
				vm.Ctx = ctx
				printSym := prog.Strings.InternString("print")
				vm.Globals[printSym] = &BuiltinVal{
					Name:  "print",
					Arity: 1,
					Fn: func(vm *VM, args []Value) (Value, error) {
						cancel()
						return Unit, nil
					},
				}
				v, err := execFn(vm)
				if !errors.Is(err, ErrExecutionCancelled) {
					t.Fatalf("%s(opt=%v): expected ErrExecutionCancelled, got val=%v err=%v", mode, opt, v, err)
				}
			}

			runWithCancelInFinally("tree", (*VM).RunTreeWalk)
			runWithCancelInFinally("bytecode", (*VM).Run)
		}
	})

	t.Run("non_fatal_finally_supersedes_non_fatal_body", func(t *testing.T) {
		src := `
try
    try
        failwith "body_exn"
    finally
        failwith "finally_exn"
with
| Failure msg -> msg
`
		runBothEngines(t, src, func(t *testing.T, mode string, val Value, err error) {
			if err != nil {
				t.Fatalf("%s: unexpected error: %v", mode, err)
			}
			if got := val.String(); got != "finally_exn" {
				t.Fatalf("%s: expected finally_exn, got %q", mode, got)
			}
		})
	})
}
