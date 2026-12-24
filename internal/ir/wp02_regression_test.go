package ir

import (
	"testing"

	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func compileWP02IR(t *testing.T, src string, optimize bool) *Program {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := Lower(p.Arena, chk.Types, root)
	if optimize {
		Optimize(prog)
	}
	return prog
}

// BE-01: && and || must desugar to short-circuiting IRSwitch, not eager PrimAnd/PrimOr.
func TestWP02_BE01_LogicalShortCircuitLowering(t *testing.T) {
	t.Parallel()
	src := `
let boom () = true
let f a = a && boom ()
let g a = a || boom ()
(f false, g true)
`
	prog := compileWP02IR(t, src, false)
	for i, ins := range prog.Instrs {
		if ins.Kind == IRPrim && (ins.SubOp == PrimAnd || ins.SubOp == PrimOr) {
			t.Fatalf("instr %d: expected && and || to desugar to IRSwitch, found eager IRPrim SubOp=%d", i, ins.SubOp)
		}
	}
	switchCount := 0
	for _, ins := range prog.Instrs {
		if ins.Kind == IRSwitch {
			switchCount++
		}
	}
	if switchCount < 2 {
		t.Fatalf("expected at least 2 IRSwitch instructions for && and ||, got %d", switchCount)
	}
}

// BE-02: IRLet(..., Arg1 != NoInstr) and nested value-producing PrimSeqBlock must not leak scope
// in alphaRenamer or closureConverter.
func TestWP02_BE02_LetScopeLeakAlphaAndClosure(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "let_in_rhs_plus_outer",
			src: `
let x = 10
let f () = (let x = 1 in x) + x
f ()
`,
		},
		{
			name: "pattern_let_in_seq_block_plus_outer",
			src: `
let x = 10
let f () = (let (x, _) = (1, 2) in x) + x
f ()
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Check closure conversion on unoptimized IR: f must capture outer x.
			progUnopt := compileWP02IR(t, tc.src, false)
			ConvertClosures(progUnopt)
			xSym := progUnopt.Strings.InternString("x")
			foundCapture := false
			for _, ins := range progUnopt.Instrs {
				if ins.Kind == IRFn && ins.Aux > 0 {
					for j := uint32(0); j < ins.Aux; j++ {
						if token.StringID(progUnopt.Extra[ins.Arg1+j]) == xSym {
							foundCapture = true
						}
					}
				}
			}
			if !foundCapture {
				t.Fatalf("expected closure converter to capture outer x in f")
			}

			// Check alphaRenameLocals directly: outer x reference in `+ x` must remain "x", not "x$1".
			progAlpha := compileWP02IR(t, tc.src, false)
			alphaRenameLocals(progAlpha)
			xSymAlpha := progAlpha.Strings.InternString("x")
			foundOuterAdd := false
			for _, ins := range progAlpha.Instrs {
				if ins.Kind == IRPrim && ins.SubOp == PrimAdd {
					rhs := progAlpha.Instrs[ins.Arg1]
					if rhs.Kind == IRVar && token.StringID(rhs.Data) == xSymAlpha {
						foundOuterAdd = true
					}
				}
			}
			if !foundOuterAdd {
				t.Fatalf("expected outer + x to retain original symbol x after alphaRenameLocals")
			}
		})
	}
}

// BE-03: CSE must not commute non-commutative PrimAdd on polymorphic/string operands.
func TestWP02_BE03_CSEDoesNotCommuteStringAdd(t *testing.T) {
	t.Parallel()
	src := `
let rec keep n a b =
    if n == 0 then
        let ab = a + b in
        let ba = b + a in
        ba
    else
        keep (n - 1) a b
keep 1 "foo" "bar"
`
	prog := compileWP02IR(t, src, true)
	aSym := prog.Strings.InternString("a")
	bSym := prog.Strings.InternString("b")
	foundBA := false
	for _, ins := range prog.Instrs {
		if ins.Kind == IRPrim && ins.SubOp == PrimAdd {
			lhs := prog.Instrs[ins.Arg0]
			rhs := prog.Instrs[ins.Arg1]
			if lhs.Kind == IRVar && rhs.Kind == IRVar {
				if token.StringID(lhs.Data) == bSym && token.StringID(rhs.Data) == aSym {
					foundBA = true
				}
			}
		}
	}
	if !foundBA {
		t.Fatalf("expected CSE to preserve b + a order for polymorphic/string PrimAdd")
	}
}

// BE-04: Algebraic simplification must not fold float x - x, x == x, x <> x, x <= x, or (x - y) + y.
func TestWP02_BE04_NoUnsoundFloatAlgebraicFolding(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name    string
		src     string
		wantSub uint16
	}{
		{
			name: "float_sub_self",
			src: `
let rec f n (x: float) = if n == 0 then x - x else f (n - 1) x
f 1 (1.0 / 0.0)
`,
			wantSub: PrimSub,
		},
		{
			name: "float_eq_self",
			src: `
let rec f n (x: float) = if n == 0 then x == x else f (n - 1) x
f 1 (0.0 / 0.0)
`,
			wantSub: PrimEq,
		},
		{
			name: "float_neq_self",
			src: `
let rec f n (x: float) = if n == 0 then x <> x else f (n - 1) x
f 1 (0.0 / 0.0)
`,
			wantSub: PrimNeq,
		},
		{
			name: "float_le_self",
			src: `
let rec f n (x: float) = if n == 0 then x <= x else f (n - 1) x
f 1 (0.0 / 0.0)
`,
			wantSub: PrimLe,
		},
		{
			name: "float_sub_then_add",
			src: `
let rec f n (x: float) (y: float) = if n == 0 then (x - y) + y else f (n - 1) x y
f 1 1.0 (1.0 / 0.0)
`,
			wantSub: PrimAdd,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := compileWP02IR(t, tc.src, true)
			xSym := prog.Strings.InternString("x")
			found := false
			for _, ins := range prog.Instrs {
				if ins.Kind == IRPrim && ins.SubOp == tc.wantSub {
					lhs := prog.Instrs[ins.Arg0]
					rhs := prog.Instrs[ins.Arg1]
					if (lhs.Kind == IRVar && token.StringID(lhs.Data) == xSym) ||
						(rhs.Kind == IRVar && token.StringID(rhs.Data) == xSym) ||
						(lhs.Kind == IRPrim && lhs.SubOp == PrimSub) {
						found = true
						break
					}
				}
			}
			if !found {
				t.Fatalf("expected float primitive (SubOp=%d) NOT to be folded away", tc.wantSub)
			}
		})
	}
}

// BE-06: tryFoldSwitch must not truncate 64-bit integer scrutinees to uint32.
func TestWP02_BE06_SwitchFold64BitIntNoTruncation(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "2_pow_32_does_not_match_0",
			src:  `match 4294967296 with | 0 -> "ZERO" | _ -> "OTHER"`,
			want: "OTHER",
		},
		{
			name: "2_pow_32_plus_1_does_not_match_1",
			src:  `match 4294967297 with | 1 -> "ONE" | _ -> "OTHER"`,
			want: "OTHER",
		},
		{
			name: "neg_1_does_not_match_max_uint32",
			src:  `match (-1) with | 4294967295 -> "MAX32" | _ -> "OTHER"`,
			want: "OTHER",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := compileWP02IR(t, tc.src, true)
			root := prog.Instrs[prog.Root]
			if root.Kind != IRConst || root.SubOp != ConstString {
				t.Fatalf("expected folded ConstString(%q), got %+v", tc.want, root)
			}
			got := prog.Strings.String(token.StringID(root.Data))
			if got != tc.want {
				t.Fatalf("expected %q, got %q", tc.want, got)
			}
		})
	}
}
