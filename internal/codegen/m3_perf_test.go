package codegen

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/types"
)

func compileSourceForCodegenTest(t testing.TB, src string, optimize bool) *ir.Program {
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
	if optimize {
		ir.Optimize(prog)
	} else {
		ir.ConvertClosures(prog)
	}
	return prog
}

func buildGuardedMatchSource(k int) string {
	var sb strings.Builder
	sb.WriteString("let classify (x: int) (y: int) =\n")
	sb.WriteString("    match (x, y) with\n")
	for i := 1; i <= k; i++ {
		fmt.Fprintf(&sb, "    | (%d, b) when b > 0 -> %d * 10 + b\n", i, i)
	}
	sb.WriteString("    | _ -> -1\n\n")
	sb.WriteString("classify 1 2 + classify 5 3 + classify 99 1\n")
	return sb.String()
}

func TestM3F02DAGSharedSwitchMemoizationAndDeadCases(t *testing.T) {
	t.Parallel()

	t.Run("guarded_match_linear_size_and_runtime_semantics", func(t *testing.T) {
		t.Parallel()
		// 18 guarded arms on a tuple pattern: without DAG fallback memoization
		// this expands O(2^18) = 262,144 times and blows up codegen/memory.
		var sb strings.Builder
		sb.WriteString("let classify (x: int) (y: int) =\n")
		sb.WriteString("    match (x, y) with\n")
		for i := 1; i <= 18; i++ {
			fmt.Fprintf(&sb, "    | (%d, b) when b > 0 -> %d * 100 + b\n", i, i)
		}
		sb.WriteString("    | _ -> -1\n\n")
		// Also test tail-recursive guarded match (continue aotTailLoop compatibility)
		sb.WriteString("let rec stepSum (n: int) (acc: int) =\n")
		sb.WriteString("    match n with\n")
		sb.WriteString("    | 0 -> acc\n")
		sb.WriteString("    | k when k > 10 -> stepSum (k - 2) (acc + k)\n")
		sb.WriteString("    | k when k > 5 -> stepSum (k - 1) (acc + k * 2)\n")
		sb.WriteString("    | k when k > 0 -> stepSum (k - 1) (acc + k)\n")
		sb.WriteString("    | _ -> acc\n\n")
		// Also test composite-returning guarded match (emitNativeCompositeAssign)
		sb.WriteString("let pairFor (x: int) =\n")
		sb.WriteString("    let p =\n")
		sb.WriteString("        match x with\n")
		sb.WriteString("        | v when v == 1 -> (10, 20)\n")
		sb.WriteString("        | v when v == 2 -> (30, 40)\n")
		sb.WriteString("        | v when v == 3 -> (50, 60)\n")
		sb.WriteString("        | _ -> (0, 0)\n")
		sb.WriteString("    fst p + snd p\n\n")
		// Also test guarded ADT tag-switch (integer switch path with shared postFallback)
		sb.WriteString("type Shape = | Circle of int | Box of int | Empty\n")
		sb.WriteString("let scoreShape (s: Shape) =\n")
		sb.WriteString("    match s with\n")
		sb.WriteString("    | Circle r when r > 10 -> r * 3\n")
		sb.WriteString("    | Circle r when r > 0 -> r * 2\n")
		sb.WriteString("    | Box w when w > 5 -> w + 100\n")
		sb.WriteString("    | _ -> -9\n\n")
		// Also test guarded unit statement match inside a loop (emitNativeStmtWithFB)
		sb.WriteString("let sumGuardedStmt (n: int) =\n")
		sb.WriteString("    let mutable acc = 0\n")
		sb.WriteString("    for i = 1 to n do\n")
		sb.WriteString("        match (i, i % 2) with\n")
		sb.WriteString("        | (k, 0) when k > 4 -> acc <- acc + k * 10\n")
		sb.WriteString("        | (k, 1) when k > 2 -> acc <- acc + k\n")
		sb.WriteString("        | _ -> acc <- acc + 1\n")
		sb.WriteString("    acc\n\n")
		// Also test multiple sequential guarded matches inside ONE native function
		// (verifies function-scoped Go labels aotSW_* stay unique across sequential
		// composite lets, guarded unit statements, and guarded return matches).
		sb.WriteString("let multiSeqGuarded (x: int) (y: int) =\n")
		sb.WriteString("    let p1 =\n")
		sb.WriteString("        match (x, y) with\n")
		sb.WriteString("        | (1, b) when b > 0 -> (b, b + 1)\n")
		sb.WriteString("        | (2, b) when b > 0 -> (b * 2, b * 3)\n")
		sb.WriteString("        | _ -> (0, 0)\n")
		sb.WriteString("    let p2 =\n")
		sb.WriteString("        match (y, x) with\n")
		sb.WriteString("        | (5, a) when a > 0 -> (a + 10, a + 20)\n")
		sb.WriteString("        | (6, a) when a > 0 -> (a + 30, a + 40)\n")
		sb.WriteString("        | _ -> (1, 1)\n")
		sb.WriteString("    let mutable bonus = 0\n")
		sb.WriteString("    match (x, y) with\n")
		sb.WriteString("    | (1, b) when b > 3 -> bonus <- bonus + 100\n")
		sb.WriteString("    | (2, b) when b > 3 -> bonus <- bonus + 200\n")
		sb.WriteString("    | _ -> bonus <- bonus + 5\n")
		sb.WriteString("    match (x, y) with\n")
		sb.WriteString("    | (1, b) when b > 4 -> fst p1 + snd p1 + fst p2 + snd p2 + bonus\n")
		sb.WriteString("    | (2, b) when b > 4 -> fst p1 + snd p1 + fst p2 + snd p2 + bonus + 1000\n")
		sb.WriteString("    | _ -> bonus\n\n")
		// Also test lazy fallback evaluation: matched arm must NEVER evaluate div-by-zero fallback
		sb.WriteString("let safeGuard (x: int) =\n")
		sb.WriteString("    match x with\n")
		sb.WriteString("    | v when v == 1 -> 111\n")
		sb.WriteString("    | v when v == 2 -> 222\n")
		sb.WriteString("    | _ -> 1 / 0\n\n")
		sb.WriteString("printfn $\"{classify 1 5}:{classify 18 7}:{classify 18 0}:{classify 99 1}:{stepSum 14 0}:{pairFor 2}:{pairFor 9}:{safeGuard 1}:{safeGuard 2}:{scoreShape (Circle 12)}:{scoreShape (Circle 4)}:{scoreShape (Box 2)}:{sumGuardedStmt 6}:{multiSeqGuarded 1 5}:{multiSeqGuarded 2 6}:{multiSeqGuarded 9 1}\"\n")

		src := sb.String()
		prog := compileSourceForCodegenTest(t, src, true)
		goSrcBytes, err := EmitGoSource(prog)
		if err != nil {
			t.Fatalf("EmitGoSource failed: %v", err)
		}
		goSrc := string(goSrcBytes)
		if len(goSrc) > 256*1024 {
			t.Fatalf("expected linear O(k) Go source for 18 guarded arms, got %d bytes", len(goSrc))
		}
		if !strings.Contains(goSrc, "func aotFn_") {
			t.Fatalf("expected native aotFn_ emission for guarded match functions")
		}
		if !strings.Contains(goSrc, "break aotSW_") {
			t.Fatalf("expected DAG-shared fallback labeled break (break aotSW_) in generated Go source")
		}

		tmpDir := t.TempDir()
		srcPath := filepath.Join(tmpDir, "guarded.fml")
		binPath := filepath.Join(tmpDir, "guarded_bin")
		if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
			t.Fatalf("write source failed: %v", err)
		}
		if err := BuildBinary(srcPath, binPath); err != nil {
			t.Fatalf("BuildBinary failed: %v", err)
		}
		out, err := exec.Command(binPath).CombinedOutput()
		if err != nil {
			t.Fatalf("binary execution failed: %v\noutput: %s", err, string(out))
		}
		// classify 1 5 = 105, classify 18 7 = 1807, classify 18 0 = -1, classify 99 1 = -1
		// stepSum 14 0 = 121, pairFor 2 = 70, pairFor 9 = 0, safeGuard 1 = 111, safeGuard 2 = 222
		// scoreShape (Circle 12) = 36, scoreShape (Circle 4) = 8, scoreShape (Box 2) = -9
		// sumGuardedStmt 6: i=1(+1), i=2(+1), i=3(+3), i=4(+1), i=5(+5), i=6(+60) = 71
		// multiSeqGuarded 1 5: p1=(5,6), p2=(11,21), bonus=100 -> 5+6+11+21+100 = 143
		// multiSeqGuarded 2 6: p1=(12,18), p2=(32,42), bonus=200 -> 12+18+32+42+200+1000 = 1304
		// multiSeqGuarded 9 1: bonus=5 -> 5
		want := "105:1807:-1:-1:121:70:0:111:222:36:8:-9:71:143:1304:5"
		if got := strings.TrimSpace(string(out)); got != want {
			t.Fatalf("unexpected output: got %q, want %q", got, want)
		}
	})

	t.Run("dead_case_trimming_and_escaping_native_fn", func(t *testing.T) {
		t.Parallel()
		// Expressions inlined by unboxedValueExpr / aotFn_* calls should have their
		// child IR instructions trimmed from evalAOTInner's switch table.
		src := `
let helper1 (x: int) =
    let a = x + 1
    let b = a * 2
    let c = b - 3
    c + x

let helper2 (x: int) (y: int) =
    if x > y then helper1 x + helper1 y
    else helper1 y - helper1 x

let r1 = (1 + 2) * (3 + 4) + (5 * 6)
let r2 = helper2 (10 + 10) (3 + 4)
r1 + r2
`
		prog := compileSourceForCodegenTest(t, src, false)
		reachable := computeReachableInstrs(prog)
		reachCount := 0
		for _, r := range reachable {
			if r {
				reachCount++
			}
		}
		goSrcBytes, err := EmitGoSource(prog)
		if err != nil {
			t.Fatalf("EmitGoSource failed: %v", err)
		}
		code := string(goSrcBytes)
		start := strings.Index(code, "func evalAOTInner(")
		end := strings.Index(code, "func buildProgram(")
		if start < 0 || end <= start {
			t.Fatalf("missing evalAOTInner/buildProgram markers")
		}
		inner := code[start:end]
		caseCount := strings.Count(inner, "\t\tcase ")
		if caseCount*2 >= reachCount {
			t.Fatalf("expected demand-driven trimming to remove >50%% of inlined dead cases, got %d cases out of %d reachable",
				caseCount, reachCount)
		}

		// Escaping native fn passed as a first-class value to a higher-order function
		// MUST still emit its dynamic closure case and execute correctly.
		escapingSrc := `
let inc (x: int) = x + 1
let applyTwice f v = f (f v)
let a = inc 10
let b = applyTwice inc 10
printfn $"{a}:{b}"
`
		tmpDir := t.TempDir()
		srcPath := filepath.Join(tmpDir, "escaping.fml")
		binPath := filepath.Join(tmpDir, "escaping_bin")
		if err := os.WriteFile(srcPath, []byte(escapingSrc), 0600); err != nil {
			t.Fatalf("write source failed: %v", err)
		}
		if err := BuildBinary(srcPath, binPath); err != nil {
			t.Fatalf("BuildBinary failed for escaping native fn: %v", err)
		}
		out, err := exec.Command(binPath).CombinedOutput()
		if err != nil {
			t.Fatalf("escaping binary failed: %v\noutput: %s", err, string(out))
		}
		if got := strings.TrimSpace(string(out)); got != "11:12" {
			t.Fatalf("expected 11:12, got %q", got)
		}
	})
}

func BenchmarkM3F02GuardedMatchCodegen(b *testing.B) {
	for _, k := range []int{4, 8, 12} {
		b.Run(fmt.Sprintf("Arms=%d", k), func(b *testing.B) {
			prog := compileSourceForCodegenTest(b, buildGuardedMatchSource(k), true)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				if _, err := EmitGoSource(prog); err != nil {
					b.Fatalf("EmitGoSource failed: %v", err)
				}
			}
		})
	}
}
