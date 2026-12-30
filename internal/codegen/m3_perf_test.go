package codegen

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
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

func buildNestedLetNativeSource(n int) string {
	var sb strings.Builder
	sb.WriteString("let nestedCalc (x: int) =\n")
	for i := 0; i < n; i++ {
		if i == 0 {
			fmt.Fprintf(&sb, "    let v0 = x + 1 in\n")
		} else if i%4 == 0 {
			fmt.Fprintf(&sb, "    let p%d = (v%d, v%d + 1) in\n", i, i-1, i-1)
			fmt.Fprintf(&sb, "    let v%d = match p%d with | (a, b) -> a + b in\n", i, i)
		} else {
			fmt.Fprintf(&sb, "    let v%d = v%d + %d in\n", i, i-1, (i%7)+1)
		}
	}
	fmt.Fprintf(&sb, "    v%d\n\nnestedCalc 10\n", n-1)
	return sb.String()
}

func TestM3F03ScopedUndoTrailShadowingAndParity(t *testing.T) {
	t.Parallel()

	src := `
// Deep shadowing across nested let, seqblock, loops, and list combinators
let shadowTest (x: int) =
    let a = x + 10
    let inner1 =
        let a = x * 2 in
        let b = (a, a + 1) in
        match b with | (b0, b1) -> b0 + b1
    let inner2 =
        let xs = [1; 2; 3; 4] in
        let mapped = List.map (fn (a: int) -> a * 10) xs in
        let filtered = List.filter (fn (a: int) -> a > 15) mapped in
        List.fold (fn (acc: int) (a: int) -> acc + a) 0 filtered
    let mutable loopSum = 0
    for a = 1 to 5 do
        loopSum <- loopSum + a
    // Outer a must remain x + 10 after all inner shadow scopes unwind!
    a + inner1 + inner2 + loopSum

// Deep nested scalar + composite let chain inside native function
let deepChain (x: int) =
    let a0 = x + 1 in
    let p0 = (a0, a0 + 2) in
    let a1 = match p0 with | (x0, x1) -> x0 + x1 in
    let a2 = a1 + 3 in
    let p1 = (a2, a2 + 4) in
    let a3 = match p1 with | (x0, x1) -> x0 + x1 in
    let a4 =
        let a3 = a3 * 10 in
        a3 + 1
    in
    a3 + a4

// Capture detection across inner lambda must still prevent unboxing mutated captured var
let capturedMut (x: int) =
    let mutable c = x
    let inc = fn d ->
        c <- c + d
        c
    inc 5

printfn $"{shadowTest 3}:{deepChain 2}:{capturedMut 7}"
`
	prog := compileSourceForCodegenTest(t, src, false)
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)
	if !strings.Contains(goSrc, "// Native unboxed Go function for shadowTest") {
		t.Fatalf("expected shadowTest to compile as native aotFn")
	}
	if !strings.Contains(goSrc, "// Native unboxed Go function for deepChain") {
		t.Fatalf("expected deepChain to compile as native aotFn")
	}
	if strings.Contains(goSrc, "// Native unboxed Go function for capturedMut") {
		t.Fatalf("capturedMut captures mutable local c and must not be unboxed")
	}

	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "undo_scope.fml")
	binPath := filepath.Join(tmpDir, "undo_scope_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("binary failed: %v\noutput: %s", err, string(out))
	}
	// shadowTest 3: a=13, inner1=6+7=13, inner2=20+30+40=90, loopSum=15 -> 13+13+90+15 = 131
	// deepChain 2: a0=3, p0=(3,5), a1=8, a2=11, p1=(11,15), a3=26, a4=261 -> 26+261 = 287
	// capturedMut 7: 12
	if got := strings.TrimSpace(string(out)); got != "131:287:12" {
		t.Fatalf("expected 131:287:12, got %q", got)
	}
}

func BenchmarkM3F03ResolveAndAnalyzeNestedLets(b *testing.B) {
	for _, n := range []int{32, 128, 256} {
		b.Run(fmt.Sprintf("Lets=%d", n), func(b *testing.B) {
			// Unoptimized preserves all nested IRLet nodes to stress lexical resolution + native emission.
			prog := compileSourceForCodegenTest(b, buildNestedLetNativeSource(n), false)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				info := analyzeAOTScalars(prog)
				if len(info.nativeFns) == 0 {
					b.Fatalf("expected native fn")
				}
			}
		})
	}
}

func buildCandidateChainSource(chainLen, goodCount int) string {
	var sb strings.Builder
	// Non-native leaf function (returns int, takes int, but uses closure capture of mutable var so emitNativeBlock rejects it)
	sb.WriteString("let leafBad (x: int) =\n")
	sb.WriteString("    let mutable m = x\n")
	sb.WriteString("    let inc = fn d ->\n")
	sb.WriteString("        m <- m + d\n")
	sb.WriteString("        m\n")
	sb.WriteString("    inc 1\n\n")
	for i := 1; i <= chainLen; i++ {
		if i == 1 {
			sb.WriteString("let bad1 (x: int) = leafBad (x + 1) + x\n")
		} else {
			fmt.Fprintf(&sb, "let bad%d (x: int) = bad%d (x + 1) + %d\n", i, i-1, i)
		}
	}
	for i := 1; i <= goodCount; i++ {
		fmt.Fprintf(&sb, "let good%d (x: int) =\n", i)
		fmt.Fprintf(&sb, "    let a = x + %d\n", i)
		fmt.Fprintf(&sb, "    let b = a * 2 + x\n")
		fmt.Fprintf(&sb, "    if b > 10 then b - %d else b + %d\n", i, i)
	}
	fmt.Fprintf(&sb, "let rBad = bad%d 1\n", chainLen)
	sb.WriteString("let rGood = good1 5")
	for i := 2; i <= goodCount; i++ {
		fmt.Fprintf(&sb, " + good%d 5", i)
	}
	sb.WriteString("\nrBad + rGood\n")
	return sb.String()
}

func buildCompositeChurnSource(n int) string {
	var sb strings.Builder
	sb.WriteString("type Rec = { A: int; B: int; C: float; D: bool }\n")
	sb.WriteString("type Val = | Num of int | Flag of bool | Empty\n")
	sb.WriteString("let work (x: int) =\n")
	for i := 0; i < n; i++ {
		fmt.Fprintf(&sb, "    let r%d = { A = x + %d; B = x * 2; C = 1.5; D = x > %d }\n", i, i, i)
		fmt.Fprintf(&sb, "    let v%d = if r%d.D then Num r%d.A else Empty\n", i, i, i)
		fmt.Fprintf(&sb, "    let t%d = (r%d.A, r%d.B)\n", i, i, i)
		fmt.Fprintf(&sb, "    let s%d = (match v%d with | Num k -> k | Flag _ -> 1 | Empty -> 0) + (match t%d with | (a, b) -> a + b)\n", i, i, i)
	}
	sb.WriteString("    s0")
	for i := 1; i < n; i++ {
		fmt.Fprintf(&sb, " + s%d", i)
	}
	sb.WriteString("\nwork 10\n")
	return sb.String()
}

func TestM3F04AndM3F05CandidateWorklistAndDeadStoreRecovery(t *testing.T) {
	t.Parallel()

	t.Run("candidate_chain_worklist_and_valid_native_fns", func(t *testing.T) {
		t.Parallel()
		src := buildCandidateChainSource(15, 8) + "\n"
		// Wrap output with printfn
		idx := strings.LastIndex(src, "rBad + rGood")
		src = src[:idx] + "printfn $\"{rBad}:{rGood}\"\n"

		prog := compileSourceForCodegenTest(t, src, false)
		info := analyzeAOTScalars(prog)
		// All 8 good* functions must survive; all bad* and leafBad must be disqualified.
		if len(info.nativeFns) != 8 {
			t.Fatalf("expected exactly 8 native functions (good1..good8), got %d", len(info.nativeFns))
		}
		for _, fn := range info.nativeFns {
			if !strings.HasPrefix(fn.name, "good") {
				t.Fatalf("unexpected non-good function %q in nativeFns", fn.name)
			}
		}

		tmpDir := t.TempDir()
		srcPath := filepath.Join(tmpDir, "chain.fml")
		binPath := filepath.Join(tmpDir, "chain_bin")
		if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
			t.Fatalf("write source failed: %v", err)
		}
		if err := BuildBinary(srcPath, binPath); err != nil {
			t.Fatalf("BuildBinary failed: %v", err)
		}
		out, err := exec.Command(binPath).CombinedOutput()
		if err != nil {
			t.Fatalf("binary failed: %v\noutput: %s", err, string(out))
		}
		if strings.TrimSpace(string(out)) == "" {
			t.Fatalf("expected non-empty output")
		}
	})

	t.Run("dead_record_store_does_not_block_native_compRecord", func(t *testing.T) {
		t.Parallel()
		src := `
type Box = { mutable X: int; Y: int }

let rec compute (n: int) (acc: int) =
    if n <= 0 then acc
    else
        let r = { X = n + 1; Y = n * 2 }
        if false then
            r.X <- 999
        else
            ()
        compute (n - 1) (acc + r.X + r.Y)

printfn (compute 5 0)
`
		prog := compileSourceForCodegenTest(t, src, true)
		goSrcBytes, err := EmitGoSource(prog)
		if err != nil {
			t.Fatalf("EmitGoSource failed: %v", err)
		}
		goSrc := string(goSrcBytes)
		if !strings.Contains(goSrc, "// Native unboxed Go function for compute") {
			t.Fatalf("expected dead IRStore(StoreRecordField) not to pessimize native compRecord for compute:\n%s", goSrc)
		}

		tmpDir := t.TempDir()
		srcPath := filepath.Join(tmpDir, "deadstore.fml")
		binPath := filepath.Join(tmpDir, "deadstore_bin")
		if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
			t.Fatalf("write source failed: %v", err)
		}
		if err := BuildBinary(srcPath, binPath); err != nil {
			t.Fatalf("BuildBinary failed: %v", err)
		}
		out, err := exec.Command(binPath).CombinedOutput()
		if err != nil {
			t.Fatalf("binary failed: %v\noutput: %s", err, string(out))
		}
		// sum_{n=1..5} (3*n + 1) = 4 + 7 + 10 + 13 + 16 = 50
		if got := strings.TrimSpace(string(out)); got != "50" {
			t.Fatalf("expected 50, got %q", got)
		}
	})
}

func BenchmarkM3F04AnalyzeAOTScalarsCandidateChain(b *testing.B) {
	for _, f := range []int{20, 60} {
		b.Run(fmt.Sprintf("Chain=%d", f), func(b *testing.B) {
			prog := compileSourceForCodegenTest(b, buildCandidateChainSource(f, 20), false)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				info := analyzeAOTScalars(prog)
				if len(info.nativeFns) != 20 {
					b.Fatalf("expected 20 native fns, got %d", len(info.nativeFns))
				}
			}
		})
	}
}

func BenchmarkM3F04AnalyzeAOTScalarsCompositeChurn(b *testing.B) {
	prog := compileSourceForCodegenTest(b, buildCompositeChurnSource(24), false)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		info := analyzeAOTScalars(prog)
		if len(info.nativeFns) == 0 {
			b.Fatalf("expected native fn")
		}
	}
}

func TestM3F06FastEmitOptionsAndDisassembleParity(t *testing.T) {
	t.Parallel()

	src := `
type Pair = { A: int; B: string }
let mk (x: int) =
    let p = { A = x + 1; B = "hello\nworld" }
    p.A + String.length p.B

printfn (mk 40)
`
	prog := compileSourceForCodegenTest(t, src, false)

	// Verify Disassemble produces exact canonical line format
	dis := Disassemble(prog)
	lines := strings.Split(strings.TrimSuffix(dis, "\n"), "\n")
	if len(lines) != len(prog.Instrs) {
		t.Fatalf("expected %d disassembly lines, got %d", len(prog.Instrs), len(lines))
	}
	foundRoot := false
	for _, ln := range lines {
		if strings.HasPrefix(ln, "*") {
			foundRoot = true
		}
		if !strings.Contains(ln, "sub=") || !strings.Contains(ln, "flags=0x") || !strings.Contains(ln, "data=") {
			t.Fatalf("malformed disassembly line: %q", ln)
		}
	}
	if !foundRoot {
		t.Fatalf("expected root marker '*' in Disassemble output")
	}

	// Default EmitGoSource includes disassembly comments & formatting
	defaultSrc, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	if !strings.Contains(string(defaultSrc), "// Lowered 10-Opcode IR Disassembly:") {
		t.Fatalf("expected default EmitGoSource to include disassembly comments")
	}

	// Fast build options omit disassembly comments & skip go/format.Source while remaining valid Go
	fastSrc, err := EmitGoSourceWithOptions(prog, AOTOptions{SkipDisassembly: true, SkipFormat: true})
	if err != nil {
		t.Fatalf("EmitGoSourceWithOptions(fast) failed: %v", err)
	}
	if strings.Contains(string(fastSrc), "// Lowered 10-Opcode IR Disassembly:") {
		t.Fatalf("expected SkipDisassembly=true to omit disassembly comments")
	}
	if len(fastSrc) >= len(defaultSrc) {
		t.Fatalf("expected fast Go source (%d B) to be smaller than default (%d B)", len(fastSrc), len(defaultSrc))
	}

	// BuildBinary (which uses SkipDisassembly+SkipFormat) must compile & run cleanly
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, "fast_emit.fml")
	binPath := filepath.Join(tmpDir, "fast_emit_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("binary failed: %v\noutput: %s", err, string(out))
	}
	// 40 + 1 + len("hello\nworld") = 41 + 11 = 52
	if got := strings.TrimSpace(string(out)); got != "52" {
		t.Fatalf("expected 52, got %q", got)
	}
}

func TestM3F07CompileCacheStatFastPathConcurrencyAndEviction(t *testing.T) {
	// Not parallel because it manipulates process-wide DefaultCache.
	InvalidateCache()

	dir := t.TempDir()
	past := time.Now().Add(-2 * time.Second)
	depPath := filepath.Join(dir, "helper.fml")
	if err := os.WriteFile(depPath, []byte("let helper x = x + 1\n"), 0600); err != nil {
		t.Fatalf("write dep failed: %v", err)
	}
	mainPath := filepath.Join(dir, "main.fml")
	if err := os.WriteFile(mainPath, []byte("10 + 20\n"), 0600); err != nil {
		t.Fatalf("write main failed: %v", err)
	}
	_ = os.Chtimes(depPath, past, past)
	_ = os.Chtimes(mainPath, past, past)
	_ = os.Chtimes(dir, past, past)

	// 1. Warmup + stat-based fast-path hit
	p1, err := CompileFile(mainPath)
	if err != nil {
		t.Fatalf("initial CompileFile failed: %v", err)
	}
	if CacheHits(mainPath) != 0 {
		t.Fatalf("expected 0 hits on warmup, got %d", CacheHits(mainPath))
	}
	if int64(p1.Instrs[p1.Root].Data) != 30 {
		t.Fatalf("expected ConstInt(30), got %+v", p1.Instrs[p1.Root])
	}

	// Verify stamps are settled (non-racy) and validateCacheEntryStamps succeeds
	absMain, _ := filepath.Abs(mainPath)
	DefaultCache.mu.RLock()
	entry := DefaultCache.entries[absMain]
	DefaultCache.mu.RUnlock()
	if entry == nil || !validateCacheEntryStamps(entry) {
		t.Fatalf("expected settled cache entry to pass stat-only validation")
	}

	// 2. Concurrent RLock cache hits + clone isolation (verifies zero races under -race)
	const workers = 12
	const iters = 15
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func(wID int) {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				p, err := CompileFile(mainPath)
				if err != nil {
					t.Errorf("concurrent CompileFile failed: %v", err)
					return
				}
				if int64(p.Instrs[p.Root].Data) != 30 {
					t.Errorf("expected 30, got %+v", p.Instrs[p.Root])
					return
				}
				// Mutate returned clone to prove complete isolation from cached Program
				p.Instrs[p.Root].Data = uint64(999 + wID)
				p.Strings.InternString(fmt.Sprintf("worker_mut_%d_%d", wID, i))
			}
		}(w)
	}
	wg.Wait()
	if got := CacheHits(mainPath); got != workers*iters {
		t.Fatalf("expected %d concurrent cache hits, got %d", workers*iters, got)
	}

	// 3. Same-size edit with updated mtime must invalidate stat fast path
	if err := os.WriteFile(mainPath, []byte("20 + 22\n"), 0600); err != nil {
		t.Fatalf("rewrite main failed: %v", err)
	}
	p2, err := CompileFile(mainPath)
	if err != nil {
		t.Fatalf("recompile after edit failed: %v", err)
	}
	if CacheHits(mainPath) != 0 {
		t.Fatalf("expected hit counter reset to 0 after edit, got %d", CacheHits(mainPath))
	}
	if int64(p2.Instrs[p2.Root].Data) != 42 {
		t.Fatalf("expected ConstInt(42), got %+v", p2.Instrs[p2.Root])
	}

	// 4. Racy same-millisecond overwrite with identical byte length must STILL invalidate!
	if err := os.WriteFile(mainPath, []byte("30 + 33\n"), 0600); err != nil {
		t.Fatalf("racy rewrite failed: %v", err)
	}
	p3, err := CompileFile(mainPath)
	if err != nil {
		t.Fatalf("recompile after racy overwrite failed: %v", err)
	}
	if int64(p3.Instrs[p3.Root].Data) != 63 {
		t.Fatalf("racy same-length overwrite was not invalidated: expected 63, got %+v", p3.Instrs[p3.Root])
	}

	// 5. Adding a new tracked file in dir must invalidate settled stat cache
	_ = os.Chtimes(mainPath, past, past)
	_ = os.Chtimes(dir, past, past)
	if _, err := CompileFile(mainPath); err != nil {
		t.Fatalf("CompileFile failed: %v", err)
	}
	if _, err := CompileFile(mainPath); err != nil {
		t.Fatalf("second CompileFile failed: %v", err)
	}
	newDep := filepath.Join(dir, "extra.fml")
	if err := os.WriteFile(newDep, []byte("let z = 1\n"), 0600); err != nil {
		t.Fatalf("write newDep failed: %v", err)
	}
	if _, err := CompileFile(mainPath); err != nil {
		t.Fatalf("CompileFile after dir change failed: %v", err)
	}
	if CacheHits(mainPath) != 0 {
		t.Fatalf("expected adding a new .fml file in workspace dir to invalidate cache, got hits=%d", CacheHits(mainPath))
	}

	// 6. Bounded cache eviction keeps len(DefaultCache.entries) <= maxCompileCacheEntries
	InvalidateCache()
	evictDir := t.TempDir()
	for i := 0; i < maxCompileCacheEntries+8; i++ {
		fp := filepath.Join(evictDir, fmt.Sprintf("u_%03d.fml", i))
		if err := os.WriteFile(fp, []byte(fmt.Sprintf("%d + 1\n", i)), 0600); err != nil {
			t.Fatalf("write evict file failed: %v", err)
		}
		if _, err := CompileFile(fp); err != nil {
			t.Fatalf("CompileFile(%d) failed: %v", i, err)
		}
	}
	DefaultCache.mu.RLock()
	cacheLen := len(DefaultCache.entries)
	DefaultCache.mu.RUnlock()
	if cacheLen > maxCompileCacheEntries {
		t.Fatalf("expected cache bounded to <= %d entries, got %d", maxCompileCacheEntries, cacheLen)
	}
	InvalidateCache()
}

func BenchmarkM3F06Disassemble(b *testing.B) {
	prog := compileSourceForCodegenTest(b, buildCompositeChurnSource(24), false)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		s := Disassemble(prog)
		if len(s) == 0 {
			b.Fatalf("empty disassembly")
		}
	}
}

func BenchmarkM3F06EmitGoSourceBuildFast(b *testing.B) {
	prog := compileSourceForCodegenTest(b, buildCompositeChurnSource(12), false)
	b.Run("Default", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, err := EmitGoSource(prog); err != nil {
				b.Fatalf("EmitGoSource failed: %v", err)
			}
		}
	})
	b.Run("BuildFast_SkipDisasmAndFormat", func(b *testing.B) {
		opts := AOTOptions{SkipDisassembly: true, SkipFormat: true}
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, err := EmitGoSourceWithOptions(prog, opts); err != nil {
				b.Fatalf("EmitGoSourceWithOptions failed: %v", err)
			}
		}
	})
}

func BenchmarkM3F07CompileFileCacheHit(b *testing.B) {
	InvalidateCache()
	dir := b.TempDir()
	past := time.Now().Add(-5 * time.Second)
	for i := 0; i < 30; i++ {
		p := filepath.Join(dir, fmt.Sprintf("mod_%02d.fml", i))
		content := fmt.Sprintf("let f%d (x: int) = x + %d\n%s\n", i, i, strings.Repeat("// padding line for realistic file size\n", 10))
		if err := os.WriteFile(p, []byte(content), 0600); err != nil {
			b.Fatalf("write dep failed: %v", err)
		}
		_ = os.Chtimes(p, past, past)
	}
	mainPath := filepath.Join(dir, "main.fml")
	if err := os.WriteFile(mainPath, []byte("let rec fib n = if n <= 1 then n else fib (n - 1) + fib (n - 2)\nfib 10\n"), 0600); err != nil {
		b.Fatalf("write main failed: %v", err)
	}
	_ = os.Chtimes(mainPath, past, past)
	_ = os.Chtimes(dir, past, past)

	if _, err := CompileFile(mainPath); err != nil {
		b.Fatalf("warmup CompileFile failed: %v", err)
	}

	b.Run("Sequential", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, err := CompileFile(mainPath); err != nil {
				b.Fatalf("CompileFile failed: %v", err)
			}
		}
	})

	b.Run("Parallel", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		b.RunParallel(func(pb *testing.PB) {
			for pb.Next() {
				if _, err := CompileFile(mainPath); err != nil {
					b.Errorf("CompileFile failed: %v", err)
				}
			}
		})
	})
}

func TestM3F10BatchedBoxedLoopAndEvalAOTLimits(t *testing.T) {
	t.Parallel()

	src := `
let mutable total = 0
for i = 1 to 100 do
    total <- total + i
for x in [10; 20; 30] do
    total <- total + x
for y in [| 1; 2; 3 |] do
    total <- total + y
total
`
	prog := compileSourceForCodegenTest(t, src, true)
	goSrcBytes, err := EmitGoSource(prog)
	if err != nil {
		t.Fatalf("EmitGoSource failed: %v", err)
	}
	goSrc := string(goSrcBytes)
	if !strings.Contains(goSrc, "if aotMaxSteps > 0 || aotCtx != nil {") {
		t.Fatalf("expected guarded limit check in evalAOTInner / boxed loops")
	}
	if !strings.Contains(goSrc, "vm.CheckLimitsBatch(aotBatchMask + 1)") {
		t.Fatalf("expected batched vm.CheckLimitsBatch(aotBatchMask + 1) in boxed loops")
	}

	dir := t.TempDir()
	srcPath := filepath.Join(dir, "loops.fml")
	binPath := filepath.Join(dir, "loops_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}

	// 1. Normal execution (limits disabled): 5050 + 60 + 6 = 5116
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("normal run failed: %v\n%s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "5116" {
		t.Fatalf("expected 5116, got %q", got)
	}

	// 2. Small --max-steps (< 64 -> aotBatchMask == 0): must abort with step limit exceeded
	out, err = exec.Command(binPath, "--max-steps", "20").CombinedOutput()
	if err == nil {
		t.Fatalf("expected --max-steps 20 to fail, succeeded with %q", string(out))
	}
	if !strings.Contains(string(out), "step limit") {
		t.Fatalf("expected step limit error for --max-steps 20, got: %s", string(out))
	}

	// 3. Medium --max-steps (>= 64 -> batched): must abort with step limit exceeded
	out, err = exec.Command(binPath, "--max-steps", "150").CombinedOutput()
	if err == nil {
		t.Fatalf("expected --max-steps 150 to fail, succeeded with %q", string(out))
	}
	if !strings.Contains(string(out), "step limit") {
		t.Fatalf("expected step limit error for --max-steps 150, got: %s", string(out))
	}

	// 4. Generous --max-steps: must succeed with exact output
	out, err = exec.Command(binPath, "--max-steps", "50000").CombinedOutput()
	if err != nil {
		t.Fatalf("expected --max-steps 50000 to succeed: %v\n%s", err, string(out))
	}
	if got := strings.TrimSpace(string(out)); got != "5116" {
		t.Fatalf("expected 5116 with --max-steps 50000, got %q", got)
	}

	// 5. Timeout cancellation on a long boxed loop must abort promptly
	longSrc := `
let mutable acc = 0
for i = 1 to 100000000 do
    acc <- acc + i
acc
`
	longSrcPath := filepath.Join(dir, "long_loop.fml")
	longBinPath := filepath.Join(dir, "long_loop_bin")
	if err := os.WriteFile(longSrcPath, []byte(longSrc), 0600); err != nil {
		t.Fatalf("write long loop failed: %v", err)
	}
	if err := BuildBinary(longSrcPath, longBinPath); err != nil {
		t.Fatalf("BuildBinary long loop failed: %v", err)
	}
	start := time.Now()
	out, err = exec.Command(longBinPath, "--timeout", "50ms").CombinedOutput()
	elapsed := time.Since(start)
	if err == nil {
		t.Fatalf("expected --timeout 50ms to abort long boxed loop, succeeded with %q", string(out))
	}
	if elapsed > 3*time.Second {
		t.Fatalf("timeout took too long to abort boxed loop: %v", elapsed)
	}
	if !strings.Contains(strings.ToLower(string(out)), "cancel") && !strings.Contains(strings.ToLower(string(out)), "deadline") {
		t.Fatalf("expected cancellation/deadline error, got: %s", string(out))
	}
}

func BenchmarkM3F10BoxedAOTLoopExecution(b *testing.B) {
	// Top-level mutable loop runs in evalAOTInner's boxed PrimForTo path.
	src := `
let mutable acc = 0
for i = 1 to 200000 do
    acc <- acc + i
acc
`
	dir := b.TempDir()
	srcPath := filepath.Join(dir, "loop.fml")
	binPath := filepath.Join(dir, "loop_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		b.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		b.Fatalf("BuildBinary failed: %v", err)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		out, err := exec.Command(binPath).CombinedOutput()
		if err != nil {
			b.Fatalf("run failed: %v\n%s", err, string(out))
		}
		if strings.TrimSpace(string(out)) != "20000100000" {
			b.Fatalf("unexpected output: %q", string(out))
		}
	}
}

func TestW3F07DirectCaseEmissionDeterminismAndParity(t *testing.T) {
	src := `
let rec sum n acc =
    if n <= 0 then acc
    else sum (n - 1) (acc + n)
let classify x =
    match x with
    | 0 -> "zero"
    | 1 -> "one"
    | n when n > 10 -> "big"
    | _ -> "mid"
let s = sum 20 0
let label = classify s
$"{label}:{s}"
`
	prog := compileSourceForCodegenTest(t, src, true)
	opts := AOTOptions{SkipDisassembly: true, SkipFormat: true}
	out1, err := EmitGoSourceWithOptions(prog, opts)
	if err != nil {
		t.Fatalf("EmitGoSourceWithOptions 1 failed: %v", err)
	}
	out2, err := EmitGoSourceWithOptions(prog, opts)
	if err != nil {
		t.Fatalf("EmitGoSourceWithOptions 2 failed: %v", err)
	}
	if string(out1) != string(out2) {
		t.Fatalf("expected byte-for-byte deterministic direct case emission")
	}
	// Verify the emitted Go source is valid formatted Go too.
	if _, err := EmitGoSourceWithOptions(prog, AOTOptions{SkipDisassembly: true, SkipFormat: false}); err != nil {
		t.Fatalf("EmitGoSourceWithOptions (formatted) failed: %v", err)
	}
}

func TestW6F02NativeEmitterAndScalarAnalysisParity(t *testing.T) {
	src := `
type Op = Add of int | Sub of int | Zero
type Pair = { a: int; b: int }
let makePair x =
    let lo = -17
    let edge1 = -16
    let edge2 = 255
    let hi = 256
    { a = x + lo + edge1; b = x + edge2 + hi }
let rec foldOps n acc =
    if n <= 0 then acc
    else
        let op = if n % 2 == 0 then Add n else Sub 1
        let delta =
            match op with
            | Add k when k > 4 -> k
            | Add k -> k + 1
            | Sub k -> -k
            | Zero -> 0
        foldOps (n - 1) (acc + delta)
let p = makePair 10
let total = foldOps 10 (p.a + p.b)
total
`
	prog := compileSourceForCodegenTest(t, src, true)
	opts := AOTOptions{SkipDisassembly: true, SkipFormat: true}
	out1, err := EmitGoSourceWithOptions(prog, opts)
	if err != nil {
		t.Fatalf("EmitGoSourceWithOptions 1 failed: %v", err)
	}
	out2, err := EmitGoSourceWithOptions(prog, opts)
	if err != nil {
		t.Fatalf("EmitGoSourceWithOptions 2 failed: %v", err)
	}
	if string(out1) != string(out2) {
		t.Fatalf("expected byte-for-byte deterministic BuildFast emission across runs")
	}
	// Verify formatted Go source parses cleanly (valid syntax for all streamed blocks/switches/literals).
	formatted, err := EmitGoSourceWithOptions(prog, AOTOptions{SkipDisassembly: true, SkipFormat: false})
	if err != nil {
		t.Fatalf("EmitGoSourceWithOptions formatted failed: %v", err)
	}
	if !strings.Contains(string(formatted), "aotFn_") {
		t.Fatalf("expected native aotFn_ functions in emitted Go source")
	}

	// Verify AOT binary matches VM execution exactly.
	vm := runtime.NewVM(prog)
	vmVal, err := vm.Run()
	if err != nil {
		t.Fatalf("VM Run failed: %v", err)
	}
	dir := t.TempDir()
	srcPath := filepath.Join(dir, "w6f02.fml")
	binPath := filepath.Join(dir, "w6f02_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("AOT binary run failed: %v\n%s", err, string(out))
	}
	if strings.TrimSpace(string(out)) != vmVal.String() {
		t.Fatalf("AOT output %q != VM output %q", strings.TrimSpace(string(out)), vmVal.String())
	}
}
