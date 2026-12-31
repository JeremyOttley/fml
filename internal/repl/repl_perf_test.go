package repl

import (
	"bytes"
	"fmt"
	"strings"
	"sync"
	"testing"
)

func TestM5F16_IncrementalREPLEvalAndRollback(t *testing.T) {
	var out bytes.Buffer
	sess := NewSession(&out)

	// 1. Seed 40 persistent bindings (functions, values, units of measure, DUs, records, modules).
	for i := 0; i < 30; i++ {
		res, err := sess.EvalLine(fmt.Sprintf("let v%d = %d", i, i))
		if err != nil || !strings.Contains(res, fmt.Sprintf("val v%d : int = %d", i, i)) {
			t.Fatalf("turn %d failed: res=%q err=%v", i, res, err)
		}
	}

	// Units of measure must survive across turns (EraseMeasures must not corrupt session TypeArena).
	if res, err := sess.EvalLine("[<Measure>] type m"); err != nil {
		t.Fatalf("measure decl failed: res=%q err=%v", res, err)
	}
	if res, err := sess.EvalLine("let dist = 10.0<m>"); err != nil || !strings.Contains(res, "float<m>") {
		t.Fatalf("dist decl failed: res=%q err=%v", res, err)
	}
	if tyOut, err := sess.EvalLine(":type dist + 5.0<m>"); err != nil || !strings.Contains(tyOut, "float<m>") {
		t.Fatalf(":type on measured binding lost unit: %q err=%v", tyOut, err)
	}

	// Custom DU, record, and type alias referencing a prior uppercase type across turns.
	if _, err := sess.EvalLine("type Shape = | Circle of float | Dot"); err != nil {
		t.Fatalf("DU decl failed: %v", err)
	}
	if res, err := sess.EvalLine("match Circle 3.0 with | Circle r -> r | Dot -> 0.0"); err != nil || !strings.Contains(res, "= 3") {
		t.Fatalf("match on prior DU failed: res=%q err=%v", res, err)
	}
	if _, err := sess.EvalLine("type AliasShape = Shape"); err != nil {
		t.Fatalf("type alias to prior upper type failed: %v", err)
	}
	if res, err := sess.EvalLine("let checkAlias (s: AliasShape) = match s with | Circle _ -> 1 | Dot -> 0"); err != nil || !strings.Contains(res, "Shape -> int") {
		t.Fatalf("checkAlias failed: res=%q err=%v", res, err)
	}
	if res, err := sess.EvalLine("checkAlias Dot"); err != nil || !strings.Contains(res, "= 0") {
		t.Fatalf("checkAlias Dot failed: res=%q err=%v", res, err)
	}

	// Module declaration and open across turns.
	if _, err := sess.EvalLine("module MathMod =\n    let triple x = x * 3"); err != nil {
		t.Fatalf("module decl failed: %v", err)
	}
	if res, err := sess.EvalLine("MathMod.triple v29"); err != nil || !strings.Contains(res, "= 87") {
		t.Fatalf("MathMod.triple failed: res=%q err=%v", res, err)
	}

	// 2. Non-persistent `let ... in ...` must not leak into subsequent turns.
	if res, err := sess.EvalLine("let tempOnly = 999 in tempOnly + 1"); err != nil || !strings.Contains(res, "= 1000") {
		t.Fatalf("non-persistent let..in failed: res=%q err=%v", res, err)
	}
	if _, err := sess.EvalLine("tempOnly"); err == nil {
		t.Fatalf("expected unbound error for non-persistent tempOnly")
	}

	// 3. Syntax error, type error (with partial decl), and runtime error must roll back cleanly.
	if _, err := sess.EvalLine("let broken = ("); err == nil {
		t.Fatalf("expected syntax error")
	}
	if _, err := sess.EvalLine("let leakedDecl = 1\nlet bad = 1 + \"nope\""); err == nil {
		t.Fatalf("expected type error on partial multi-statement turn")
	}
	if _, err := sess.EvalLine("leakedDecl"); err == nil {
		t.Fatalf("leakedDecl leaked after failed typecheck turn")
	}
	if _, err := sess.EvalLine("let runtimeFail = 1 / 0"); err == nil {
		t.Fatalf("expected runtime divide-by-zero error")
	}
	if _, err := sess.EvalLine("runtimeFail"); err == nil {
		t.Fatalf("runtimeFail leaked after failed runtime turn")
	}

	// Session must still evaluate cleanly after errors, preserving prior bindings and units.
	if res, err := sess.EvalLine("v10 + v20"); err != nil || !strings.Contains(res, "= 30") {
		t.Fatalf("post-error eval failed: res=%q err=%v", res, err)
	}
	if tyOut, err := sess.EvalLine(":type dist"); err != nil || !strings.Contains(tyOut, "float<m>") {
		t.Fatalf("post-error :type dist failed: %q err=%v", tyOut, err)
	}

	// 4. :type, :ir, and :bench must work against accumulated history without leaking.
	if irOut, err := sess.EvalLine(":ir v10 + 1"); err != nil || !strings.Contains(irOut, "IRPrim") {
		t.Fatalf(":ir failed: %q err=%v", irOut, err)
	}
	if _, err := sess.EvalLine(":type let metaOnly = 7"); err != nil {
		t.Fatalf(":type on let failed: %v", err)
	}
	if _, err := sess.EvalLine("metaOnly"); err == nil {
		t.Fatalf("metaOnly leaked from :type into session")
	}
	if benchOut, err := sess.EvalLine(":bench MathMod.triple v10"); err != nil || !strings.Contains(benchOut, "ns/op") {
		t.Fatalf(":bench failed: %q err=%v", benchOut, err)
	}
	if _, err := sess.EvalLine("__bench_target"); err == nil {
		t.Fatalf("__bench_target leaked from :bench into session")
	}
}

func TestM5F17_FormatSourcePooledDocsAndConcurrency(t *testing.T) {
	samples := []string{
		`// Module header comment
module Geometry =
    type Point = { X: float; Y: float }
    type Shape =
        | Circle of Point * float
        | Rect of float * float
    let area s =
        match s with
        | Circle (_, r) -> 3.14159 * r * r
        | Rect (w, h) -> w * h
`,
		`let rec fib n =
    if n <= 1 then n
    else fib (n - 1) + fib (n - 2)
let xs = [1; 2; 3; 4; 5]
let ys = xs |> List.map (fn x -> x * 2 + 1) |> List.filter (fn x -> x > 4)
`,
		`let fmtName name age = $"Hello {name}, age {age}!"
let tup = (1, true, false, (), "abc")
let arr = [|10; 20; 30|]
`,
	}

	expected := make([]string, len(samples))
	for i, s := range samples {
		out, err := FormatSource([]byte(s), 80)
		if err != nil {
			t.Fatalf("FormatSource sample %d failed: %v", i, err)
		}
		// Formatting must be idempotent.
		out2, err := FormatSource([]byte(out), 80)
		if err != nil {
			t.Fatalf("FormatSource second pass sample %d failed: %v", i, err)
		}
		if out != out2 {
			t.Fatalf("FormatSource sample %d not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", i, out, out2)
		}
		expected[i] = out
	}

	// Exercise pooled docArena concurrently under -race.
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			for iter := 0; iter < 30; iter++ {
				idx := (worker + iter) % len(samples)
				got, err := FormatSource([]byte(samples[idx]), 80)
				if err != nil {
					t.Errorf("worker %d iter %d error: %v", worker, iter, err)
					return
				}
				if got != expected[idx] {
					t.Errorf("worker %d iter %d mismatch:\ngot:\n%s\nwant:\n%s", worker, iter, got, expected[idx])
					return
				}
			}
		}(g)
	}
	wg.Wait()
}

func BenchmarkREPLEvalLineDeepHistory(b *testing.B) {
	for _, depth := range []int{20, 100} {
		b.Run(fmt.Sprintf("history=%d", depth), func(b *testing.B) {
			var out bytes.Buffer
			sess := NewSession(&out)
			for i := 0; i < depth; i++ {
				if _, err := sess.EvalLine(fmt.Sprintf("let h%d x = x + %d", i, i)); err != nil {
					b.Fatal(err)
				}
			}
			expr := fmt.Sprintf("h%d 42", depth-1)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				if _, err := sess.EvalLine(expr); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkREPLInspectTypeDeepHistory(b *testing.B) {
	var out bytes.Buffer
	sess := NewSession(&out)
	for i := 0; i < 100; i++ {
		if _, err := sess.EvalLine(fmt.Sprintf("let h%d x = x + %d", i, i)); err != nil {
			b.Fatal(err)
		}
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := sess.EvalLine(":type h99 42"); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkFormatSourceLarge(b *testing.B) {
	var sb strings.Builder
	sb.WriteString("// Large formatting benchmark\nmodule Demo =\n")
	sb.WriteString("    type Tree<'a> = | Leaf | Node of 'a * Tree<'a> * Tree<'a>\n")
	for i := 0; i < 20; i++ {
		fmt.Fprintf(&sb, "    let fn%02d x y =\n", i)
		fmt.Fprintf(&sb, "        let a = (x + %d) * (y - 1)\n", i)
		fmt.Fprintf(&sb, "        if a > 10 then a + x else a - y\n")
	}
	src := []byte(sb.String())
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := FormatSource(src, 80); err != nil {
			b.Fatal(err)
		}
	}
}

func TestW6F03FormatterCommentsInfixAndAllocBudget(t *testing.T) {
	// 1. Zero-comment fast path & infix/type/module/let idempotency.
	noCommentSrc := `module Ops =
    type Rec = { mutable count: int; label: string }
    type Expr = Lit of int | Add of Expr * Expr
    let eval x y =
        let a = x + y - 1 * 2 / 1 % 3
        let b = a == 0 || a <> 1 && a <= 5 && a >= -5
        if b then [1; 2] @ (3 :: []) else []
`
	f1, err := FormatSource([]byte(noCommentSrc), 80)
	if err != nil {
		t.Fatalf("FormatSource(noCommentSrc) failed: %v", err)
	}
	f2, err := FormatSource([]byte(f1), 80)
	if err != nil {
		t.Fatalf("second FormatSource(noCommentSrc) failed: %v", err)
	}
	if f1 != f2 {
		t.Fatalf("FormatSource not idempotent:\n--- first ---\n%s\n--- second ---\n%s", f1, f2)
	}
	for _, want := range []string{"==", "<>", "<=", ">=", " @", " ::", "mutable count: int", "Lit of int | Add of Expr * Expr"} {
		if !strings.Contains(f1, want) {
			t.Fatalf("formatted output missing %q:\n%s", want, f1)
		}
	}

	// 2. Comment scanning with string literals containing `//` and `(*`, plus real leading/trailing/nested comments.
	commentSrc := `// top comment
let url = "https://example.com/(*not-a-comment*)" // trailing comment
let interp = $"prefix // {1 + 2} (* keep *)"
(* outer (* nested *) block *)
let res = url
`
	cf1, err := FormatSource([]byte(commentSrc), 80)
	if err != nil {
		t.Fatalf("FormatSource(commentSrc) failed: %v", err)
	}
	cf2, err := FormatSource([]byte(cf1), 80)
	if err != nil {
		t.Fatalf("second FormatSource(commentSrc) failed: %v", err)
	}
	if cf1 != cf2 {
		t.Fatalf("FormatSource(commentSrc) not idempotent:\n%s\n---\n%s", cf1, cf2)
	}
	for _, want := range []string{"// top comment", "// trailing comment", "(* outer (* nested *) block *)", "https://example.com/(*not-a-comment*)"} {
		if !strings.Contains(cf1, want) {
			t.Fatalf("formatted comment output missing %q:\n%s", want, cf1)
		}
	}

	// 3. Allocation budget guard on large module formatting (was 356 allocs/op before W6-F03).
	var sb strings.Builder
	sb.WriteString("// Large formatting benchmark\nmodule Demo =\n")
	sb.WriteString("    type Tree<'a> = | Leaf | Node of 'a * Tree<'a> * Tree<'a>\n")
	for i := 0; i < 20; i++ {
		fmt.Fprintf(&sb, "    let fn%02d x y =\n", i)
		fmt.Fprintf(&sb, "        let a = (x + %d) * (y - 1)\n", i)
		sb.WriteString("        if a > 10 then a + x else a - y\n")
	}
	largeSrc := []byte(sb.String())
	if _, err := FormatSource(largeSrc, 80); err != nil {
		t.Fatalf("warmup FormatSource failed: %v", err)
	}
	allocs := testing.AllocsPerRun(50, func() {
		if _, err := FormatSource(largeSrc, 80); err != nil {
			t.Fatal(err)
		}
	})
	if allocs > 35 {
		t.Fatalf("FormatSource(largeSrc) allocs/run = %.1f, want <= 35", allocs)
	}
}
