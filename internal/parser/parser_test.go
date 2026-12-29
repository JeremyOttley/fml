package parser

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"fml/internal/ast"
	"fml/internal/project"
	"fml/internal/token"
)

func TestParseBindingsAndExprs(t *testing.T) {
	t.Parallel()
	src := []byte(`
let x = 10
let mutable m = 10
m <- 20
let rec fact n = if n <= 1 then 1 else n * fact (n - 1)
let use reader = openResource "data.txt"
let inc = fn a -> a + 1
let add x y = x + y
let piped = 10 |> inc |> add 5
let composed = inc >> inc
let backPiped = inc <| 42
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	if prog.Kind != ast.KindProgram {
		t.Fatalf("expected KindProgram, got %v", prog.Kind)
	}

	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 10 {
		t.Fatalf("expected 10 top-level statements, got %d", len(items))
	}

	expectedKinds := []ast.NodeKind{
		ast.KindLet,
		ast.KindLetMutable,
		ast.KindMutate,
		ast.KindLetRec,
		ast.KindUse,
		ast.KindLet,
		ast.KindLet,
		ast.KindLet,
		ast.KindLet,
		ast.KindLet,
	}
	for i, exp := range expectedKinds {
		got := p.Arena.Get(ast.NodeID(items[i])).Kind
		if got != exp {
			t.Fatalf("stmt %d: expected %v, got %v", i, exp, got)
		}
	}

	// Verify curried `let add x y = x + y` lowered into nested KindLambda
	addNode := p.Arena.Get(ast.NodeID(items[6]))
	lam1 := p.Arena.Get(ast.NodeID(addNode.Left))
	if lam1.Kind != ast.KindLambda {
		t.Fatalf("expected outer KindLambda on curried add, got %v", lam1.Kind)
	}
	lam2 := p.Arena.Get(ast.NodeID(lam1.Right))
	if lam2.Kind != ast.KindLambda {
		t.Fatalf("expected inner KindLambda on curried add, got %v", lam2.Kind)
	}
}

func TestGeneralizedPatternDestructuring(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name        string
		src         string
		wantPatKind ast.NodeKind
		isFnParam   bool
	}{
		{"1_let_record", "let { Name = name; Age = age } = user", ast.KindPatRecord, false},
		{"2_let_nested_record", "let { Name = name; Address = { City = city } } = user", ast.KindPatRecord, false},
		{"3_let_list_elements", "let [first; second; third] = [1; 2; 3]", ast.KindPatList, false},
		{"4_let_list_cons", "let head :: tail = [10; 20; 30]", ast.KindPatCons, false},
		{"5_let_chained_cons", "let a :: b :: rest = xs", ast.KindPatCons, false},
		{"6_let_option_some", "let Some score = lookupScore \"alice\"", ast.KindPatDU, false},
		{"7_let_result_ok", "let Ok payload = compute ()", ast.KindPatDU, false},
		{"8_let_du_constructor", "let Circle radius = myShape", ast.KindPatDU, false},
		{"9_let_tuple_nested", "let ({ X = x }, [a; b]) = pair", ast.KindPatTuple, false},
		{"10_fn_record_params", "let getDistance { X = x1; Y = y1 } { X = x2; Y = y2 } = x1 + x2", ast.KindPatRecord, true},
		{"11_fn_list_param", "let sumTwo [a; b] = a + b", ast.KindPatList, true},
		{"12_lambda_record_param", "let proj = fn { X = x; Y = y } -> x + y", ast.KindPatRecord, true},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			p, root, err := ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error on %q: %v", tc.src, err)
			}
			prog := p.Arena.Get(root)
			items := p.Arena.ExtraSlice(prog.Left, prog.Right)
			if len(items) != 1 {
				t.Fatalf("expected 1 top-level item, got %d", len(items))
			}
			letNode := p.Arena.Get(ast.NodeID(items[0]))
			if letNode.Kind != ast.KindLet {
				t.Fatalf("expected KindLet, got %v", letNode.Kind)
			}
			if !tc.isFnParam {
				if letNode.Op != 1 {
					t.Fatalf("expected destructuring Op=1 on KindLet, got %d", letNode.Op)
				}
				extra := p.Arena.ExtraSlice(letNode.Left, 3)
				pat := p.Arena.Get(ast.NodeID(extra[0]))
				if pat.Kind != tc.wantPatKind {
					t.Fatalf("expected pattern kind %v, got %v", tc.wantPatKind, pat.Kind)
				}
			} else {
				lam := p.Arena.Get(ast.NodeID(letNode.Left))
				if lam.Kind != ast.KindLambda {
					t.Fatalf("expected KindLambda, got %v", lam.Kind)
				}
				innerLet := p.Arena.Get(ast.NodeID(lam.Right))
				if innerLet.Kind != ast.KindLet || innerLet.Op != 1 {
					t.Fatalf("expected inner destructuring KindLet (Op=1), got %v (Op=%d)", innerLet.Kind, innerLet.Op)
				}
				extra := p.Arena.ExtraSlice(innerLet.Left, 3)
				pat := p.Arena.Get(ast.NodeID(extra[0]))
				if pat.Kind != tc.wantPatKind {
					t.Fatalf("expected param pattern kind %v, got %v", tc.wantPatKind, pat.Kind)
				}
			}
		})
	}
}

func TestParserOptimizationsInvariants(t *testing.T) {
	t.Parallel()
	src := []byte(`
open List
type AliasA = ForwardB
type ForwardB = { X: int; Y: float }
let big = 9223372036854775807
let eval expr =
    match expr with
    | Add (a, b) | Sub (a, b) when a > 0 -> (a, b, $"sum={a + b:d}")
    | Lit n -> (n, 0, "lit")
let (|Even|Odd|) n = if n % 2 = 0 then Even else Odd
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if len(p.scratch) != 0 {
		t.Fatalf("scratch stack leaked: len=%d", len(p.scratch))
	}
	if p.LoadedModules != nil {
		t.Fatalf("expected nil LoadedModules when BaseDir is empty")
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if got := p.Arena.Get(ast.NodeID(items[1])).Kind; got != ast.KindTypeAlias {
		t.Fatalf("expected forward type AliasA to parse as KindTypeAlias, got %v", got)
	}
	bigLet := p.Arena.Get(ast.NodeID(items[3]))
	bigVal := p.Arena.Get(ast.NodeID(bigLet.Left))
	if bigVal.Kind != ast.KindInt || int64(bigVal.Data) != 9223372036854775807 {
		t.Fatalf("expected MaxInt64, got kind=%v val=%d", bigVal.Kind, int64(bigVal.Data))
	}

	// Verify negative caching of missing stdlib module when BaseDir is set
	dir := t.TempDir()
	p2, _, err := ParseSourceInDir([]byte("open List\nopen List\nlet x = 1\n"), dir, nil)
	if err != nil {
		t.Fatalf("unexpected parse error with BaseDir: %v", err)
	}
	val, seen := p2.LoadedModules["List"]
	if !seen || val {
		t.Fatalf("expected List to be negatively cached (false, true), got (%v, %v)", val, seen)
	}
}

func TestParseFileAndAccessors(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	subDir := filepath.Join(dir, "sub")
	if err := os.MkdirAll(subDir, 0o755); err != nil {
		t.Fatalf("mkdir: %v", err)
	}
	helperPath := filepath.Join(subDir, "my_helper.fml")
	if err := os.WriteFile(helperPath, []byte("let helperVal = 42\n"), 0o644); err != nil {
		t.Fatalf("write helper: %v", err)
	}
	mainPath := filepath.Join(dir, "main.fml")
	mainSrc := "open Sub.MyHelper\nopen MissingMod\nlet res = helperVal\n"
	if err := os.WriteFile(mainPath, []byte(mainSrc), 0o644); err != nil {
		t.Fatalf("write main: %v", err)
	}

	p, root, err := ParseFile(mainPath, nil)
	if err != nil {
		t.Fatalf("unexpected ParseFile error: %v", err)
	}
	if string(p.Source()) != mainSrc {
		t.Fatalf("Source() mismatch: got %q", string(p.Source()))
	}
	if len(p.Tokens()) == 0 {
		t.Fatalf("expected non-empty Tokens()")
	}
	if !p.LoadedModules["main"] || !p.LoadedModules["Sub.MyHelper"] {
		t.Fatalf("expected main and Sub.MyHelper loaded, got %v", p.LoadedModules)
	}
	if val, seen := p.LoadedModules["MissingMod"]; !seen || val {
		t.Fatalf("expected MissingMod negatively cached, got (%v, %v)", val, seen)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 3 {
		t.Fatalf("expected 3 top-level items, got %d", len(items))
	}
	openNode := p.Arena.Get(ast.NodeID(items[0]))
	if openNode.Kind != ast.KindOpen || openNode.Left == 0 {
		t.Fatalf("expected KindOpen with loaded module node, got kind=%v left=%d", openNode.Kind, openNode.Left)
	}

	// Missing file returns os error.
	if _, _, err := ParseFile(filepath.Join(dir, "does_not_exist.fml"), nil); err == nil {
		t.Fatalf("expected error for missing file")
	}

	// File with syntax error returns parse error.
	badPath := filepath.Join(dir, "bad.fml")
	if err := os.WriteFile(badPath, []byte("let = 1\n"), 0o644); err != nil {
		t.Fatalf("write bad: %v", err)
	}
	if _, _, err := ParseFile(badPath, nil); err == nil {
		t.Fatalf("expected parse error for invalid file")
	}
}

func TestParseMutuallyRecursiveLetAndParams(t *testing.T) {
	t.Parallel()
	src := []byte(`
let rec even n = if n == 0 then true else odd (n - 1)
and odd (n: int) : bool = if n == 0 then false else even (n - 1)
and helper _ = 0
in even 4

let f ?opt (?named: int) (?bare) (plain) () ( ) _ = 1
`)
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 2 {
		t.Fatalf("expected 2 top-level bindings, got %d", len(items))
	}
	recNode := p.Arena.Get(ast.NodeID(items[0]))
	if recNode.Kind != ast.KindLetRec || recNode.Right == 0 {
		t.Fatalf("expected mutually recursive KindLetRec with and-chain, got kind=%v right=%d", recNode.Kind, recNode.Right)
	}
	oddNode := p.Arena.Get(ast.NodeID(recNode.Right))
	if oddNode.Kind != ast.KindLetRec || p.Arena.Strings.String(token.StringID(oddNode.Data)) != "odd" {
		t.Fatalf("expected chained KindLetRec odd, got kind=%v name=%q", oddNode.Kind, p.Arena.Strings.String(token.StringID(oddNode.Data)))
	}
	helperNode := p.Arena.Get(ast.NodeID(oddNode.Right))
	if helperNode.Kind != ast.KindLetRec || helperNode.Right == 0 {
		t.Fatalf("expected chained KindLetRec helper with in-body, got kind=%v right=%d", helperNode.Kind, helperNode.Right)
	}
}

func TestParseNumbersStringsAndLiteralErrors(t *testing.T) {
	t.Parallel()
	src := []byte("let a = 0xFF\nlet b = 0b1010\nlet c = 0o755\nlet d = 1_000\nlet s1 = \"\"\"raw\n\"quoted\" text\"\"\"\nlet s2 = @\"v \"\"q\"\" s\"\nlet ch = '\\n'\nlet esc = \"a\\nb\\tc\\rd\\\"e\\\\f\\z\"\n")
	p, root, err := ParseSource(src, nil)
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	prog := p.Arena.Get(root)
	items := p.Arena.ExtraSlice(prog.Left, prog.Right)
	if len(items) != 8 {
		t.Fatalf("expected 8 items, got %d", len(items))
	}
	checkInt := func(idx int, want int64) {
		t.Helper()
		letN := p.Arena.Get(ast.NodeID(items[idx]))
		valN := p.Arena.Get(ast.NodeID(letN.Left))
		if valN.Kind != ast.KindInt || int64(valN.Data) != want {
			t.Fatalf("item[%d]: got (%v, %d), want (KindInt, %d)", idx, valN.Kind, int64(valN.Data), want)
		}
	}
	checkInt(0, 255)
	checkInt(1, 10)
	checkInt(2, 493)
	checkInt(3, 1000)

	checkStr := func(idx int, want string) {
		t.Helper()
		letN := p.Arena.Get(ast.NodeID(items[idx]))
		valN := p.Arena.Get(ast.NodeID(letN.Left))
		got := p.Arena.Strings.String(token.StringID(valN.Data))
		if valN.Kind != ast.KindString || got != want {
			t.Fatalf("item[%d]: got (%v, %q), want (KindString, %q)", idx, valN.Kind, got, want)
		}
	}
	checkStr(4, "raw\n\"quoted\" text")
	checkStr(5, "v \"q\" s")
	checkStr(6, "\n")
	checkStr(7, "a\nb\tc\rd\"e\\fz")

	// Overflow integer and float literals produce parse errors.
	if _, _, err := ParseSource([]byte("let x = 99999999999999999999999999999"), nil); err == nil {
		t.Fatalf("expected parse error for overflowing integer literal")
	}
	if _, _, err := ParseSource([]byte("let x = 1.0e99999"), nil); err == nil {
		t.Fatalf("expected parse error for overflowing float literal")
	}
}

func BenchmarkParseProgram(b *testing.B) {
	src := []byte(`
type Tree<'a> = | Leaf | Node of 'a * Tree<'a> * Tree<'a>
type Point = { X: int; Y: int }
let rec sumTree t =
    match t with
    | Leaf -> 0
    | Node (v, l, r) -> v + sumTree l + sumTree r
let pts = [ { X = 1; Y = 2 }; { X = 3; Y = 4 } ]
let total = pts |> List.map (fn p -> p.X + p.Y) |> List.sum
total + sumTree (Node (10, Leaf, Node (20, Leaf, Leaf)))
`)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, _, err := ParseSource(src, nil); err != nil {
			b.Fatal(err)
		}
	}
}

func TestM1F01OpenResolutionCacheAndAliasReuse(t *testing.T) {
	dir := t.TempDir()
	subDir := filepath.Join(dir, "Sub")
	if err := os.MkdirAll(subDir, 0o755); err != nil {
		t.Fatal(err)
	}
	helperPath := filepath.Join(dir, "Helper.fml")
	if err := os.WriteFile(helperPath, []byte("let inc x = x + 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Symlink Alias.fml -> Helper.fml to exercise canonical file AST reuse under another module name.
	aliasPath := filepath.Join(dir, "Alias.fml")
	if err := os.Symlink(helperPath, aliasPath); err != nil {
		t.Skipf("symlinks unsupported: %v", err)
	}
	// Local shadowing: dir/Shadow.fml vs dir/Sub/Shadow.fml with different definitions.
	if err := os.WriteFile(filepath.Join(dir, "Shadow.fml"), []byte("let v = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(subDir, "Shadow.fml"), []byte("let v = 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Sub/Consumer.fml opens its local Shadow (v = 2) and repeated stdlib modules.
	if err := os.WriteFile(filepath.Join(subDir, "Consumer.fml"), []byte("open List\nopen Shadow\nlet c = v\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	mainSrc := []byte(`
open List
open Math
open List
open Math
open Helper
open Alias
open Helper
open Shadow
open Sub.Consumer
let res = inc 1
`)
	p, root, err := ParseSourceInDir(mainSrc, dir, nil)
	if err != nil {
		t.Fatalf("ParseSourceInDir failed: %v", err)
	}
	if root == ast.NoNode {
		t.Fatalf("expected non-empty AST root")
	}
	// Helper.fml and Alias.fml resolve to the same canonical file; it must only be read/added once.
	helperSourceCount := 0
	for _, sf := range p.Arena.Sources.Files {
		if canonicalPath(sf.Path) == canonicalPath(helperPath) {
			helperSourceCount++
		}
	}
	if helperSourceCount != 1 {
		t.Fatalf("expected canonical Helper.fml to be added once despite Alias open, got %d", helperSourceCount)
	}
	// Both dir/Shadow.fml and dir/Sub/Shadow.fml must resolve distinctly (no BaseDir/SearchDirs cache collision).
	shadowCanonSet := map[string]bool{}
	for _, sf := range p.Arena.Sources.Files {
		if filepath.Base(sf.Path) == "Shadow.fml" {
			shadowCanonSet[canonicalPath(sf.Path)] = true
		}
	}
	if len(shadowCanonSet) != 2 {
		t.Fatalf("expected 2 distinct Shadow.fml files resolved for root and Sub, got %d", len(shadowCanonSet))
	}
	// Negative stdlib misses (List, Math) must be cached in openState.resolved.
	if p.openState == nil {
		t.Fatalf("expected openState to be populated")
	}
	if ents := p.openState.resolved[openResolveKey{baseDir: dir, modName: "List"}]; len(ents) == 0 || ents[0].found {
		t.Fatalf("expected negative cache entry for open List, got %+v", ents)
	}
}

func TestM1F03OwnedTokensAndSubTokBufReuse(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "ModC.fml"), []byte("let c = 3\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "ModB.fml"), []byte("open ModC\nlet b = c + 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "ModA.fml"), []byte("open ModB\nlet a = b + 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Single-file parse adopts the lexer's token slice without copying.
	singleP, _, err := ParseSourceInDir([]byte("let x = 1 + 2\n"), "", nil)
	if err != nil {
		t.Fatalf("single parse failed: %v", err)
	}
	if len(singleP.Tokens()) == 0 || &singleP.Tokens()[0] != &singleP.Arena.Tokens[0] {
		t.Fatalf("expected single-file ParseSourceInDir to adopt token slice zero-copy")
	}

	// Multi-file transitive chain reuses openState.subTokBuf without corrupting earlier slices.
	p, _, err := ParseSourceInDir([]byte("open ModA\nlet r = a\n"), dir, nil)
	if err != nil {
		t.Fatalf("multi-file parse failed: %v", err)
	}
	if p.openState == nil || cap(p.openState.subTokBuf) == 0 {
		t.Fatalf("expected reusable subTokBuf to be populated")
	}
	if len(p.Arena.Sources.Files) != 4 {
		t.Fatalf("expected 4 source files (root + ModA + ModB + ModC), got %d", len(p.Arena.Sources.Files))
	}
}

func BenchmarkM1F01ParseOpenRepeatedAndMultiFile(b *testing.B) {
	dir := b.TempDir()
	for i := 0; i < 4; i++ {
		name := fmt.Sprintf("Mod%d.fml", i)
		body := fmt.Sprintf("open List\nopen Math\nlet v%d = %d\n", i, i)
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0o644); err != nil {
			b.Fatal(err)
		}
	}
	src := []byte(`
open List
open Math
open String
open List
open Math
open Mod0
open Mod1
open Mod2
open Mod3
open Mod0
open Mod1
let res = v0 + v1 + v2 + v3
`)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, _, err := ParseSourceInDir(src, dir, nil); err != nil {
			b.Fatal(err)
		}
	}
}

func TestM1F04ParseWithPathsSkipsManifestDiscovery(t *testing.T) {
	dir := t.TempDir()
	// Place a deliberately malformed fml.toml in dir; ParseSourceWithPaths /
	// ParseFileWithPaths must NOT attempt project.Discover and must use the
	// caller-provided ResolutionPaths instead.
	if err := os.WriteFile(filepath.Join(dir, "fml.toml"), []byte("[[[broken toml"), 0o644); err != nil {
		t.Fatal(err)
	}
	srcDir := filepath.Join(dir, "lib")
	if err := os.MkdirAll(srcDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(srcDir, "Ext.fml"), []byte("let answer = 42\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	mainPath := filepath.Join(dir, "main.fml")
	mainSrc := []byte("open Ext\nlet r = answer\n")
	if err := os.WriteFile(mainPath, mainSrc, 0o644); err != nil {
		t.Fatal(err)
	}

	paths := &project.ResolutionPaths{SearchDirs: []string{srcDir}}
	p, root, err := ParseSourceWithPaths(mainSrc, dir, paths, nil)
	if err != nil || root == ast.NoNode {
		t.Fatalf("ParseSourceWithPaths failed: err=%v root=%v", err, root)
	}
	if len(p.Arena.Sources.Files) != 2 {
		t.Fatalf("expected Ext.fml to resolve via provided paths, got %d sources", len(p.Arena.Sources.Files))
	}

	pf, rootF, err := ParseFileWithPaths(mainPath, paths, nil)
	if err != nil || rootF == ast.NoNode {
		t.Fatalf("ParseFileWithPaths failed: err=%v root=%v", err, rootF)
	}
	if len(pf.Arena.Sources.Files) != 2 {
		t.Fatalf("expected ParseFileWithPaths to resolve Ext.fml, got %d sources", len(pf.Arena.Sources.Files))
	}
}

func TestM1F05ParseIntTokNonDecimalZeroAlloc(t *testing.T) {
	src := []byte("let a = 0xDEAD_BEEF\nlet b = 0b1010_0101\nlet c = 0o755\nlet d = 1_000_000\n")
	p, root, err := ParseSource(src, nil)
	if err != nil || root == ast.NoNode {
		t.Fatalf("ParseSource failed: %v", err)
	}
	// Verify parsed integer values directly.
	var ints []int64
	for i := 1; i < len(p.Arena.Nodes); i++ {
		if p.Arena.Nodes[i].Kind == ast.KindInt {
			ints = append(ints, int64(p.Arena.Nodes[i].Data))
		}
	}
	want := []int64{0xDEADBEEF, 0b10100101, 0o755, 1000000}
	if len(ints) != len(want) {
		t.Fatalf("got %d ints %v, want %v", len(ints), ints, want)
	}
	for i := range want {
		if ints[i] != want[i] {
			t.Fatalf("int[%d] = %d, want %d", i, ints[i], want[i])
		}
	}
	// Direct parseIntTok call on non-decimal literal must allocate 0 bytes.
	tok := token.Token{Kind: token.TokenInt, Start: 8, End: 19}
	allocs := testing.AllocsPerRun(100, func() {
		if v := p.parseIntTok(tok); v != 0xDEADBEEF {
			t.Fatalf("unexpected value %x", v)
		}
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op in parseIntTok fallback, got %v", allocs)
	}
}

func BenchmarkM1F04ParseWithPaths(b *testing.B) {
	dir := b.TempDir()
	src := []byte("let x = 0x10_20 + 0b1101 + 1_000_000\n")
	b.Run("WithPathsNil", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			if _, _, err := ParseSourceWithPaths(src, dir, nil, nil); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("DiscoverEveryCall", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			if _, _, err := ParseSourceInDir(src, dir, nil); err != nil {
				b.Fatal(err)
			}
		}
	})
}

func TestW3F08ProportionalArenaAndStringTableSizing(t *testing.T) {
	p, root, err := ParseSource([]byte("let x = 1 + 2\nx\n"), nil)
	if err != nil || root == ast.NoNode {
		t.Fatalf("ParseSource failed: root=%v err=%v", root, err)
	}
	if cap(p.Arena.Nodes) >= 256 {
		t.Fatalf("expected proportional small Arena.Nodes cap < 256 for tiny snippet, got %d", cap(p.Arena.Nodes))
	}
	if cap(p.Arena.Extra) >= 256 {
		t.Fatalf("expected proportional small Arena.Extra cap < 256 for tiny snippet, got %d", cap(p.Arena.Extra))
	}
}
