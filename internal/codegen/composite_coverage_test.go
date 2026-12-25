package codegen

import (
	"bytes"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"testing/fstest"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
)

func compileSourceForCodegen(t *testing.T, src string, optimize bool) *ir.Program {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v\nsrc:\n%s", err, src)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("typecheck failed: %v\nsrc:\n%s", err, src)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	if optimize {
		ir.Optimize(prog)
	}
	return prog
}

// TestCodegenCompositeUnboxingAndNativeBlocks exercises nativeCompositeExprs,
// nativeSliceExpr, nativeScalarFromCompositeSlot, emitNativeCompositeAssign,
// emitNativeBlock, emitNativeStmt, and unboxed scalar/composite AOT specialization
// end-to-end by compiling and running a native AOT binary.
func TestCodegenCompositeUnboxingAndNativeBlocks(t *testing.T) {
	t.Parallel()

	src := `
type NumVal = IVal of int | FVal of float | EmptyVal
type Point = { X: int; Y: int }

let rawRange n = 1 .. n
let mkRange n = List.init n (fn i -> i + 1)
let consList x xs = x :: xs
let appendLists a b = a @ b
let tailOf xs =
    match xs with
    | _ :: tl -> tl
    | [] -> []
let libTail xs = List.tail xs
let revList xs = List.rev xs
let initList n = List.init n (fn i -> i * 2)
let mapList xs = List.map (fn x -> x + 1) xs
let filterList xs = List.filter (fn x -> x % 2 == 0) xs

let mkArr n = Array.init n (fn i -> i + 10)
let revArr a = Array.rev a
let appendArr a b = Array.append a b
let listToArr xs = Array.ofList xs
let arrToList a = Array.toList a
let mapArr a = Array.map (fn x -> x * 3) a
let filterArr a = Array.filter (fn x -> x > 30) a

let branchSlice flag =
    let xs = if flag then mkRange 3 else [7; 8]
    List.rev xs

let branchPair flag a b =
    let p = if flag then (a, b) else (b, a)
    let (x, y) = p
    x * 10 + y

let pickFirst flag a b =
    fst (if flag then (a, b) else (b, a))

let movePoint p dx =
    let q = { p with X = p.X + dx }
    q

let shiftAndSum flag p =
    let q = if flag then movePoint p 5 else { p with Y = p.Y + 3 }
    q.X + q.Y

let makeNum k =
    if k == 0 then EmptyVal
    else if k > 0 then IVal (k * 2)
    else FVal 1.5

let readNum v =
    match v with
    | IVal n -> n
    | FVal f -> if f > 1.0 then 15 else 5
    | EmptyVal -> 0

let readDirectNum k =
    match makeNum k with
    | IVal n -> n
    | FVal f -> if f > 1.0 then 10 else 2
    | EmptyVal -> -1

let mathBounds a b fa fb =
    let imin = Math.min a b
    let imax = Math.max a b
    let fmin = Math.min fa fb
    let fmax = Math.max fa fb
    let q = fa / fb
    let b1 = (a < b) && (fa <= fb)
    let b2 = (a > b) || (fa < fb)
    (imin, imax, fmin, fmax, q, b1 && b2)

let scopedLetIn n =
    let mutable acc = 0
    let b = (let a = n + 1 in a * 2)
    if b > 0 then
        let c = b + 3 in acc <- acc + c
    else
        ()
    if not (n < 0) then
        acc <- acc + 1
    let d = acc in d

let forwardSliceCall n =
    let a = mkRange n
    let b = consList 0 a
    let c = appendLists b [99]
    let d = tailOf c
    let e = libTail d
    let f = revList e
    let g = initList 4
    let h = mapList g
    let k = filterList h
    (List.length f, List.length k)

let forwardArrCall n =
    let a = mkArr n
    let b = revArr a
    let c = appendArr a b
    let d = listToArr [1; 2; 3]
    let e = arrToList d
    let f = mapArr a
    let g = filterArr f
    (Array.length c, List.length e, Array.length g)

let divFloat = 7.0 / 2.0
let _rr = rawRange 3
let (sl1, sl2) = forwardSliceCall 4
let (ar1, ar2, ar3) = forwardArrCall 3
let br = branchSlice true
let bp = branchPair false 2 5
let pf = pickFirst true 9 4
let sp = shiftAndSum true { X = 1; Y = 2 }
let rn = readNum (makeNum 4) + readNum (makeNum (-3)) + readNum (makeNum 0)
let rdn = readDirectNum 5 + readDirectNum (-2) + readDirectNum 0
let mb = mathBounds 3 7 1.5 3.0
let sli = scopedLetIn 4
let rawArr = mkArr 2
printfn ($"{sl1}|{sl2}|{ar1}|{ar2}|{ar3}|{br}|{bp}|{pf}|{sp}|{rn}|{rdn}|{mb}|{sli}|{divFloat:0.0}|{rawArr}")
`

	// Exercise EmitGoSource on both unoptimized (preserves non-inlined native functions)
	// and optimized IR to maximize codegen branch coverage.
	unoptProg := compileSourceForCodegen(t, src, false)
	if goSrc, err := EmitGoSource(unoptProg); err != nil || !strings.Contains(string(goSrc), "func aotFn_") {
		t.Fatalf("EmitGoSource(unopt) failed or produced no native funcs: err=%v", err)
	}
	optProg := compileSourceForCodegen(t, src, true)
	if _, err := EmitGoSource(optProg); err != nil {
		t.Fatalf("EmitGoSource(opt) failed: %v", err)
	}

	// Build and execute the standalone AOT binary to verify full runtime correctness.
	dir := t.TempDir()
	srcPath := filepath.Join(dir, "composite_cov.fml")
	binPath := filepath.Join(dir, "composite_cov_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0o600); err != nil {
		t.Fatalf("write failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("binary failed: %v\n%s", err, string(out))
	}
	want := "4|0|6|3|2|[3; 2; 1]|52|9|8|23|19|(3, 7, 1.5, 3, 0.5, true)|14|3.5|[|10; 11|]"
	if got := strings.TrimSpace(string(out)); got != want {
		t.Fatalf("composite AOT output mismatch:\n  got:  %q\n  want: %q", got, want)
	}
}

// TestCodegenEmitEdgeBranches exercises remaining EmitGoSource paths:
// scoped `use x = ... in ...` (IRFlagDispose on IRLet), unclosed closure fallback,
// non-tail switch fallthrough on composites, PrimSeqGen, LoadADTTag, and
// negative/false boolean switch branches.
func TestCodegenEmitEdgeBranches(t *testing.T) {
	t.Parallel()

	// 1. Source-level edge constructs: `use ... in ...`, `seq { ... }`, float div, ADT tags,
	// let-in blocks returning tuples/records, and shadowed self-tail-call parameter.
	src := `
type Color = Red | Green | Blue
let colorCode c =
    match c with
    | Red -> 1
    | Green -> 2
    | Blue -> 3

let useInBody () =
    use x = Mailbox.Start (fn inbox ->
        let _ = Mailbox.Receive inbox
        ()) in
    let y = 10 in
    y + 5

let shadowedSelf f =
    let rec go n =
        let go = n + 1
        go
    go f

let compSwitchDefault n =
    let res =
        match n with
        | 1 -> (10, 20)
        | 2 -> (30, 40)
        | _ -> (50, 60)
    res

let boolSwitchNot b =
    if not b then (1, 2) else (3, 4)

let seqVals = Seq.toList (seq {
    yield 1
    yield 2
})

let (a, b) = compSwitchDefault 3
let (c, d) = boolSwitchNot false
printfn ($"{colorCode Green}|{useInBody ()}|{shadowedSelf 7}|{a + b}|{c + d}|{seqVals}")
`
	unopt := compileSourceForCodegen(t, src, false)
	if _, err := EmitGoSource(unopt); err != nil {
		t.Fatalf("EmitGoSource(unopt) failed: %v", err)
	}
	opt := compileSourceForCodegen(t, src, true)
	if _, err := EmitGoSource(opt); err != nil {
		t.Fatalf("EmitGoSource(opt) failed: %v", err)
	}

	// 2. Synthetic IR for unclosed IRFn, LoadADTTag, PrimAnd/PrimOr directly, PrimSeqGen,
	// and IRLet with IRFlagDispose + body.
	prog := &ir.Program{Strings: token.NewStringTable(256, 32)}
	c1 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstInt, Data: 1})
	cT := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 1})
	cF := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstBool, Data: 0})
	andIns := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimAnd, Arg0: uint32(cT), Arg1: uint32(cF)})
	orIns := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimOr, Arg0: uint32(cT), Arg1: uint32(cF)})
	pSym := prog.Strings.InternString("p")
	unclosedFn := prog.Emit(ir.IRInstr{Kind: ir.IRFn, Arg0: uint32(c1), Data: uint64(pSym)}) // Flags == 0 (unclosed)
	tagSym := prog.Strings.InternString("MyTag")
	adtIns := prog.Emit(ir.IRInstr{Kind: ir.IRAlloc, SubOp: ir.AllocADT, Arg0: uint32(c1), Data: uint64(tagSym)})
	loadTag := prog.Emit(ir.IRInstr{Kind: ir.IRLoad, SubOp: ir.LoadADTTag, Arg0: uint32(adtIns)})
	seqGen := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqGen, Arg0: uint32(c1)})
	dispSym := prog.Strings.InternString("dispX")
	dispLet := prog.Emit(ir.IRInstr{Kind: ir.IRLet, Flags: ir.IRFlagDispose, Arg0: uint32(c1), Arg1: uint32(c1), Data: uint64(dispSym)})
	f1 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstFloat, Data: 0x4010000000000000}) // 4.0
	f2 := prog.Emit(ir.IRInstr{Kind: ir.IRConst, SubOp: ir.ConstFloat, Data: 0x4000000000000000}) // 2.0
	fDiv := prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimDiv, Arg0: uint32(f1), Arg1: uint32(f2)})
	start, cnt := prog.AddExtra([]ir.InstrID{andIns, orIns, unclosedFn, loadTag, seqGen, dispLet, fDiv})
	prog.Root = prog.Emit(ir.IRInstr{Kind: ir.IRPrim, SubOp: ir.PrimSeqBlock, Arg0: start, Arg1: cnt})
	if goSrc, err := EmitGoSource(prog); err != nil || !strings.Contains(string(goSrc), "runtime.DisposeValue") {
		t.Fatalf("EmitGoSource(synthetic) failed: err=%v", err)
	}
}

// TestCodegenCompositeShapeAndHelperUnits directly tests composite shape merging,
// equality, scalar type mapping, module root discovery, compilation digest, and
// workspace staging error/fallback paths.
func TestCodegenCompositeShapeAndHelperUnits(t *testing.T) {
	// Not parallel because sub-steps temporarily mutate FML_ROOT / symlinkFunc / WarningWriter.

	// 1. joinScalar, goTypeForScalar, zeroLiteralForScalar, adtPayloadSlot
	if joinScalar(scalarUnknown, scalarInt) != scalarInt || joinScalar(scalarInt, scalarFloat) != scalarConflict {
		t.Fatalf("joinScalar unexpected result")
	}
	if goTypeForScalar(scalarUnknown) != "int64" {
		t.Fatalf("expected int64 default for goTypeForScalar(scalarUnknown), got %q", goTypeForScalar(scalarUnknown))
	}
	if zeroLiteralForScalar(scalarString) != `""` || zeroLiteralForScalar(scalarFloat) != "float64(0)" || zeroLiteralForScalar(scalarBool) != "false" {
		t.Fatalf("zeroLiteralForScalar mismatch: float=%q", zeroLiteralForScalar(scalarFloat))
	}

	// 2. sameCompositeShape & mergeCompositeShapes across all 4 composite kinds
	tIntInt := &aotCompositeShape{kind: compTuple, components: []scalarKind{scalarInt, scalarInt}}
	tIntFloat := &aotCompositeShape{kind: compTuple, components: []scalarKind{scalarInt, scalarFloat}}
	t3 := &aotCompositeShape{kind: compTuple, components: []scalarKind{scalarInt, scalarInt, scalarInt}}
	if !sameCompositeShape(tIntInt, tIntInt) || sameCompositeShape(tIntInt, nil) || sameCompositeShape(tIntInt, tIntFloat) || sameCompositeShape(tIntInt, t3) {
		t.Fatalf("sameCompositeShape tuple check failed")
	}
	if m, ok := mergeCompositeShapes(nil, tIntInt); !ok || !sameCompositeShape(m, tIntInt) {
		t.Fatalf("mergeCompositeShapes(nil, tIntInt) failed")
	}
	if m, ok := mergeCompositeShapes(tIntInt, nil); !ok || !sameCompositeShape(m, tIntInt) {
		t.Fatalf("mergeCompositeShapes(tIntInt, nil) failed")
	}
	if _, ok := mergeCompositeShapes(tIntInt, tIntFloat); ok {
		t.Fatalf("expected conflict merging (int,int) with (int,float)")
	}
	if _, ok := mergeCompositeShapes(tIntInt, t3); ok {
		t.Fatalf("expected arity mismatch merging 2-tuple with 3-tuple")
	}

	r1 := &aotCompositeShape{kind: compRecord, components: []scalarKind{scalarInt, scalarString}, fieldIDs: []token.StringID{1, 2}}
	r2 := &aotCompositeShape{kind: compRecord, components: []scalarKind{scalarInt, scalarString}, fieldIDs: []token.StringID{1, 3}}
	r3 := &aotCompositeShape{kind: compRecord, components: []scalarKind{scalarInt}, fieldIDs: []token.StringID{1}}
	rConflict := &aotCompositeShape{kind: compRecord, components: []scalarKind{scalarFloat, scalarString}, fieldIDs: []token.StringID{1, 2}}
	if sameCompositeShape(r1, r2) || !sameCompositeShape(r1, &aotCompositeShape{kind: compRecord, components: []scalarKind{scalarInt, scalarString}, fieldIDs: []token.StringID{1, 2}}) {
		t.Fatalf("sameCompositeShape record check failed")
	}
	if _, ok := mergeCompositeShapes(tIntInt, r1); ok {
		t.Fatalf("expected kind mismatch merging tuple and record")
	}
	if _, ok := mergeCompositeShapes(r1, r2); ok {
		t.Fatalf("expected fieldID mismatch merging r1 and r2")
	}
	if _, ok := mergeCompositeShapes(r1, r3); ok {
		t.Fatalf("expected field count mismatch merging r1 and r3")
	}
	if _, ok := mergeCompositeShapes(r1, rConflict); ok {
		t.Fatalf("expected field type conflict merging r1 and rConflict")
	}
	if m, ok := mergeCompositeShapes(r1, r1); !ok || !sameCompositeShape(m, r1) {
		t.Fatalf("mergeCompositeShapes(r1, r1) failed")
	}

	a1 := newADTCompositeShape(map[token.StringID]scalarKind{10: scalarInt})
	a2 := newADTCompositeShape(map[token.StringID]scalarKind{10: scalarInt, 20: scalarFloat})
	aConflict := newADTCompositeShape(map[token.StringID]scalarKind{10: scalarString})
	if sameCompositeShape(a1, a2) || sameCompositeShape(a1, aConflict) {
		t.Fatalf("sameCompositeShape ADT check failed")
	}
	if a1.adtPayloadSlot(scalarString) != -1 {
		t.Fatalf("expected -1 for absent ADT payload slot")
	}
	if m, ok := mergeCompositeShapes(a1, a2); !ok || m.adtPayloadSlot(scalarFloat) < 1 {
		t.Fatalf("mergeCompositeShapes(a1, a2) failed: %+v", m)
	}
	if _, ok := mergeCompositeShapes(a1, aConflict); ok {
		t.Fatalf("expected ADT payload conflict")
	}

	lInt := &aotCompositeShape{kind: compList, components: []scalarKind{scalarInt}}
	lFloat := &aotCompositeShape{kind: compList, components: []scalarKind{scalarFloat}}
	lBad := &aotCompositeShape{kind: compList, components: []scalarKind{scalarInt, scalarInt}}
	if m, ok := mergeCompositeShapes(lInt, lInt); !ok || !sameCompositeShape(m, lInt) {
		t.Fatalf("mergeCompositeShapes(lInt, lInt) failed")
	}
	if _, ok := mergeCompositeShapes(lInt, lFloat); ok {
		t.Fatalf("expected list element conflict")
	}
	if _, ok := mergeCompositeShapes(lInt, lBad); ok {
		t.Fatalf("expected bad list component length rejection")
	}
	if _, ok := mergeCompositeShapes(&aotCompositeShape{kind: compKind(99)}, &aotCompositeShape{kind: compKind(99)}); ok {
		t.Fatalf("expected unknown compositeKind merge rejection")
	}

	// 3. findModuleRoot, resolveModuleRoot, isFMLModuleDir
	if isFMLModuleDir("") {
		t.Fatalf("isFMLModuleDir empty should be false")
	}
	nonModDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(nonModDir, "go.mod"), []byte("module other\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	if isFMLModuleDir(nonModDir) {
		t.Fatalf("isFMLModuleDir(other) should be false")
	}
	if root := findModuleRoot(); !isFMLModuleDir(root) {
		t.Fatalf("findModuleRoot returned non-fml dir %q", root)
	}
	t.Setenv("FML_ROOT", nonModDir)
	if _, err := resolveModuleRoot(); err == nil {
		t.Fatalf("expected resolveModuleRoot error for invalid FML_ROOT")
	}
	// findModuleRoot falls back to os.Getwd() when resolveModuleRoot returns an error
	if fallback := findModuleRoot(); fallback == "" {
		t.Fatalf("expected non-empty fallback from findModuleRoot")
	}
	t.Setenv("FML_ROOT", "")

	// 4. stageEmbeddedRuntimeWorkspace edge cases: nil fs, missing go.mod auto-write, non-go files skipped, invalid path
	if err := stageEmbeddedRuntimeWorkspace(t.TempDir(), nil); err == nil {
		t.Fatalf("expected error for nil embedded fs")
	}
	embDir := t.TempDir()
	embFS := fstest.MapFS{
		"internal/runtime/dummy.go":      {Data: []byte("package runtime\n")},
		"internal/runtime/dummy_test.go": {Data: []byte("package runtime\n")},
		"README.txt":                     {Data: []byte("ignore me")},
	}
	if err := stageEmbeddedRuntimeWorkspace(embDir, embFS); err != nil {
		t.Fatalf("stageEmbeddedRuntimeWorkspace failed: %v", err)
	}
	if _, err := os.Stat(filepath.Join(embDir, "go.mod")); err != nil {
		t.Fatalf("expected default go.mod written when absent from embedded FS: %v", err)
	}
	if _, err := os.Stat(filepath.Join(embDir, "internal/runtime/dummy_test.go")); !os.IsNotExist(err) {
		t.Fatalf("expected _test.go to be skipped in embedded workspace")
	}

	// 5. stageModuleRootWorkspace & copyModuleRootWorkspace fallback when go.mod missing
	fakeMod := t.TempDir()
	if err := os.MkdirAll(filepath.Join(fakeMod, "internal", "pkg"), 0o700); err != nil {
		t.Fatalf("mkdir: %v", err)
	}
	if err := os.WriteFile(filepath.Join(fakeMod, "internal", "pkg", "a.go"), []byte("package pkg\n"), 0o600); err != nil {
		t.Fatalf("write a.go: %v", err)
	}
	if err := os.WriteFile(filepath.Join(fakeMod, "internal", "pkg", "a_test.go"), []byte("package pkg\n"), 0o600); err != nil {
		t.Fatalf("write a_test.go: %v", err)
	}
	if err := stageModuleRootWorkspace(t.TempDir(), fakeMod); err != nil {
		t.Fatalf("stageModuleRootWorkspace without go.mod failed: %v", err)
	}
	copyDst := t.TempDir()
	if err := copyModuleRootWorkspace(copyDst, fakeMod); err != nil {
		t.Fatalf("copyModuleRootWorkspace without go.mod failed: %v", err)
	}
	if _, err := os.Stat(filepath.Join(copyDst, "go.mod")); err != nil {
		t.Fatalf("expected fallback go.mod in copyModuleRootWorkspace: %v", err)
	}

	// 6. buildGoBinary error paths
	if err := buildGoBinary([]byte("package main\n"), filepath.Join(t.TempDir(), "out"), "", errors.New("boom"), nil); err == nil {
		t.Fatalf("expected buildGoBinary error when modErr != nil and embeddedFS == nil")
	}
	if err := buildGoBinary([]byte("package main\nfunc main() { invalid syntax !!! }\n"), filepath.Join(t.TempDir(), "bad_bin"), findModuleRoot(), nil, nil); err == nil || !strings.Contains(err.Error(), "go build failed") {
		t.Fatalf("expected go build failed error, got %v", err)
	}
	// Symlink failure + failing embedded fallback error wrapping
	origSymlink := symlinkFunc
	symlinkFunc = func(_, _ string) error { return errors.New("no symlink") }
	badFS := fstest.MapFS{"../escape.go": {Data: []byte("bad")}}
	if err := buildGoBinary([]byte("package main\n"), filepath.Join(t.TempDir(), "out2"), fakeMod, nil, badFS); err == nil || !strings.Contains(err.Error(), "embedded fallback failed") {
		symlinkFunc = origSymlink
		t.Fatalf("expected embedded fallback error, got %v", err)
	}
	// Symlink failure + failing copy fallback (non-existent modRoot/internal)
	if err := buildGoBinary([]byte("package main\n"), filepath.Join(t.TempDir(), "out3"), t.TempDir(), nil, nil); err == nil || !strings.Contains(err.Error(), "copy fallback failed") {
		symlinkFunc = origSymlink
		t.Fatalf("expected copy fallback error, got %v", err)
	}
	symlinkFunc = origSymlink

	// 7. computeCompilationDigest with manifest (fml.toml + fml.lock) + CacheHits + WarningWriter
	projDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(projDir, "fml.toml"), []byte("[package]\nname = \"cov\"\n"), 0o600); err != nil {
		t.Fatalf("write fml.toml: %v", err)
	}
	if err := os.WriteFile(filepath.Join(projDir, "fml.lock"), []byte("lock = 1\n"), 0o600); err != nil {
		t.Fatalf("write fml.lock: %v", err)
	}
	srcFile := filepath.Join(projDir, "main.fml")
	if err := os.WriteFile(srcFile, []byte("let x = 1 + 2\nx\n"), 0o600); err != nil {
		t.Fatalf("write main.fml: %v", err)
	}
	if !isDigestTrackedFile("foo.fml") || !isDigestTrackedFile("fml.toml") || isDigestTrackedFile("notes.txt") {
		t.Fatalf("isDigestTrackedFile unexpected result")
	}
	InvalidateCache()
	if _, err := CompileFile(srcFile); err != nil {
		t.Fatalf("CompileFile 1 failed: %v", err)
	}
	if _, err := CompileFile(srcFile); err != nil {
		t.Fatalf("CompileFile 2 (cached) failed: %v", err)
	}
	if hits := CacheHits(srcFile); hits < 1 {
		t.Fatalf("expected CacheHits >= 1, got %d", hits)
	}
	if hits := CacheHits(filepath.Join(projDir, "missing.fml")); hits != 0 {
		t.Fatalf("expected CacheHits(missing) == 0, got %d", hits)
	}
	var warnBuf bytes.Buffer
	if err := BuildBinaryWithOptions(srcFile, filepath.Join(projDir, "bin"), AOTOptions{WarningWriter: &warnBuf}); err != nil {
		t.Fatalf("BuildBinaryWithOptions with WarningWriter failed: %v", err)
	}
}
