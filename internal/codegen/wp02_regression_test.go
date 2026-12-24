package codegen

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func runAOTSource(t *testing.T, name, src string) string {
	t.Helper()
	tmpDir := t.TempDir()
	srcPath := filepath.Join(tmpDir, name+".fml")
	binPath := filepath.Join(tmpDir, name+"_bin")
	if err := os.WriteFile(srcPath, []byte(src), 0600); err != nil {
		t.Fatalf("write source failed: %v", err)
	}
	if err := BuildBinary(srcPath, binPath); err != nil {
		t.Fatalf("BuildBinary failed: %v", err)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("running compiled binary failed: %v\noutput: %s", err, string(out))
	}
	return strings.TrimSpace(string(out))
}

// Combined AOT regression test covering BE-01, BE-02, BE-03, BE-04, BE-06, BE-07 end-to-end.
func TestWP02_AOTRegressions(t *testing.T) {
	t.Parallel()
	src := `
// BE-01: && and || short-circuit in AOT
let mutable scHits = 0
let boom ret =
    scHits <- scHits + 1
    ret
let rec checkAnd n x = if n == 0 then x && boom true else checkAnd (n - 1) x
let rec checkOr n x = if n == 0 then x || boom false else checkOr (n - 1) x
let b1 = checkAnd 1 false
let b2 = checkOr 1 true
let scRes = (b1, b2, scHits)

// BE-02: IRLet scope leak
let x = 10
let fScope () = (let x = 1 in x) + x
let fScopePat () = (let (x, _) = (1, 2) in x) + x
let scopeRes = (fScope (), fScopePat ())

// BE-03: CSE non-commutative string concat
let fConcat a b =
    let ab = a + b in
    let ba = b + a in
    ba
let concatRes = fConcat "foo" "bar"

// BE-04: float IEEE-754 NaN (no unsound x - x -> 0 or x == x -> true)
let rec subSelf n (v: float) = if n == 0 then v - v else subSelf (n - 1) v
let rec eqSelf n (v: float) = if n == 0 then v == v else eqSelf (n - 1) v
let mutable bigFloat = 1e308
let infVal = bigFloat * 2.0
let nanVal = subSelf 1 infVal
let nanRes = (eqSelf 1 nanVal, nanVal <> nanVal)

// BE-06: 64-bit integer switch (both unboxed native and boxed)
let matchUnboxed (n: int) =
    match n with
    | 0 -> 100
    | 4294967295 -> 200
    | _ -> 999
let rec matchBoxed k n =
    if k == 0 then
        match n with
        | 0 -> "ZERO"
        | 4294967295 -> "MAX32"
        | _ -> "OTHER"
    else
        matchBoxed (k - 1) n
let swRes = (matchUnboxed 0, matchUnboxed 4294967296, matchUnboxed (-1), matchBoxed 1 4294967296, matchBoxed 1 (-1))

// BE-07: finally non-fatal exception supersedes body non-fatal exception
let finRes =
    try
        try
            failwith "body_exn"
        finally
            failwith "finally_exn"
    with
    | Failure msg -> msg

printfn (scRes, scopeRes, concatRes, nanRes, swRes, finRes)
`
	got := runAOTSource(t, "wp02_regressions", src)
	want := "((false, true, 0), (11, 11), barfoo, (false, true), (100, 999, 999, OTHER, OTHER), finally_exn)"
	if got != want {
		t.Fatalf("AOT regression mismatch:\n got: %s\nwant: %s", got, want)
	}
}
