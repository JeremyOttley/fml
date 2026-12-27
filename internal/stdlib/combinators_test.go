package stdlib

import (
	"hash/fnv"
	"math"
	"strings"
	"sync"
	"testing"
	"unicode/utf8"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/token"
	"fml/internal/types"
)

func evalFML(t *testing.T, src string) runtime.Value {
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
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	val, err := vm.Run()
	if err != nil {
		t.Fatalf("runtime failed: %v", err)
	}
	return val
}

func TestListArrayStringOptionResultCombinators(t *testing.T) {
	src := `
let nums = [4; 1; 3; 2; 5]
let sortedEvens =
    nums
    |> List.sortBy (fn x -> x)
    |> List.filter (fn x -> x % 2 == 0)
    |> List.map (fn x -> x * 10)

let listFolded = List.fold (fn acc x -> acc + x) 0 sortedEvens

let arr = Array.ofList [10; 20; 30]
Array.set arr 1 50
let arrMapped = Array.map (fn x -> x + 1) arr
let arrVal = Array.get arrMapped 1

let csv = "  alpha,beta,gamma  " |> String.trim
let words = String.split "," csv
let upperWords = List.map String.toUpper words
let joined = String.join "-" upperWords
let strLen = String.length joined

let optVal =
    Some 12
    |> Option.map (fn x -> x + 3)
    |> Option.bind (fn x -> if x > 10 then Some (x * 2) else None)
    |> Option.defaultValue 0

let resVal =
    Ok 7
    |> Result.map (fn x -> x * 3)
    |> Result.defaultValue 0

listFolded + arrVal + strLen + optVal + resVal
`
	val := evalFML(t, src)
	// sortedEvens = [20; 40] -> listFolded = 60
	// arrVal = 50 + 1 = 51
	// joined = "ALPHA-BETA-GAMMA" (len 16)
	// optVal = (12 + 3) * 2 = 30
	// resVal = 21
	// total = 60 + 51 + 16 + 30 + 21 = 178
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 178 {
		t.Fatalf("expected 178, got %v", val)
	}
}

func TestAsyncParallelWorkflows(t *testing.T) {
	src := `
let computeSquare n = async {
    do! Async.Sleep 5
    return n * n
}

let wf = async {
    let! results = Async.Parallel [computeSquare 3; computeSquare 4; computeSquare 5]
    return List.sum results
}

Async.RunSynchronously wf
`
	val := evalFML(t, src)
	// 9 + 16 + 25 = 50
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 50 {
		t.Fatalf("expected 50 from concurrent Async.Parallel workflow, got %v", val)
	}
}

func TestRegexModule(t *testing.T) {
	src := `
let text = "id:101, id:202, id:303"
let hasDigits = Regex.isMatch "[0-9]+" text
let firstMatch = Regex.find "[0-9]+" text |> Option.defaultValue "0"
let allMatches = Regex.findAll "[0-9]+" text
let replaced = Regex.replace "[0-9]+" "X" text
let parts = Regex.split ", *" replaced

if hasDigits && firstMatch == "101" && (List.length allMatches == 3) && (List.length parts == 3) then
    String.length replaced
else
    0
`
	val := evalFML(t, src)
	// replaced = "id:X, id:X, id:X" -> length 16
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 16 {
		t.Fatalf("expected 16 from Regex operations, got %v", val)
	}
}

func TestMathAndTimeModules(t *testing.T) {
	src := `
let a = Math.abs (0 - 42)
let mn = Math.min 10 25
let mx = Math.max 10 25
let rt = Math.sqrt 81.0
let pw = Math.pow 2.0 5.0
let fl = Math.floor 3.9
let cl = Math.ceil 3.1
let rn = Math.round 3.6
let t0 = Time.nowUnixMs ()
let measured = Time.measureMs (fn () -> a + mn + mx)
let computed = fst measured
let elapsed = snd measured

if (t0 > 0) && (elapsed >= 0) && (rt == 9.0) && (pw == 32.0) && (fl == 3.0) && (cl == 4.0) && (rn == 4.0) && (Math.pi > 3.14) then
    computed
else
    0
`
	val := evalFML(t, src)
	// 42 + 10 + 25 = 77
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 77 {
		t.Fatalf("expected 77 from Math and Time operations, got %v", val)
	}
}

func TestSysAndCryptoModules(t *testing.T) {
	src := `
Sys.setenv "FML_TEST_ENV_KEY" "fml_secret_42"
let envOpt = Sys.getenv "FML_TEST_ENV_KEY"
let envVal = Option.defaultValue "" envOpt
let missingOpt = Sys.getenv "FML_NONEXISTENT_KEY_99999"
let isMissing = Option.isNone missingOpt

let wd = Sys.cwd ()
let args = Sys.args ()
let exists = Sys.fileExists "combinators.go"

let hash = Crypto.sha256 "fml"
let mac = Crypto.hmacSha256 "key" "message"
let b64 = Crypto.base64Encode "hello-fml"
let decoded = Crypto.base64Decode b64 |> Result.defaultValue ""
let badDecode = Crypto.base64Decode "!!!not_base64!!!"
let isDecodeErr = Result.isError badDecode
let id1 = Crypto.uuid4 ()
let id2 = Crypto.uuid4 ()

if (envVal == "fml_secret_42") && isMissing && (String.length wd > 0) && (List.length args >= 1) && exists && (String.length hash == 64) && (String.length mac == 64) && (decoded == "hello-fml") && isDecodeErr && (String.length id1 == 36) && (id1 != id2) then
    100
else
    0
`
	val := evalFML(t, src)
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 100 {
		t.Fatalf("expected 100 from Sys and Crypto module operations, got %v", val)
	}
}

func TestRegexGroupsAndTimeIsoCombinators(t *testing.T) {
	src := `
let grpOpt = Regex.groups "([a-z]+)-([0-9]+)" "release: ver-42!"
let grps = Option.defaultValue [] grpOpt
let noGrp = Regex.groups "([0-9]+)" "abc"

let ms = Time.nowMs ()
let nowIso = Time.nowIso ()
let parsedMs = Time.parseIso "2025-01-01T00:00:00Z" |> Result.defaultValue 0
let formatted = Time.formatIso parsedMs
let badIso = Time.parseIso "not-a-timestamp"

if (List.length grps == 2) && (List.head grps == "ver") && (Option.isNone noGrp) && (ms > 0) && (String.length nowIso >= 20) && (formatted == "2025-01-01T00:00:00Z") && (Result.isError badIso) then
    parsedMs
else
    0
`
	val := evalFML(t, src)
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 1735689600000 {
		t.Fatalf("expected 1735689600000 from Regex.groups and Time ISO operations, got %v", val)
	}
}

func TestListAndArrayExtendedCombinators(t *testing.T) {
	src := `
let nums = [1; 2; 3; 4; 5]
let found = List.tryFind (fn x -> x > 3) nums |> Option.defaultValue 0
let missing = List.tryFind (fn x -> x > 10) nums
let hasEven = List.exists (fn x -> x == 4) nums
let allPos = List.forall (fn x -> x > 0) nums
let zipped = List.zip [1; 2] [10; 20]
let (evens, odds) = List.partition (fn x -> (x % 2) == 0) [1; 2; 3; 4]
let chosen = List.choose (fn x -> if x > 2 then Some (x * 10) else None) [1; 2; 3; 4]
let collected = List.collect (fn x -> [x; x * 10]) [1; 2]

let arr = [| 10; 20; 30; 40 |]
let arrFiltered = Array.filter (fn x -> x >= 20) arr
let arrSum = Array.fold (fn acc x -> acc + x) 0 arrFiltered

if (Option.isNone missing) && hasEven && allPos && (List.length zipped == 2) then
    found + List.sum evens + List.sum odds + List.sum chosen + List.sum collected + arrSum
else
    0
`
	val := evalFML(t, src)
	// found = 4
	// evens = [2; 4] -> 6; odds = [1; 3] -> 4
	// chosen = [30; 40] -> 70
	// collected = [1; 10; 2; 20] -> 33
	// arrSum = 20 + 30 + 40 = 90
	// Total = 4 + 6 + 4 + 70 + 33 + 90 = 207
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 207 {
		t.Fatalf("expected 207 from extended List/Array combinators, got %v", val)
	}
}

func TestStringAndCryptoExtendedCombinators(t *testing.T) {
	src := `
let raw = "fml_compiler_engine"
let replaced = raw |> String.replace "compiler" "native"
let sub = replaced |> String.substring 4 6
let idx = replaced |> String.indexOf "engine"
let hasPre = replaced |> String.startsWith "fml_"
let hasSuf = replaced |> String.endsWith "_engine"

let randHex = Crypto.randomBytesHex 16
let randLen = String.length randHex
let eqOk = Crypto.constantTimeEq "secret_token" "secret_token"
let eqBad = Crypto.constantTimeEq "secret_token" "wrong_token"

if hasPre && hasSuf && sub == "native" && eqOk && (not eqBad) then
    idx + randLen
else
    -1
`
	val := evalFML(t, src)
	// idx = 11 ("fml_native_engine" -> "engine" at index 11), randLen = 32 (16 bytes hex) -> 43
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 43 {
		t.Fatalf("expected 43 from extended String/Crypto combinators, got %v", val)
	}
}

func TestOptionAndResultExtendedCombinators(t *testing.T) {
	src := `
let opt1 = Some 10 |> Option.filter (fn x -> x > 5)
let opt2 = Some 3 |> Option.filter (fn x -> x > 5) |> Option.orElse (Some 20)
let optList = Option.toList opt1
let res1 = opt2 |> Option.toResult "missing"
let res2 = None |> Option.toResult "missing" |> Result.orElse (Ok 30)
let backOpt = Result.toOption res2
let v1 = Option.defaultValue 0 opt1
let v2 = Result.defaultValue 0 res1
let v3 = Option.defaultValue 0 backOpt
v1 + v2 + v3 + List.sum optList
`
	val := evalFML(t, src)
	// v1 = 10, v2 = 20, v3 = 30, List.sum optList = 10 -> 70
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 70 {
		t.Fatalf("expected 70 from extended Option/Result combinators, got %v", val)
	}
}

func TestListAndArrayAdvancedCombinators(t *testing.T) {
	src := `
let inited = List.init 4 (fn i -> (i + 1) * 10)
let dist = List.distinct [1; 2; 2; 3; 1; 4]
let distBy = List.distinctBy (fn x -> x % 3) [1; 4; 2; 5; 3]
let grouped = List.groupBy (fn x -> x % 2) [1; 2; 3; 4; 5]
let chunks = List.chunkBySize 2 [1; 2; 3; 4; 5]
let windows = List.windowed 3 [1; 2; 3; 4]

let arrInit = Array.init 4 (fn i -> (4 - i) * 10)
let arrSorted = Array.sort arrInit
let arrSortedBy = Array.sortBy (fn x -> 0 - x) arrSorted
let arrRev = Array.rev arrSorted
let arrApp = Array.append [| 1; 2 |] [| 3; 4 |]
let arrSub = Array.sub arrApp 1 2
let arrFound = Array.find (fn x -> x > 25) arrSorted
let arrTryFound = Array.tryFind (fn x -> x == 20) arrSorted |> Option.defaultValue 0
let arrTryMissing = Array.tryFind (fn x -> x == 99) arrSorted
let arrHas30 = Array.exists (fn x -> x == 30) arrSorted
let arrAllPos = Array.forall (fn x -> x > 0) arrSorted

let chunkSums = List.map List.sum chunks |> List.sum
let winSums = List.map List.sum windows |> List.sum
let grpCount = List.length grouped

if (Option.isNone arrTryMissing) && arrHas30 && arrAllPos && (Array.get arrSorted 0 == 10) && (Array.get arrSortedBy 0 == 40) && (Array.get arrRev 0 == 40) then
    List.sum inited + List.sum dist + List.sum distBy + chunkSums + winSums + grpCount + arrFound + arrTryFound + Array.get arrSub 0 + Array.get arrSub 1
else
    0
`
	val := evalFML(t, src)
	// inited = [10; 20; 30; 40] -> 100
	// dist = [1; 2; 3; 4] -> 10
	// distBy = [1; 2; 3] -> 6
	// chunkSums = (1+2) + (3+4) + 5 = 15
	// winSums = (1+2+3) + (2+3+4) = 15
	// grpCount = 2
	// arrFound = 30
	// arrTryFound = 20
	// arrSub = [| 2; 3 |] -> 2 + 3 = 5
	// Total = 100 + 10 + 6 + 15 + 15 + 2 + 30 + 20 + 5 = 203
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 203 {
		t.Fatalf("expected 203 from advanced List/Array combinators, got %v", val)
	}
}

func TestStringExtendedCombinators(t *testing.T) {
	src := `
let emptyOk = String.isEmpty "" && not (String.isEmpty "fml")
let lastIdx = String.lastIndexOf "ab" "ab_cd_ab_ef"
let rep = String.repeat 3 "ha"
let padL = String.padLeft 5 "0" "42"
let padR = String.padRight 5 "." "hi"
let lns = String.lines "alpha\nbeta\ngamma"
let revS = String.rev "stressed"
let allLower = String.forall (fn ch -> ch >= "a" && ch <= "z") "fml"
let hasDigit = String.exists (fn ch -> ch >= "0" && ch <= "9") "v2"

if emptyOk && (rep == "hahaha") && (padL == "00042") && (padR == "hi...") && (revS == "desserts") && allLower && hasDigit then
    lastIdx + (List.length lns) + (String.length padL)
else
    -1
`
	val := evalFML(t, src)
	// lastIdx = 6, List.length lns = 3, String.length padL = 5 -> 14
	if iv, ok := val.(runtime.IntVal); !ok || iv.V != 14 {
		t.Fatalf("expected 14 from extended String combinators, got %v", val)
	}
}

func TestStdlibNegativeErrorPaths(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{"dict_get_missing_key", `let d = Dict.create 4` + "\n" + `Dict.get d "absent"`},
		{"list_head_empty", `List.head []`},
		{"list_tail_empty", `List.tail []`},
		{"list_reduce_empty", `List.reduce (fn a b -> a + b) []`},
		{"array_get_oob_high", `let a = [| 1; 2 |]` + "\n" + `Array.get a 5`},
		{"array_get_oob_neg", `let a = [| 1; 2 |]` + "\n" + `Array.get a (-1)`},
		{"array_set_oob", `let a = [| 1; 2 |]` + "\n" + `Array.set a 5 99`},
		{"option_get_none", `Option.get None`},
		{"chan_send_closed", `let c = Chan.create 1` + "\n" + `Chan.close c` + "\n" + `Chan.send c 42`},
		{"chan_recv_closed_empty", `let c = Chan.create 1` + "\n" + `Chan.close c` + "\n" + `Chan.receive c`},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := types.NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("type error: %v", err)
			}
			prog := ir.Lower(p.Arena, chk.Types, root)
			vm := runtime.NewVM(prog)
			RegisterAll(vm)
			if _, err := vm.Run(); err == nil {
				t.Fatalf("expected runtime error for %s, got nil", tc.name)
			}
		})
	}
}

func TestStringUTF8RuneSemantics(t *testing.T) {
	t.Parallel()
	src := `
let s = "héllo"
let n = String.length s
let sub = String.substring 0 2 s
let idx = String.indexOf "ll" s
let lidx = String.lastIndexOf "l" s
let pl = String.padLeft 7 "." s
let pr = String.padRight 7 "." s
let rv = String.rev s
let jp = "日本語テスト"
let jpLen = String.length jp
let jpSub = String.substring 2 3 jp
let jpIdx = String.indexOf "テ" jp
(n, sub, idx, lidx, pl, pr, rv, jpLen, jpSub, jpIdx)
`
	res := evalFML(t, src)
	tup, ok := res.(runtime.TupleVal)
	if !ok || len(tup.Elems) != 10 {
		t.Fatalf("expected 10-tuple, got %v", res)
	}
	if got := tup.Elems[0].(runtime.IntVal).V; got != 5 {
		t.Fatalf("String.length(\"héllo\") = %d, want 5", got)
	}
	sub := tup.Elems[1].(runtime.StringVal).V
	if sub != "hé" || !utf8.ValidString(sub) {
		t.Fatalf("String.substring 0 2 \"héllo\" = %q (valid=%v), want \"hé\"", sub, utf8.ValidString(sub))
	}
	if got := tup.Elems[2].(runtime.IntVal).V; got != 2 {
		t.Fatalf("String.indexOf \"ll\" \"héllo\" = %d, want 2", got)
	}
	if got := tup.Elems[3].(runtime.IntVal).V; got != 3 {
		t.Fatalf("String.lastIndexOf \"l\" \"héllo\" = %d, want 3", got)
	}
	if got := tup.Elems[4].(runtime.StringVal).V; got != "..héllo" {
		t.Fatalf("String.padLeft 7 \".\" \"héllo\" = %q, want \"..héllo\"", got)
	}
	if got := tup.Elems[5].(runtime.StringVal).V; got != "héllo.." {
		t.Fatalf("String.padRight 7 \".\" \"héllo\" = %q, want \"héllo..\"", got)
	}
	if got := tup.Elems[6].(runtime.StringVal).V; got != "olléh" {
		t.Fatalf("String.rev \"héllo\" = %q, want \"olléh\"", got)
	}
	if got := tup.Elems[7].(runtime.IntVal).V; got != 6 {
		t.Fatalf("String.length(\"日本語テスト\") = %d, want 6", got)
	}
	if got := tup.Elems[8].(runtime.StringVal).V; got != "語テス" {
		t.Fatalf("String.substring 2 3 \"日本語テスト\" = %q, want \"語テス\"", got)
	}
	if got := tup.Elems[9].(runtime.IntVal).V; got != 3 {
		t.Fatalf("String.indexOf \"テ\" \"日本語テスト\" = %d, want 3", got)
	}
}

func TestStdlibCombinatorsErrorAndEdgePaths(t *testing.T) {
	t.Parallel()
	runErr := func(src string) error {
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			return err
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			return err
		}
		prog := ir.Lower(p.Arena, chk.Types, root)
		vm := runtime.NewVM(prog)
		RegisterAll(vm)
		_, err = vm.Run()
		return err
	}

	// Runtime error cases across List, Array, String, Option, Map, Set, Regex, Time, Crypto
	errSrcs := []string{
		`List.head []`,
		`List.tail []`,
		`List.reduce (fn a b -> a + b) []`,
		`List.chunkBySize 0 [1; 2]`,
		`List.windowed 0 [1; 2]`,
		`Array.get [| 1; 2 |] 5`,
		`Array.get [| 1; 2 |] (-1)`,
		`Array.set [| 1; 2 |] 5 9`,
		`Array.find (fn x -> x > 99) [| 1; 2 |]`,
		`Array.sub [| 1; 2 |] (-1) 1`,
		`Array.sub [| 1; 2 |] 1 5`,
		`Option.get None`,
		`Map.find "missing" Map.empty`,
		`Map.findKey (fn k v -> v > 99) (Map.ofList [("a", 1)])`,
		`Set.minElement Set.empty`,
		`Set.maxElement Set.empty`,
		`Regex.isMatch "[" "abc"`,
		`Regex.find "[" "abc"`,
		`Regex.findAll "[" "abc"`,
		`Regex.replace "[" "x" "abc"`,
		`Regex.split "[" "abc"`,
		`Regex.groups "[" "abc"`,
	}
	for _, s := range errSrcs {
		if err := runErr(s); err == nil {
			t.Fatalf("expected runtime error for %q, got nil", s)
		}
	}

	// Edge cases that return cleanly (empty lists, clamped negative/out-of-range args, etc.)
	okSrc := `
let a = List.rev []
let a2 = List.init (-1) (fn i -> i)
let a3 = Array.init (-1) (fn i -> i)
let b = List.sortBy (fn x -> x) []
let c = List.windowed 5 [1; 2]
let d = List.chunkBySize 5 []
let e = List.distinct []
let f = List.groupBy (fn x -> x) []
let g = List.zip [] [1; 2]
let h = List.sum []
let i = Array.sort [| |]
let j = Array.rev [| |]
let k = Array.sub [| 1; 2; 3 |] 1 0
let l = String.isEmpty "" && not (String.isEmpty "x")
let m = String.exists (fn c -> c == "z") "abc"
let n = String.forall (fn c -> c == "a") ""
let o = String.lines ""
let p = String.lines "a\r\nb\nc"
let q = String.padLeft 2 "." "hello"
let r = String.padRight 2 "." "hello"
let s = String.repeat 0 "ab"
let sNeg = String.repeat (-1) "ab"
let t1 = String.substring 10 5 "abc"
let t2 = String.substring 1 50 "abc"
let t3 = String.substring (-1) 2 "abc"
let t4 = String.substring 0 (-1) "abc"
let u = String.indexOf "z" "abc"
let v = String.lastIndexOf "z" "abc"
let w = Map.isEmpty Map.empty && Set.isEmpty Set.empty
let x = Option.isNone (Map.tryFindKey (fn _ v -> v > 9) (Map.ofList [("a", 1)]))
let y = Result.isError (Time.parseIso "not-a-date")
let z = Result.isError (Crypto.base64Decode "!!!not_base64!!!")
let ch = Crypto.randomBytesHex (-1)
let s1 = Seq.toList (Seq.take 0 (Seq.ofList [1; 2]))
let s2 = Seq.toList (Seq.skip 5 (Seq.ofList [1; 2]))
let s3 = Seq.toList (Seq.takeWhile (fn v -> v < 0) (Seq.ofList [1; 2]))
let s4 = Seq.toList (Seq.zip (Seq.ofList [1]) (Seq.ofList [2; 3]))
let s5 = Seq.sum Seq.empty
let tup = (a, a2, a3, b, c, d, e, f, g, h, i, j, k, m, o, p, q, r, s, sNeg, t1, t2, t3, t4, u, v, ch, s1, s2, s3, s4, s5)
l && n && w && x && y && z && (fst (true, tup))
`
	if got := evalFML(t, okSrc); got != (runtime.BoolVal{V: true}) {
		t.Fatalf("expected true from stdlib edge cases, got %v", got)
	}

	// Callback error propagation across List, Array, and String combinators
	cbErrSrcs := []string{
		`List.map (fn _ -> failwith "e") [1]`,
		`List.filter (fn _ -> failwith "e") [1]`,
		`List.fold (fn _ _ -> failwith "e") 0 [1]`,
		`List.reduce (fn _ _ -> failwith "e") [1; 2]`,
		`List.exists (fn _ -> failwith "e") [1]`,
		`List.forall (fn _ -> failwith "e") [1]`,
		`List.tryFind (fn _ -> failwith "e") [1]`,
		`List.choose (fn _ -> failwith "e") [1]`,
		`List.collect (fn _ -> failwith "e") [1]`,
		`List.partition (fn _ -> failwith "e") [1]`,
		`List.sortBy (fn _ -> failwith "e") [1; 2]`,
		`List.distinctBy (fn _ -> failwith "e") [1]`,
		`List.groupBy (fn _ -> failwith "e") [1]`,
		`List.init 2 (fn _ -> failwith "e")`,
		`Array.map (fn _ -> failwith "e") [| 1 |]`,
		`Array.filter (fn _ -> failwith "e") [| 1 |]`,
		`Array.fold (fn _ _ -> failwith "e") 0 [| 1 |]`,
		`Array.find (fn _ -> failwith "e") [| 1 |]`,
		`Array.tryFind (fn _ -> failwith "e") [| 1 |]`,
		`Array.exists (fn _ -> failwith "e") [| 1 |]`,
		`Array.forall (fn _ -> failwith "e") [| 1 |]`,
		`Array.sortBy (fn _ -> failwith "e") [| 1; 2 |]`,
		`Array.init 2 (fn _ -> failwith "e")`,
		`String.exists (fn _ -> failwith "e") "a"`,
		`String.forall (fn _ -> failwith "e") "a"`,
		`Option.map (fn _ -> failwith "e") (Some 1)`,
		`Option.bind (fn _ -> failwith "e") (Some 1)`,
		`Option.filter (fn _ -> failwith "e") (Some 1)`,
		`Result.map (fn _ -> failwith "e") (Ok 1)`,
		`Result.mapError (fn _ -> failwith "e") (Error "x")`,
		`Result.bind (fn _ -> failwith "e") (Ok 1)`,
	}
	for _, s := range cbErrSrcs {
		if err := runErr(s); err == nil {
			t.Fatalf("expected callback error for %q, got nil", s)
		}
	}
}

func makeIntArray(n int) *runtime.ArrayVal {
	elems := make([]runtime.Value, n)
	for i := 0; i < n; i++ {
		elems[i] = runtime.IntVal{V: int64(i)}
	}
	return &runtime.ArrayVal{Elems: elems}
}

func TestM5F09ArrayAndSeqNoEagerSnapshot(t *testing.T) {
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)

	bigArr := makeIntArray(10000)
	matchZero := &runtime.BuiltinVal{
		Name:  "matchZero",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			iv, ok := args[0].(runtime.IntVal)
			return runtime.BoolVal{V: ok && iv.V == 0}, nil
		},
	}
	isPositive := &runtime.BuiltinVal{
		Name:  "isPositive",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			iv, ok := args[0].(runtime.IntVal)
			return runtime.BoolVal{V: ok && iv.V > 0}, nil
		},
	}

	arrFind := vm.Globals[prog.Strings.InternString("Array.find")].(*runtime.BuiltinVal)
	arrTryFind := vm.Globals[prog.Strings.InternString("Array.tryFind")].(*runtime.BuiltinVal)
	arrExists := vm.Globals[prog.Strings.InternString("Array.exists")].(*runtime.BuiltinVal)
	arrForall := vm.Globals[prog.Strings.InternString("Array.forall")].(*runtime.BuiltinVal)
	arrSub := vm.Globals[prog.Strings.InternString("Array.sub")].(*runtime.BuiltinVal)
	arrMap := vm.Globals[prog.Strings.InternString("Array.map")].(*runtime.BuiltinVal)
	arrFilter := vm.Globals[prog.Strings.InternString("Array.filter")].(*runtime.BuiltinVal)
	arrFold := vm.Globals[prog.Strings.InternString("Array.fold")].(*runtime.BuiltinVal)
	arrRev := vm.Globals[prog.Strings.InternString("Array.rev")].(*runtime.BuiltinVal)
	arrToList := vm.Globals[prog.Strings.InternString("Array.toList")].(*runtime.BuiltinVal)
	arrSort := vm.Globals[prog.Strings.InternString("Array.sort")].(*runtime.BuiltinVal)
	seqTake := vm.Globals[prog.Strings.InternString("Seq.take")].(*runtime.BuiltinVal)
	seqToList := vm.Globals[prog.Strings.InternString("Seq.toList")].(*runtime.BuiltinVal)

	// Verify early-exit semantics on element 0.
	if v, err := arrFind.Fn(vm, []runtime.Value{matchZero, bigArr}); err != nil || !runtime.ValuesEqual(v, runtime.IntVal{V: 0}) {
		t.Fatalf("Array.find failed: v=%v err=%v", v, err)
	}
	if v, err := arrTryFind.Fn(vm, []runtime.Value{matchZero, bigArr}); err != nil || v.(runtime.ADTVal).TagName != "Some" {
		t.Fatalf("Array.tryFind failed: v=%v err=%v", v, err)
	}
	if v, err := arrExists.Fn(vm, []runtime.Value{matchZero, bigArr}); err != nil || v != (runtime.BoolVal{V: true}) {
		t.Fatalf("Array.exists failed: v=%v err=%v", v, err)
	}
	if v, err := arrForall.Fn(vm, []runtime.Value{isPositive, bigArr}); err != nil || v != (runtime.BoolVal{V: false}) {
		t.Fatalf("Array.forall failed: v=%v err=%v", v, err)
	}

	// Verify Array.sub extracts exact small subrange without snapshotting full 10,000 array.
	subVal, err := arrSub.Fn(vm, []runtime.Value{bigArr, runtime.IntVal{V: 5000}, runtime.IntVal{V: 4}})
	if err != nil {
		t.Fatalf("Array.sub failed: %v", err)
	}
	subArr := subVal.(*runtime.ArrayVal)
	if subArr.Len() != 4 {
		t.Fatalf("Array.sub len = %d, want 4", subArr.Len())
	}
	for i := 0; i < 4; i++ {
		if el, _ := subArr.Get(i); !runtime.ValuesEqual(el, runtime.IntVal{V: int64(5000 + i)}) {
			t.Fatalf("Array.sub[%d] = %v, want %d", i, el, 5000+i)
		}
	}

	// Verify Seq.take 5 on 10,000-element ArrayVal avoids copying all 10,000 elements.
	seqVal, err := seqTake.Fn(vm, []runtime.Value{runtime.IntVal{V: 5}, bigArr})
	if err != nil {
		t.Fatalf("Seq.take failed: %v", err)
	}
	listVal, err := seqToList.Fn(vm, []runtime.Value{seqVal})
	if err != nil {
		t.Fatalf("Seq.toList failed: %v", err)
	}
	gotSlice := runtime.ListToSlice(listVal)
	if len(gotSlice) != 5 || !runtime.ValuesEqual(gotSlice[4], runtime.IntVal{V: 4}) {
		t.Fatalf("Seq.take 5 bigArr = %v", gotSlice)
	}

	// Verify race-free concurrent reads (Array combinators + Seq over Array) during Array.set writes.
	shared := makeIntArray(128)
	idFn := &runtime.BuiltinVal{
		Name:  "id",
		Arity: 1,
		Fn:    func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) { return args[0], nil },
	}
	addFn := &runtime.BuiltinVal{
		Name:  "add",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.IntVal{V: args[0].(runtime.IntVal).V + args[1].(runtime.IntVal).V}, nil
		},
	}

	var writerWG, readerWG sync.WaitGroup
	stop := make(chan struct{})
	writerWG.Add(1)
	go func() {
		defer writerWG.Done()
		for i := 0; ; i++ {
			select {
			case <-stop:
				return
			default:
				shared.Set(i%128, runtime.IntVal{V: int64(i % 256)})
			}
		}
	}()

	for g := 0; g < 4; g++ {
		readerWG.Add(1)
		go func() {
			defer readerWG.Done()
			wVM := vm.CloneForWorker()
			for i := 0; i < 30; i++ {
				_, _ = arrExists.Fn(wVM, []runtime.Value{matchZero, shared})
				_, _ = arrForall.Fn(wVM, []runtime.Value{isPositive, shared})
				_, _ = arrTryFind.Fn(wVM, []runtime.Value{matchZero, shared})
				_, _ = arrSub.Fn(wVM, []runtime.Value{shared, runtime.IntVal{V: 10}, runtime.IntVal{V: 8}})
				_, _ = arrMap.Fn(wVM, []runtime.Value{idFn, shared})
				_, _ = arrFilter.Fn(wVM, []runtime.Value{isPositive, shared})
				_, _ = arrFold.Fn(wVM, []runtime.Value{addFn, runtime.IntVal{V: 0}, shared})
				_, _ = arrRev.Fn(wVM, []runtime.Value{shared})
				_, _ = arrToList.Fn(wVM, []runtime.Value{shared})
				_, _ = arrSort.Fn(wVM, []runtime.Value{shared})
				s, _ := seqTake.Fn(wVM, []runtime.Value{runtime.IntVal{V: 5}, shared})
				_, _ = seqToList.Fn(wVM, []runtime.Value{s})
			}
		}()
	}
	readerWG.Wait()
	close(stop)
	writerWG.Wait()
}

func TestM5F10ListCombinatorsDirectTraversal(t *testing.T) {
	t.Parallel()
	src := `
let xs = [1; 2; 3; 4; 5]
let ys = [10; 20; 30]
let zipped = List.zip xs ys
let (evens, odds) = List.partition (fn x -> x % 2 == 0) xs
let chosen = List.choose (fn x -> if x > 2 then Some (x * 10) else None) xs
let collected = List.collect (fn x -> if x % 2 == 0 then [x; x * 10] else []) xs
let inited = List.init 4 (fn i -> i * 3)
let distincted = List.distinct [3; 1; 2; 1; 3; 4; 2]
let distinctBy = List.distinctBy (fn x -> x % 3) [1; 4; 2; 5; 3; 6]
let chunks = List.chunkBySize 2 xs

let ok =
    zipped == [(1, 10); (2, 20); (3, 30)]
    && evens == [2; 4]
    && odds == [1; 3; 5]
    && chosen == [30; 40; 50]
    && collected == [2; 20; 4; 40]
    && inited == [0; 3; 6; 9]
    && distincted == [3; 1; 2; 4]
    && distinctBy == [1; 2; 3]
    && chunks == [[1; 2]; [3; 4]; [5]]
    && List.zip [] xs == []
    && List.partition (fn _ -> true) [] == ([], [])
    && List.choose (fn _ -> None) xs == []
    && List.collect (fn _ -> []) xs == []
    && List.init 0 (fn i -> i) == []
    && List.chunkBySize 3 [] == []
ok
`
	if got := evalFML(t, src); got != (runtime.BoolVal{V: true}) {
		t.Fatalf("expected true from M5-F10 direct List combinators test, got %v", got)
	}
}

func BenchmarkM5F09ArrayExistsEarlyExit(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	arr := makeIntArray(10000)
	pred := &runtime.BuiltinVal{
		Name:  "isZero",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.BoolVal{V: args[0].(runtime.IntVal).V == 0}, nil
		},
	}
	arrExists := vm.Globals[prog.Strings.InternString("Array.exists")].(*runtime.BuiltinVal)
	callArgs := []runtime.Value{pred, arr}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := arrExists.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F09ArraySubSmall(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	arr := makeIntArray(10000)
	arrSub := vm.Globals[prog.Strings.InternString("Array.sub")].(*runtime.BuiltinVal)
	callArgs := []runtime.Value{arr, runtime.IntVal{V: 5000}, runtime.IntVal{V: 4}}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := arrSub.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F09SeqTakeFromArray(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	arr := makeIntArray(10000)
	seqTake := vm.Globals[prog.Strings.InternString("Seq.take")].(*runtime.BuiltinVal)
	seqToList := vm.Globals[prog.Strings.InternString("Seq.toList")].(*runtime.BuiltinVal)
	takeArgs := []runtime.Value{runtime.IntVal{V: 5}, arr}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		s, err := seqTake.Fn(vm, takeArgs)
		if err != nil {
			b.Fatal(err)
		}
		if _, err := seqToList.Fn(vm, []runtime.Value{s}); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F10ListCollect(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	outer := make([]runtime.Value, 200)
	for i := range outer {
		outer[i] = runtime.IntVal{V: int64(i)}
	}
	listVal := runtime.SliceToList(outer)
	innerSample := runtime.SliceToList([]runtime.Value{
		runtime.IntVal{V: 1}, runtime.IntVal{V: 2}, runtime.IntVal{V: 3}, runtime.IntVal{V: 4}, runtime.IntVal{V: 5},
	})
	mapper := &runtime.BuiltinVal{
		Name:  "mapper",
		Arity: 1,
		Fn:    func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) { return innerSample, nil },
	}
	listCollect := vm.Globals[prog.Strings.InternString("List.collect")].(*runtime.BuiltinVal)
	callArgs := []runtime.Value{mapper, listVal}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := listCollect.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F10ListPartition(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	items := make([]runtime.Value, 500)
	for i := range items {
		items[i] = runtime.IntVal{V: int64(i)}
	}
	listVal := runtime.SliceToList(items)
	pred := &runtime.BuiltinVal{
		Name:  "even",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			return runtime.BoolVal{V: args[0].(runtime.IntVal).V%2 == 0}, nil
		},
	}
	listPart := vm.Globals[prog.Strings.InternString("List.partition")].(*runtime.BuiltinVal)
	callArgs := []runtime.Value{pred, listVal}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := listPart.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F10ListZip(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	items := make([]runtime.Value, 500)
	for i := range items {
		items[i] = runtime.IntVal{V: int64(i)}
	}
	l1 := runtime.SliceToList(items)
	l2 := runtime.SliceToList(items)
	listZip := vm.Globals[prog.Strings.InternString("List.zip")].(*runtime.BuiltinVal)
	callArgs := []runtime.Value{l1, l2}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := listZip.Fn(vm, callArgs); err != nil {
			b.Fatal(err)
		}
	}
}

func TestM5F13InlineFNVHashParityAndZeroAlloc(t *testing.T) {
	// Verify bit-for-bit parity with standard hash/fnv.New64a on composite values.
	refHash := func(v runtime.Value) uint64 {
		h := fnv.New64a()
		var walk func(v runtime.Value, depth int)
		walk = func(v runtime.Value, depth int) {
			v = runtime.Deref(v)
			if depth > 16 {
				_, _ = h.Write([]byte{'D'})
				return
			}
			var b [8]byte
			putU64 := func(tag byte, u uint64) {
				_, _ = h.Write([]byte{tag})
				b[0] = byte(u)
				b[1] = byte(u >> 8)
				b[2] = byte(u >> 16)
				b[3] = byte(u >> 24)
				b[4] = byte(u >> 32)
				b[5] = byte(u >> 40)
				b[6] = byte(u >> 48)
				b[7] = byte(u >> 56)
				_, _ = h.Write(b[:])
			}
			switch tv := v.(type) {
			case runtime.UnitVal:
				_, _ = h.Write([]byte{'U'})
			case runtime.BoolVal:
				if tv.V {
					_, _ = h.Write([]byte{'B', 1})
				} else {
					_, _ = h.Write([]byte{'B', 0})
				}
			case runtime.IntVal:
				putU64('I', uint64(tv.V))
			case runtime.FloatVal:
				f := tv.V
				if f == 0 {
					f = 0
				}
				putU64('F', math.Float64bits(f))
			case runtime.StringVal:
				putU64('S', uint64(len(tv.V)))
				_, _ = h.Write([]byte(tv.V))
			case runtime.TupleVal:
				putU64('T', uint64(len(tv.Elems)))
				for _, e := range tv.Elems {
					walk(e, depth+1)
				}
			case *runtime.ListVal:
				_, _ = h.Write([]byte{'L'})
				for curr := tv; curr != nil && !curr.Empty; curr = curr.Tail {
					walk(curr.Head, depth+1)
				}
				_, _ = h.Write([]byte{0})
			case runtime.ADTVal:
				putU64('A', uint64(len(tv.TagName)))
				_, _ = h.Write([]byte(tv.TagName))
				if tv.Payload != nil {
					walk(tv.Payload, depth+1)
				}
			default:
				s := v.String()
				putU64('X', uint64(len(s)))
				_, _ = h.Write([]byte(s))
			}
		}
		walk(v, 0)
		return h.Sum64()
	}

	var deep runtime.Value = runtime.IntVal{V: 1}
	for i := 0; i < 20; i++ {
		deep = runtime.TupleVal{Elems: []runtime.Value{deep}}
	}

	composite := runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "composite-key"},
		runtime.IntVal{V: -42},
		runtime.FloatVal{V: math.Copysign(0, -1)},
		runtime.BoolVal{V: true},
		runtime.Unit,
		runtime.SliceToList([]runtime.Value{runtime.StringVal{V: "a"}, runtime.StringVal{V: "b"}}),
		runtime.ADTVal{TagName: "Some", Payload: runtime.StringVal{V: "inner"}},
	}}

	samples := []runtime.Value{
		runtime.Unit,
		runtime.BoolVal{V: true},
		runtime.BoolVal{V: false},
		runtime.IntVal{V: 123456789},
		runtime.FloatVal{V: 0.0},
		runtime.FloatVal{V: math.Copysign(0, -1)},
		runtime.FloatVal{V: 3.14159},
		runtime.StringVal{V: "hello world"},
		composite,
		deep,
	}
	for i, s := range samples {
		got := hashRuntimeVal(s)
		want := refHash(s)
		if got != want {
			t.Fatalf("sample[%d] hash mismatch: got %x want %x", i, got, want)
		}
	}

	// Verify -0.0 and +0.0 produce identical hashes.
	if hashRuntimeVal(runtime.FloatVal{V: 0.0}) != hashRuntimeVal(runtime.FloatVal{V: math.Copysign(0, -1)}) {
		t.Fatalf("expected +0.0 and -0.0 to hash identically")
	}

	// Verify zero heap allocations when hashing composite keys.
	var keyVal runtime.Value = composite
	allocs := testing.AllocsPerRun(100, func() {
		_ = hashRuntimeVal(keyVal)
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs for hashRuntimeVal(composite), got %v", allocs)
	}
}

func TestM5F14SubstringAndLinesParity(t *testing.T) {
	refSub := func(s string, startI64, lengthI64 int64) string {
		if startI64 < 0 {
			startI64 = 0
		}
		if lengthI64 <= 0 {
			return ""
		}
		runes := []rune(s)
		n := int64(len(runes))
		if startI64 >= n {
			return ""
		}
		if lengthI64 > n-startI64 {
			lengthI64 = n - startI64
		}
		return string(runes[int(startI64) : int(startI64)+int(lengthI64)])
	}

	subCases := []struct {
		s          string
		start, len int64
	}{
		{"", 0, 5},
		{"abcdef", 0, 3},
		{"abcdef", 2, 3},
		{"abcdef", -5, 2},
		{"abcdef", 2, 0},
		{"abcdef", 2, -1},
		{"abcdef", 6, 2},
		{"abcdef", 10, 5},
		{"abcdef", 1, math.MaxInt64},
		{"héllo 🌍日本語!", 0, 1},
		{"héllo 🌍日本語!", 1, 6},
		{"héllo 🌍日本語!", 6, 4},
		{"héllo 🌍日本語!", 7, 100},
		{"héllo 🌍日本語!", 11, 5},
		{"a\xffb\xfe日本語", 0, 5},
		{"a\xffb\xfe日本語", 1, 3},
	}
	for _, tc := range subCases {
		got := substringRunes(tc.s, tc.start, tc.len)
		want := refSub(tc.s, tc.start, tc.len)
		if got != want {
			t.Fatalf("substringRunes(%q, %d, %d) = %q, want %q", tc.s, tc.start, tc.len, got, want)
		}
	}

	// Verify 0 allocs for ASCII and valid UTF-8 substringRunes.
	asciiStr := strings.Repeat("abcdefghij", 1000)
	if allocs := testing.AllocsPerRun(100, func() {
		_ = substringRunes(asciiStr, 100, 20)
	}); allocs != 0 {
		t.Fatalf("expected 0 allocs for ASCII substringRunes, got %v", allocs)
	}
	utf8Str := strings.Repeat("héllo🌍日本語", 200)
	if allocs := testing.AllocsPerRun(100, func() {
		_ = substringRunes(utf8Str, 10, 15)
	}); allocs != 0 {
		t.Fatalf("expected 0 allocs for valid UTF-8 substringRunes, got %v", allocs)
	}

	// Verify String.lines (trimTrailingNewline=false) parity.
	refStringLines := func(raw string) []string {
		s := strings.ReplaceAll(raw, "\r\n", "\n")
		if s == "" {
			return nil
		}
		return strings.Split(s, "\n")
	}
	// Verify File.readLines (trimTrailingNewline=true) parity.
	refFileLines := func(raw string) []string {
		s := strings.ReplaceAll(raw, "\r\n", "\n")
		s = strings.TrimSuffix(s, "\n")
		if s == "" {
			return nil
		}
		return strings.Split(s, "\n")
	}

	lineInputs := []string{
		"",
		"abc",
		"a\nb",
		"a\r\nb\nc",
		"a\n",
		"a\r\n",
		"\n",
		"\r\n",
		"a\n\n",
		"a\r\n\r\n",
		"a\rb",
		"a\r",
		"a\r\r\nb",
		"a\r\r\nb\n",
		"a\r\r\n",
	}
	listToStrings := func(lv *runtime.ListVal) []string {
		var out []string
		for curr := lv; curr != nil && !curr.Empty; curr = curr.Tail {
			out = append(out, curr.Head.(runtime.StringVal).V)
		}
		return out
	}
	equalStrings := func(a, b []string) bool {
		if len(a) != len(b) {
			return false
		}
		for i := range a {
			if a[i] != b[i] {
				return false
			}
		}
		return true
	}

	for _, in := range lineInputs {
		gotStr := listToStrings(splitLinesToList(in, false))
		wantStr := refStringLines(in)
		if !equalStrings(gotStr, wantStr) {
			t.Fatalf("splitLinesToList(%q, false) = %q, want %q", in, gotStr, wantStr)
		}
		gotFile := listToStrings(splitLinesToList(in, true))
		wantFile := refFileLines(in)
		if !equalStrings(gotFile, wantFile) {
			t.Fatalf("splitLinesToList(%q, true) = %q, want %q", in, gotFile, wantFile)
		}
	}
}

func BenchmarkM5F13HashCompositeKey(b *testing.B) {
	var key runtime.Value = runtime.TupleVal{Elems: []runtime.Value{
		runtime.StringVal{V: "user-session-key"},
		runtime.IntVal{V: 42},
		runtime.ADTVal{TagName: "Some", Payload: runtime.StringVal{V: "active"}},
	}}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = hashRuntimeVal(key)
	}
}

func BenchmarkM5F14StringSubstringASCII(b *testing.B) {
	s := strings.Repeat("abcdefghij", 1000) // 10 KB
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = substringRunes(s, 100, 20)
	}
}

func BenchmarkM5F14StringSubstringUTF8(b *testing.B) {
	s := strings.Repeat("héllo🌍日本語", 200)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = substringRunes(s, 20, 15)
	}
}

func BenchmarkM5F14StringLines(b *testing.B) {
	var sb strings.Builder
	for i := 0; i < 500; i++ {
		sb.WriteString("line-content-payload\r\n")
	}
	raw := sb.String()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = splitLinesToList(raw, false)
	}
}
