package stdlib

import (
	"math/rand"
	"strings"
	"sync"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/types"
)

func runWithStdlib(t *testing.T, src string) runtime.Value {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := runtime.NewVM(prog)
	RegisterCollections(vm)
	RegisterSeq(vm)
	RegisterFormat(vm)
	RegisterMailbox(vm)
	val, err := vm.Run()
	if err != nil {
		t.Fatalf("runtime error: %v", err)
	}
	return val
}

func TestCollections(t *testing.T) {
	// Test sync.Pool node reuse directly
	n := AcquireAVLNode(runtime.IntVal{V: 1}, runtime.StringVal{V: "one"}, nil, nil)
	ReleaseAVLNode(n)
	n2 := AcquireAVLNode(runtime.IntVal{V: 2}, runtime.StringVal{V: "two"}, nil, nil)
	if n2.Height != 1 {
		t.Fatalf("expected height 1 on pooled AVLNode, got %d", n2.Height)
	}

	// Test persistent immutability across branches in FML
	src := `
let m0 = Map.empty
let m1 = Map.add "a" 10 m0
let m2 = Map.add "b" 20 m1
let m3 = Map.add "a" 99 m2

let v1 = Map.find "a" m1
let v3 = Map.find "a" m3
let hasBInM1 = Map.containsKey "b" m1

let s0 = Set.empty
let s1 = Set.add 42 (Set.add 7 s0)
let has42 = Set.contains 42 s1
let has99 = Set.contains 99 s1

if (not hasBInM1) && has42 && (not has99) then v1 + v3 else 0
`
	res := runWithStdlib(t, src)
	// v1 (10) + v3 (99) = 109
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 109 {
		t.Fatalf("expected 109 from persistent Map/Set operations, got %v", res)
	}
}

func TestSetAlgebraAndMapRemoveKeysValues(t *testing.T) {
	src := `
let s1 = Set.ofList [10; 20; 30; 40]
let s2 = Set.ofList [30; 40; 50]
let u = Set.union s1 s2
let inter = Set.intersect s1 s2
let d = Set.diff s1 s2
let dRemoved = Set.remove 10 d
let isSub = Set.isSubset inter u

let m = Map.add "x" 5 (Map.add "y" 15 (Map.add "z" 25 Map.empty))
let m2 = Map.remove "y" m
let kCount = Map.count m2

if isSub && (Set.count u == 5) && (Set.count inter == 2) && (Set.count dRemoved == 1) then
    kCount + (Map.find "x" m2) + (Map.find "z" m2)
else
    0
`
	res := runWithStdlib(t, src)
	// kCount (2) + 5 + 25 = 32
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 32 {
		t.Fatalf("expected 32 from Set algebra and Map.remove, got %v", res)
	}
}

func TestMapAndSetHigherOrderCombinators(t *testing.T) {
	src := `
let m = Map.ofList [("a", 10); ("b", 20); ("c", 30)]
let mDoubled = Map.map (fn _ v -> v * 2) m
let mFiltered = Map.filter (fn _ v -> v > 20) mDoubled
let mSum = Map.fold (fn acc _ v -> acc + v) 0 mFiltered
let pairsLen =
    match Map.toList mFiltered with
    | [_; _] -> 2
    | _ -> 0

let s = Set.ofList [1; 2; 3; 4]
let sMapped = Set.map (fn x -> x * 10) s
let sFiltered = Set.filter (fn x -> x >= 20) sMapped
let sSum = Set.fold (fn acc x -> acc + x) 0 sFiltered

mSum + pairsLen + sSum
`
	res := runWithStdlib(t, src)
	// mDoubled: a=20, b=40, c=60 -> mFiltered: b=40, c=60 -> mSum=100, pairsLen=2
	// sMapped: 10, 20, 30, 40 -> sFiltered: 20, 30, 40 -> sSum=90
	// Total = 100 + 2 + 90 = 192
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 192 {
		t.Fatalf("expected 192 from Map/Set higher-order combinators, got %v", res)
	}
}

func TestMapAndSetPredicatesPartitionAndExtrema(t *testing.T) {
	src := `
let m = Map.ofList [(1, 10); (2, 20); (3, 30); (4, 40)]
let mEmpty = Map.isEmpty Map.empty
let mNonEmpty = not (Map.isEmpty m)
let mHas30 = Map.exists (fn _ v -> v == 30) m
let mAllPos = Map.forall (fn k v -> k > 0 && v > 0) m
let kFound = Map.findKey (fn _ v -> v >= 25) m
let kTryFound =
    match Map.tryFindKey (fn k _ -> k == 4) m with
    | Some k -> k
    | None -> 0
let kTryMissing =
    match Map.tryFindKey (fn k _ -> k == 99) m with
    | Some _ -> 1
    | None -> 0
let mParts = Map.partition (fn _ v -> v >= 25) m
let mYes = fst mParts
let mNo = snd mParts

let s1 = Set.ofList [10; 20; 30; 40]
let s2 = Set.ofList [20; 30]
let sEmpty = Set.isEmpty Set.empty
let sSup = Set.isSuperset s1 s2
let sHas20 = Set.exists (fn x -> x == 20) s1
let sAllTens = Set.forall (fn x -> x % 10 == 0) s1
let sParts = Set.partition (fn x -> x > 20) s1
let sYes = fst sParts
let sNo = snd sParts
let sMin = Set.minElement s1
let sMax = Set.maxElement s1

if mEmpty && mNonEmpty && mHas30 && mAllPos && sEmpty && sSup && sHas20 && sAllTens && (kTryMissing == 0) then
    kFound + kTryFound + (Map.count mYes) + (Map.count mNo) + (Set.count sYes) + (Set.count sNo) + sMin + sMax
else
    0
`
	res := runWithStdlib(t, src)
	// kFound (3) + kTryFound (4) + Map.count mYes (2) + Map.count mNo (2) + Set.count sYes (2) + Set.count sNo (2) + sMin (10) + sMax (40) = 65
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 65 {
		t.Fatalf("expected 65 from Map/Set predicates, partition, and extrema, got %v", res)
	}
}

func runWithAllStdlib(t *testing.T, src string) runtime.Value {
	t.Helper()
	p, root, err := parser.ParseSource([]byte(src), nil)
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
	val, err := vm.Run()
	if err != nil {
		t.Fatalf("runtime error: %v", err)
	}
	return val
}

func TestDictOperationsAndConversions(t *testing.T) {
	src := `
// Frequency counter using mutable O(1) Dict and for-in loop
let countFrequencies (tokens: string list) =
    let d = Dict.create (List.length tokens)
    for t in tokens do
        let c = Dict.tryFind d t |> Option.defaultValue 0
        Dict.add d t (c + 1)
    d

let freq = countFrequencies ["go"; "fml"; "go"; "ml"; "go"; "fml"]
let goCount = Dict.get freq "go"
let fmlCount = Dict.get freq "fml"
let hasMl = Dict.containsKey freq "ml"
let removedMl = Dict.remove freq "ml"
let removedAgain = Dict.remove freq "ml"
let countAfterRemove = Dict.count freq

// Snapshot to persistent Map
let snap = Dict.toMap freq
Dict.set freq "go" 999
let snapGo = Map.find "go" snap
let liveGo = Dict.get freq "go"

// Catch missing key via try...with
let missingVal =
    try
        Dict.get freq "nonexistent"
    with
    | Failure _ -> -1

// Compound tuple keys + ofList / toList / keys / values / clear
let coords = Dict.ofList [((1, 2), 10); ((3, 4), 20)]
let c1 = Dict.get coords (1, 2)
let keySum = List.length (Dict.keys coords) + List.length (Dict.values coords) + List.length (Dict.toList coords)
Dict.clear coords
let clearedCount = Dict.count coords

if hasMl && removedMl && (not removedAgain) && (clearedCount == 0) then
    goCount + fmlCount + countAfterRemove + snapGo + liveGo + missingVal + c1 + keySum
else
    0
`
	res := runWithAllStdlib(t, src)
	// goCount(3) + fmlCount(2) + countAfterRemove(2) + snapGo(3) + liveGo(999) + missingVal(-1) + c1(10) + keySum(6) = 1024
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 1024 {
		t.Fatalf("expected 1024 from Dict operations, got %v", res)
	}
}

func TestStringBuilderOperations(t *testing.T) {
	src := `
type Item = { Name: string; Score: float }
let buildReport (items: Item list) =
    let sb = StringBuilder.create ()
    StringBuilder.appendLine sb "=== Report ==="
    for item in items do
        StringBuilder.append sb ($"{item.Name}:{item.Score:0.0};")
    let lenBefore = StringBuilder.length sb
    let out = StringBuilder.toString sb
    StringBuilder.clear sb
    let lenAfter = StringBuilder.length sb
    (out, lenBefore, lenAfter)

let (report, lenBefore, lenAfter) =
    buildReport [{ Name = "A"; Score = 9.5 }; { Name = "B"; Score = 10.0 }]

if lenAfter == 0 && lenBefore == String.length report then report else "FAIL"
`
	res := runWithAllStdlib(t, src)
	want := "=== Report ===\nA:9.5;B:10.0;"
	if sv, ok := res.(runtime.StringVal); !ok || sv.V != want {
		t.Fatalf("expected %q, got %v", want, res)
	}
}

func TestStringBuilderUTF8RuneParity(t *testing.T) {
	t.Parallel()
	src := `
let sb = StringBuilder.create ()
StringBuilder.append sb "héllo 🌍"
let len1 = StringBuilder.length sb
let strLen1 = String.length (StringBuilder.toString sb)
StringBuilder.appendLine sb "日本語"
let len2 = StringBuilder.length sb
let strLen2 = String.length (StringBuilder.toString sb)
StringBuilder.append sb "αβγ"
let len3 = StringBuilder.length sb
let strLen3 = String.length (StringBuilder.toString sb)
StringBuilder.clear sb
let len4 = StringBuilder.length sb
(len1, strLen1, len2, strLen2, len3, strLen3, len4)
`
	res := runWithAllStdlib(t, src)
	tup, ok := res.(runtime.TupleVal)
	if !ok || len(tup.Elems) != 7 {
		t.Fatalf("expected 7-tuple of lengths, got %v", res)
	}
	want := []int64{7, 7, 11, 11, 14, 14, 0}
	for i, w := range want {
		iv, ok := tup.Elems[i].(runtime.IntVal)
		if !ok || iv.V != w {
			t.Fatalf("elem[%d]: expected %d, got %v", i, w, tup.Elems[i])
		}
	}
}

func verifyAVLInvariants(t *testing.T, root *AVLNode) (int8, int64) {
	t.Helper()
	var walk func(n *AVLNode, minKey, maxKey *int64) (int8, int64)
	walk = func(n *AVLNode, minKey, maxKey *int64) (int8, int64) {
		if n == nil {
			return 0, 0
		}
		k, ok := n.Key.(runtime.IntVal)
		if !ok {
			t.Fatalf("expected IntVal key, got %T", n.Key)
		}
		if minKey != nil && k.V <= *minKey {
			t.Fatalf("BST violation: key %d <= lower bound %d", k.V, *minKey)
		}
		if maxKey != nil && k.V >= *maxKey {
			t.Fatalf("BST violation: key %d >= upper bound %d", k.V, *maxKey)
		}
		lh, lc := walk(n.Left, minKey, &k.V)
		rh, rc := walk(n.Right, &k.V, maxKey)
		wantH := 1 + maxHeight(lh, rh)
		if n.Height != wantH {
			t.Fatalf("height mismatch at key %d: stored=%d want=%d", k.V, n.Height, wantH)
		}
		bf := lh - rh
		if bf < -1 || bf > 1 {
			t.Fatalf("AVL balance violation at key %d: bf=%d (lh=%d rh=%d)", k.V, bf, lh, rh)
		}
		return wantH, 1 + lc + rc
	}
	h, cnt := walk(root, nil, nil)
	if got := AVLCount(root); got != cnt {
		t.Fatalf("AVLCount mismatch: got %d want %d", got, cnt)
	}
	return h, cnt
}

func TestAVLDoubleRotationsAndPropertyInvariants(t *testing.T) {
	// Exercise nil guards directly.
	if bf := balanceFactor(nil); bf != 0 {
		t.Fatalf("expected balanceFactor(nil) == 0, got %d", bf)
	}
	ReleaseAVLNode(nil)

	t.Run("AllFourRotationsInsertAndDelete", func(t *testing.T) {
		cases := []struct {
			name    string
			inserts []int64
			deletes []int64
		}{
			{"LL_single_right", []int64{30, 20, 10}, nil},
			{"RR_single_left", []int64{10, 20, 30}, nil},
			{"LR_double_rotation", []int64{30, 10, 20}, nil},
			{"RL_double_rotation", []int64{10, 30, 20}, nil},
			{"LR_delete_triggered", []int64{50, 20, 70, 10, 30, 80, 25, 35}, []int64{80, 70}},
			{"RL_delete_triggered", []int64{50, 20, 80, 10, 70, 90, 65, 75}, []int64{10, 20}},
			{"Delete_two_child_root", []int64{20, 10, 30, 5, 15, 25, 35}, []int64{20, 25, 10}},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				var root *AVLNode
				expected := make(map[int64]int64)
				for _, k := range tc.inserts {
					root = AVLInsert(root, runtime.IntVal{V: k}, runtime.IntVal{V: k * 10})
					expected[k] = k * 10
					verifyAVLInvariants(t, root)
				}
				for _, k := range tc.deletes {
					root = AVLDelete(root, runtime.IntVal{V: k})
					delete(expected, k)
					verifyAVLInvariants(t, root)
				}
				if got := AVLCount(root); got != int64(len(expected)) {
					t.Fatalf("count mismatch: got %d want %d", got, len(expected))
				}
				for k, wantV := range expected {
					v, ok := AVLFind(root, runtime.IntVal{V: k})
					if !ok || v.(runtime.IntVal).V != wantV {
						t.Fatalf("AVLFind(%d): got (%v, %v), want (%d, true)", k, v, ok, wantV)
					}
				}
			})
		}
	})

	t.Run("RandomizedPersistenceAndPoolSafety", func(t *testing.T) {
		rng := rand.New(rand.NewSource(42))
		var root *AVLNode
		ref := make(map[int64]int64)

		type snapshot struct {
			tree *AVLNode
			ref  map[int64]int64
		}
		var snapshots []snapshot

		for step := 0; step < 600; step++ {
			k := int64(rng.Intn(80))
			if rng.Intn(3) == 0 && len(ref) > 0 {
				root = AVLDelete(root, runtime.IntVal{V: k})
				delete(ref, k)
			} else {
				v := int64(step*100 + int(k))
				root = AVLInsert(root, runtime.IntVal{V: k}, runtime.IntVal{V: v})
				ref[k] = v
			}
			verifyAVLInvariants(t, root)
			if step%50 == 0 {
				cp := make(map[int64]int64, len(ref))
				for rk, rv := range ref {
					cp[rk] = rv
				}
				snapshots = append(snapshots, snapshot{tree: root, ref: cp})
			}
		}

		// Verify every historical snapshot remained completely intact despite ReleaseAVLNode calls.
		for idx, snap := range snapshots {
			verifyAVLInvariants(t, snap.tree)
			if got := AVLCount(snap.tree); got != int64(len(snap.ref)) {
				t.Fatalf("snapshot %d count corrupted: got %d want %d", idx, got, len(snap.ref))
			}
			for k, wantV := range snap.ref {
				gotV, ok := AVLFind(snap.tree, runtime.IntVal{V: k})
				if !ok || gotV.(runtime.IntVal).V != wantV {
					t.Fatalf("snapshot %d key %d corrupted: got (%v, %v), want (%d, true)", idx, k, gotV, ok, wantV)
				}
			}
		}

		// Verify concurrent persistent branching & reads are race-free.
		var wg sync.WaitGroup
		for g := 0; g < 8; g++ {
			wg.Add(1)
			go func(id int) {
				defer wg.Done()
				local := root
				for i := 0; i < 60; i++ {
					key := int64(id*1000 + (i*37)%50)
					local = AVLInsert(local, runtime.IntVal{V: key}, runtime.IntVal{V: key})
					if i%3 == 0 {
						local = AVLDelete(local, runtime.IntVal{V: key - 1})
					}
					_, _ = AVLFind(root, runtime.IntVal{V: int64(i % 80)})
				}
				if AVLCount(local) == 0 {
					t.Errorf("goroutine %d produced unexpected empty tree", id)
				}
			}(g)
		}
		wg.Wait()
	})

	t.Run("MapAndSetNegativeErrorPaths", func(t *testing.T) {
		errCases := []struct {
			name    string
			src     string
			wantErr string
		}{
			{"Map.find_missing", `Map.find "missing" Map.empty`, "not found"},
			{"Map.findKey_missing", `Map.findKey (fn _ v -> v > 100) (Map.ofList [("a", 1)])`, "no matching key"},
			{"Set.minElement_empty", `Set.minElement Set.empty`, "empty"},
			{"Set.maxElement_empty", `Set.maxElement Set.empty`, "empty"},
		}
		for _, tc := range errCases {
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
				if val, err := vm.Run(); err == nil {
					t.Fatalf("expected runtime error containing %q, got value %v", tc.wantErr, val)
				} else if !strings.Contains(strings.ToLower(err.Error()), tc.wantErr) {
					t.Fatalf("expected error containing %q, got %q", tc.wantErr, err.Error())
				}
			})
		}
	})
}

func BenchmarkDictInsertLookup(b *testing.B) {
	const n = 500
	keys := make([]runtime.Value, n)
	for i := 0; i < n; i++ {
		keys[i] = runtime.IntVal{V: int64(i)}
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		d := runtime.NewDictVal(n)
		for j := 0; j < n; j++ {
			d.Set(keys[j], keys[j])
		}
		for j := 0; j < n; j++ {
			_, _ = d.Get(keys[j])
		}
	}
}

func BenchmarkAVLMapInsertLookup(b *testing.B) {
	const n = 500
	keys := make([]runtime.Value, n)
	for i := 0; i < n; i++ {
		keys[i] = runtime.IntVal{V: int64(i)}
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		var root *AVLNode
		for j := 0; j < n; j++ {
			root = AVLInsert(root, keys[j], keys[j])
		}
		for j := 0; j < n; j++ {
			_, _ = AVLFind(root, keys[j])
		}
	}
}

func BenchmarkStringBuilderConcat(b *testing.B) {
	const n = 200
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		sb := runtime.NewStringBuilderVal(0)
		for j := 0; j < n; j++ {
			sb.Append("item-payload;")
		}
		_ = sb.ToString()
	}
}

func BenchmarkImmutableStringConcat(b *testing.B) {
	const n = 200
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		acc := ""
		for j := 0; j < n; j++ {
			acc += "item-payload;"
		}
		_ = acc
	}
}

func TestMapAndSetAllCombinatorsAndCallbackErrors(t *testing.T) {
	t.Parallel()
	src := `
let m = Map.ofList [("a", 1); ("b", 2); ("c", 3); ("d", 4)]
let m2 = Map.remove "b" m
let tf1 = Map.tryFind "a" m2 |> Option.defaultValue 0
let tf2 = Map.tryFind "b" m2 |> Option.defaultValue 99
let hasC = Map.containsKey "c" m2
let cnt = Map.count m2
let ks = Map.keys m2
let vs = Map.values m2
let tl = Map.toList m2
let mapped = Map.map (fn _ v -> v * 10) m2
let filt = Map.filter (fn _ v -> v > 1) m2
let folded = Map.fold (fn acc _ v -> acc + v) 0 m2
let ex = Map.exists (fn _ v -> v == 4) m2
let fa = Map.forall (fn _ v -> v > 0) m2
let fk = Map.findKey (fn _ v -> v == 3) m2
let tfk = Map.tryFindKey (fn _ v -> v == 4) m2 |> Option.defaultValue ""
let mp = Map.partition (fn _ v -> v % 2 == 0) m2

let s1 = Set.ofList [1; 2; 3; 4]
let s2 = Set.remove 2 s1
let s3 = Set.ofList [3; 4; 5]
let su = Set.union s2 s3
let si = Set.intersect s2 s3
let sd = Set.diff s2 s3
let sub = Set.isSubset si s2
let sup = Set.isSuperset s2 si
let sm = Set.map (fn x -> x * 2) s2
let sf = Set.filter (fn x -> x > 2) s2
let sfold = Set.fold (fn a b -> a + b) 0 s2
let sex = Set.exists (fn x -> x == 4) s2
let sfa = Set.forall (fn x -> x > 0) s2
let sp = Set.partition (fn x -> x > 2) s2
let smin = Set.minElement s2
let smax = Set.maxElement s2
let sl = Set.toList su

let okAll = hasC && ex && fa && sub && sup && sex && sfa && fk == "c" && tfk == "d"
let total = tf1 + tf2 + cnt + List.length ks + List.length vs + List.length tl + Map.count mapped + Map.count filt + folded + Map.count (fst mp) + Set.count su + Set.count si + Set.count sd + Set.count sm + Set.count sf + sfold + Set.count (fst sp) + smin + smax + List.length sl
(okAll, total)
`
	res := runWithAllStdlib(t, src)
	tup, ok := res.(runtime.TupleVal)
	if !ok || tup.Elems[0] != (runtime.BoolVal{V: true}) {
		t.Fatalf("unexpected Map/Set result: %v", res)
	}

	// Callback error propagation across Map and Set combinators
	errCases := []string{
		`Map.map (fn _ _ -> failwith "e") (Map.ofList [("a", 1)])`,
		`Map.filter (fn _ _ -> failwith "e") (Map.ofList [("a", 1)])`,
		`Map.fold (fn _ _ _ -> failwith "e") 0 (Map.ofList [("a", 1)])`,
		`Map.exists (fn _ _ -> failwith "e") (Map.ofList [("a", 1)])`,
		`Map.forall (fn _ _ -> failwith "e") (Map.ofList [("a", 1)])`,
		`Map.partition (fn _ _ -> failwith "e") (Map.ofList [("a", 1)])`,
		`Map.findKey (fn _ _ -> failwith "e") (Map.ofList [("a", 1)])`,
		`Map.tryFindKey (fn _ _ -> failwith "e") (Map.ofList [("a", 1)])`,
		`Set.map (fn _ -> failwith "e") (Set.ofList [1])`,
		`Set.filter (fn _ -> failwith "e") (Set.ofList [1])`,
		`Set.fold (fn _ _ -> failwith "e") 0 (Set.ofList [1])`,
		`Set.exists (fn _ -> failwith "e") (Set.ofList [1])`,
		`Set.forall (fn _ -> failwith "e") (Set.ofList [1])`,
		`Set.partition (fn _ -> failwith "e") (Set.ofList [1])`,
	}
	for _, es := range errCases {
		p, root, err := parser.ParseSource([]byte(es), nil)
		if err != nil {
			t.Fatalf("parse %q failed: %v", es, err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer %q failed: %v", es, err)
		}
		prog := ir.Lower(p.Arena, chk.Types, root)
		vm := runtime.NewVM(prog)
		RegisterAll(vm)
		if _, err := vm.Run(); err == nil {
			t.Fatalf("expected callback error for %q", es)
		}
	}
}

func TestM5F04AVLSortedConstructionAndSetAlgebra(t *testing.T) {
	// Verify O(N) sorted builders maintain strict AVL invariants and minimal height for sizes 0..129.
	for n := 0; n <= 129; n++ {
		nodes := make([]*AVLNode, n)
		keys := make([]runtime.Value, n)
		for i := 0; i < n; i++ {
			k := runtime.IntVal{V: int64(i * 2)}
			keys[i] = k
			nodes[i] = &AVLNode{Key: k, Val: runtime.IntVal{V: int64(i * 10)}}
		}
		tNodes := avlBuildFromSortedNodes(nodes)
		h1, c1 := verifyAVLInvariants(t, tNodes)
		if c1 != int64(n) {
			t.Fatalf("avlBuildFromSortedNodes(%d): count=%d", n, c1)
		}
		tKeys := avlBuildFromSortedKeys(keys)
		h2, c2 := verifyAVLInvariants(t, tKeys)
		if c2 != int64(n) || h1 != h2 {
			t.Fatalf("avlBuildFromSortedKeys(%d): count=%d h1=%d h2=%d", n, c2, h1, h2)
		}
		if n > 0 {
			maxMinimalH := int8(1)
			for x := n; x > 1; x >>= 1 {
				maxMinimalH++
			}
			if h1 > maxMinimalH {
				t.Fatalf("non-minimal height for n=%d: got %d want <= %d", n, h1, maxMinimalH)
			}
		}
	}

	buildSet := func(vals []int64) *AVLNode {
		var r *AVLNode
		for _, x := range vals {
			r = AVLInsert(r, runtime.IntVal{V: x}, runtime.Unit)
		}
		return r
	}
	toInts := func(r *AVLNode) []int64 {
		var ns []*AVLNode
		AVLInOrder(r, &ns)
		out := make([]int64, len(ns))
		for i, n := range ns {
			out[i] = n.Key.(runtime.IntVal).V
		}
		return out
	}
	equalInts := func(a, b []int64) bool {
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

	// Build balanced and heavily skewed sets to exercise both two-pointer merge and skewed paths.
	bigVals := make([]int64, 400)
	for i := range bigVals {
		bigVals[i] = int64(i * 2) // 0, 2, 4, ..., 798
	}
	bigSet := buildSet(bigVals)
	midVals := make([]int64, 300)
	for i := range midVals {
		midVals[i] = int64(i*2 + 200) // 200, 202, ..., 798 (overlap 200..798)
	}
	midVals = append(midVals, 801, 803, 805)
	midSet := buildSet(midVals)
	tinySet := buildSet([]int64{4, 100, 999})
	disjointTiny := buildSet([]int64{1, 3, 5})

	pairs := []struct {
		name string
		a, b *AVLNode
	}{
		{"nil_nil", nil, nil},
		{"nil_tiny", nil, tinySet},
		{"tiny_nil", tinySet, nil},
		{"same_ptr", bigSet, bigSet},
		{"comparable_overlap", bigSet, midSet},
		{"skewed_big_tiny", bigSet, tinySet},
		{"skewed_tiny_big", tinySet, bigSet},
		{"skewed_disjoint", bigSet, disjointTiny},
		{"skewed_disjoint_rev", disjointTiny, bigSet},
	}

	for _, tc := range pairs {
		t.Run(tc.name, func(t *testing.T) {
			origA := toInts(tc.a)
			origB := toInts(tc.b)
			setA := make(map[int64]bool, len(origA))
			for _, x := range origA {
				setA[x] = true
			}
			setB := make(map[int64]bool, len(origB))
			for _, x := range origB {
				setB[x] = true
			}

			u := avlSetUnion(tc.a, tc.b)
			verifyAVLInvariants(t, u)
			uMap := make(map[int64]bool)
			for _, x := range toInts(u) {
				uMap[x] = true
			}
			for x := range setA {
				if !uMap[x] {
					t.Fatalf("union missing %d from A", x)
				}
			}
			for x := range setB {
				if !uMap[x] {
					t.Fatalf("union missing %d from B", x)
				}
			}
			if len(uMap) != int(AVLCount(u)) {
				t.Fatalf("union count mismatch")
			}

			inter := avlSetIntersect(tc.a, tc.b)
			verifyAVLInvariants(t, inter)
			interInts := toInts(inter)
			wantInterCount := 0
			for x := range setA {
				if setB[x] {
					wantInterCount++
				}
			}
			if len(interInts) != wantInterCount {
				t.Fatalf("intersect count mismatch: got %d want %d", len(interInts), wantInterCount)
			}
			for _, x := range interInts {
				if !setA[x] || !setB[x] {
					t.Fatalf("intersect unexpected element %d", x)
				}
			}

			diff := avlSetDiff(tc.a, tc.b)
			verifyAVLInvariants(t, diff)
			diffInts := toInts(diff)
			wantDiffCount := 0
			for x := range setA {
				if !setB[x] {
					wantDiffCount++
				}
			}
			if len(diffInts) != wantDiffCount {
				t.Fatalf("diff count mismatch: got %d want %d", len(diffInts), wantDiffCount)
			}
			for _, x := range diffInts {
				if !setA[x] || setB[x] {
					t.Fatalf("diff unexpected element %d", x)
				}
			}

			// Verify isSubset / isSuperset consistency.
			wantSub := true
			for x := range setA {
				if !setB[x] {
					wantSub = false
					break
				}
			}
			if got := avlIsSubset(tc.a, tc.b); got != wantSub {
				t.Fatalf("avlIsSubset: got %v want %v", got, wantSub)
			}

			// Verify persistent inputs are untouched.
			if !equalInts(toInts(tc.a), origA) || !equalInts(toInts(tc.b), origB) {
				t.Fatalf("input sets mutated")
			}
		})
	}

	// Verify AVLDelete on a missing key returns the exact same pointer with zero allocations.
	var missingKey runtime.Value = runtime.IntVal{V: 777}
	gotDel := AVLDelete(bigSet, missingKey)
	if gotDel != bigSet {
		t.Fatalf("expected AVLDelete of missing key to return original root pointer")
	}
	allocs := testing.AllocsPerRun(100, func() {
		_ = AVLDelete(bigSet, missingKey)
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs on missing-key AVLDelete, got %v", allocs)
	}
}

func TestM5F04ShortCircuitAndEvaluationOrder(t *testing.T) {
	t.Parallel()
	src := `
let rec buildMap n acc =
    if n < 0 then acc
    else buildMap (n - 1) (Map.add n (n * 10) acc)

let rec buildSet n acc =
    if n < 0 then acc
    else buildSet (n - 1) (Set.add n acc)

let m = buildMap 199 Map.empty
let s = buildSet 199 Set.empty

let mutable c1 = 0
let r1 = Map.exists (fn k _ ->
    c1 <- c1 + 1
    k == 0) m

let mutable c2 = 0
let r2 = Map.forall (fn k _ ->
    c2 <- c2 + 1
    k > 0) m

let mutable c3 = 0
let r3 = Map.findKey (fn k _ ->
    c3 <- c3 + 1
    k == 2) m

let mutable c4 = 0
let r4 =
    match Map.tryFindKey (fn k _ ->
        c4 <- c4 + 1
        k == 3) m with
    | Some k -> k
    | None -> -1

let mutable c5 = 0
let r5 = Set.exists (fn x ->
    c5 <- c5 + 1
    x == 0) s

let mutable c6 = 0
let r6 = Set.forall (fn x ->
    c6 <- c6 + 1
    x > 0) s

// Verify strict ascending order in Map.map and Set.map (both monotonic and non-monotonic)
let mSmall = Map.ofList [(3, 30); (1, 10); (2, 20)]
let orderBuf = StringBuilder.create ()
let mMapped = Map.map (fn k v ->
    StringBuilder.append orderBuf ($"{k},")
    v + 1) mSmall
let orderStr = StringBuilder.toString orderBuf

let sSmall = Set.ofList [1; 2; 3; 4; 5; 6]
let sMono = Set.map (fn x -> x * 2) sSmall
let sDup = Set.map (fn x -> x / 2) sSmall
let sRev = Set.map (fn x -> 0 - x) sSmall

// Edge cases: filter none/all, partition all-yes/all-no/empty
let mfNone = Map.filter (fn _ _ -> false) mSmall
let mfAll = Map.filter (fn _ _ -> true) mSmall
let mpEmpty = Map.partition (fn _ _ -> true) Map.empty
let mpAllYes = Map.partition (fn _ _ -> true) mSmall
let mpAllNo = Map.partition (fn _ _ -> false) mSmall

let sfNone = Set.filter (fn _ -> false) sSmall
let sfAll = Set.filter (fn _ -> true) sSmall
let spEmpty = Set.partition (fn _ -> true) Set.empty
let spAllYes = Set.partition (fn _ -> true) sSmall
let spAllNo = Set.partition (fn _ -> false) sSmall

let ok =
    r1 && (not r2) && r3 == 2 && r4 == 3 && r5 && (not r6)
    && c1 == 1 && c2 == 1 && c3 == 3 && c4 == 4 && c5 == 1 && c6 == 1
    && orderStr == "1,2,3,"
    && Map.find 2 mMapped == 21
    && Set.count sMono == 6 && Set.minElement sMono == 2 && Set.maxElement sMono == 12
    && Set.count sDup == 4 && Set.minElement sDup == 0 && Set.maxElement sDup == 3
    && Set.count sRev == 6 && Set.minElement sRev == -6 && Set.maxElement sRev == -1
    && Map.isEmpty mfNone && Map.count mfAll == 3
    && Map.isEmpty (fst mpEmpty) && Map.isEmpty (snd mpEmpty)
    && Map.count (fst mpAllYes) == 3 && Map.isEmpty (snd mpAllYes)
    && Map.isEmpty (fst mpAllNo) && Map.count (snd mpAllNo) == 3
    && Set.isEmpty sfNone && Set.count sfAll == 6
    && Set.isEmpty (fst spEmpty) && Set.isEmpty (snd spEmpty)
    && Set.count (fst spAllYes) == 6 && Set.isEmpty (snd spAllYes)
    && Set.isEmpty (fst spAllNo) && Set.count (snd spAllNo) == 6
    && List.length (Map.keys mSmall) == 3
    && List.length (Map.values mSmall) == 3
    && List.length (Map.toList mSmall) == 3
    && List.length (Set.toList sSmall) == 6
ok
`
	res := runWithAllStdlib(t, src)
	if bv, ok := res.(runtime.BoolVal); !ok || !bv.V {
		t.Fatalf("expected true from M5-F04 short-circuit/order/edge-case test, got %v", res)
	}
}

func BenchmarkM5F04AVLBuildFromSorted(b *testing.B) {
	const n = 500
	nodes := make([]*AVLNode, n)
	for i := 0; i < n; i++ {
		k := runtime.IntVal{V: int64(i)}
		nodes[i] = &AVLNode{Key: k, Val: k}
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = avlBuildFromSortedNodes(nodes)
	}
}

func BenchmarkM5F04SetUnion(b *testing.B) {
	const n = 500
	var s1, s2 *AVLNode
	for i := 0; i < n; i++ {
		s1 = AVLInsert(s1, runtime.IntVal{V: int64(i * 2)}, runtime.Unit)
		s2 = AVLInsert(s2, runtime.IntVal{V: int64(i*2 + 1)}, runtime.Unit)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = avlSetUnion(s1, s2)
	}
}

func BenchmarkM5F04SetIntersect(b *testing.B) {
	const n = 500
	var s1, s2 *AVLNode
	for i := 0; i < n; i++ {
		s1 = AVLInsert(s1, runtime.IntVal{V: int64(i)}, runtime.Unit)
		s2 = AVLInsert(s2, runtime.IntVal{V: int64(i + n/2)}, runtime.Unit)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = avlSetIntersect(s1, s2)
	}
}

func BenchmarkM5F04SetDiff(b *testing.B) {
	const n = 500
	var s1, s2 *AVLNode
	for i := 0; i < n; i++ {
		s1 = AVLInsert(s1, runtime.IntVal{V: int64(i)}, runtime.Unit)
		s2 = AVLInsert(s2, runtime.IntVal{V: int64(i * 2)}, runtime.Unit)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = avlSetDiff(s1, s2)
	}
}

func BenchmarkM5F04SetIsSubsetEarlyExit(b *testing.B) {
	const n = 1000
	var s1, s2 *AVLNode
	for i := 0; i < n; i++ {
		s1 = AVLInsert(s1, runtime.IntVal{V: int64(i)}, runtime.Unit)
		s2 = AVLInsert(s2, runtime.IntVal{V: int64(i + 10000)}, runtime.Unit)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = avlIsSubset(s1, s2)
	}
}

func BenchmarkM5F04MapKeysToList(b *testing.B) {
	const n = 500
	var m *AVLNode
	for i := 0; i < n; i++ {
		k := runtime.IntVal{V: int64(i)}
		m = AVLInsert(m, k, k)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = avlKeysToList(m, runtime.EmptyList)
	}
}
