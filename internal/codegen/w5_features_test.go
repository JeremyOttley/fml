package codegen

import (
	"strings"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/types"
)

func runW5ThreeWayParity(t *testing.T, cases []parityCorpusCase) {
	t.Helper()
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse failed: %v", err)
			}
			chk := types.NewChecker(p.Arena, types.NewTypeArena(64, p.Arena.Strings))
			if !tc.skipTypecheck {
				if _, err := chk.Infer(root); err != nil {
					t.Fatalf("typecheck failed: %v", err)
				}
			}
			prog := ir.Lower(p.Arena, chk.Types, root)
			ir.Optimize(prog)
			ir.ConvertClosures(prog)

			treeOut, treeErr := runVMWithOptions(t, prog, false, tc.maxSteps, tc.timeout)
			bcOut, bcErr := runVMWithOptions(t, prog, true, tc.maxSteps, tc.timeout)
			aotOut, aotStderr, aotErr := runAOTCase(t, tc)

			if tc.wantErr {
				if treeErr == nil || bcErr == nil || aotErr == nil {
					t.Fatalf("expected error across all 3 engines; got tree=%v bc=%v aot=%v", treeErr, bcErr, aotErr)
				}
				if tc.wantErrContains != "" {
					if !strings.Contains(treeErr.Error(), tc.wantErrContains) ||
						!strings.Contains(bcErr.Error(), tc.wantErrContains) ||
						!strings.Contains(aotStderr, tc.wantErrContains) {
						t.Fatalf("expected error containing %q; got tree=%q bc=%q aotStderr=%q",
							tc.wantErrContains, treeErr.Error(), bcErr.Error(), aotStderr)
					}
				}
				return
			}

			if treeErr != nil || bcErr != nil || aotErr != nil {
				t.Fatalf("unexpected error: tree=%v bc=%v aot=%v (stderr=%q)", treeErr, bcErr, aotErr, aotStderr)
			}
			gotTree := strings.TrimSpace(treeOut)
			gotBC := strings.TrimSpace(bcOut)
			gotAOT := strings.TrimSpace(aotOut)
			if gotTree != tc.wantOut || gotBC != tc.wantOut || gotAOT != tc.wantOut {
				t.Fatalf("3-way parity mismatch:\nwant: %q\ntree: %q\nbc:   %q\naot:  %q",
					tc.wantOut, gotTree, gotBC, gotAOT)
			}
		})
	}
}

func TestW5F01RecordPunningAndStepRanges(t *testing.T) {
	cases := []parityCorpusCase{
		{
			name: "w5_f01_record_punning_lit_update_and_pattern",
			src: `type Point = { x: int; y: int }
let x = 10
let y = 20
let p1 = { x; y }
let p2 =
    let x = 99
    { p1 with x }
let { x = a; y = b } = p2
let sumPt { x; y } = x + y
let destructuredSum =
    let { x; y } = p1
    x + y
let matched = match p2 with
    | { x; y } -> x * 100 + y
printfn $"{p1.x},{p1.y},{a},{b},{destructuredSum},{sumPt p2},{matched}"`,
			wantOut: "10,20,99,20,30,119,9920",
		},
		{
			name: "w5_f01_record_punning_single_and_multiline",
			src: `type Box = { v: int }
let v = 42
let b = { v }
type Pair = { first: int; second: int }
let first = 3
let second = 7
let pr = {
    first
    second
}
let { v } = b
printfn $"{v},{pr.first},{pr.second}"`,
			wantOut: "42,3,7",
		},
		{
			name: "w5_f01_step_ranges_list_array_seq_for",
			src: `let l1 = [1 .. 5]
let l2 = [1 .. 2 .. 10]
let l3 = [10 .. -3 .. 1]
let l4 = [5 .. 2 .. 1]
let a1 = [| 1 .. 4 |]
let a2 = [| 0 .. 5 .. 15 |]
let a3 = [| 10 .. -4 .. 0 |]
let s1 = seq { 2 .. 2 .. 8 } |> Seq.toList
let mutable acc = 0
for i in 1 .. 3 .. 10 do
    acc <- acc + i
printfn $"{l1}|{l2}|{l3}|{l4}|{a1}|{a2}|{a3}|{s1}|{acc}"`,
			wantOut: "[1; 2; 3; 4; 5]|[1; 3; 5; 7; 9]|[10; 7; 4; 1]|[]|[|1; 2; 3; 4|]|[|0; 5; 10; 15|]|[|10; 6; 2|]|[2; 4; 6; 8]|22",
		},
		{
			name:            "w5_f01_step_range_zero_error",
			src:             `let bad = [1 .. 0 .. 5]`,
			wantErr:         true,
			wantErrContains: "range step cannot be 0",
		},
	}
	runW5ThreeWayParity(t, cases)
}

func TestW5F02CollectionAndStringSlicing(t *testing.T) {
	cases := []parityCorpusCase{
		{
			name: "w5_f02_slice_string_ascii_and_utf8",
			src: `let s = "abcdef"
let u = "αβγδε"
let a = s.[1..3]
let b = s.[2..]
let c = s.[..2]
let d = s.[..]
let e = s.[4..2]
let f = s.[-5..1]
let g = s.[4..99]
let h = u.[1..3]
let i = String.slice 1 3 s
printfn $"{a}|{b}|{c}|{d}|{e}|{f}|{g}|{h}|{i}"`,
			wantOut: "bcd|cdef|abc|abcdef||ab|ef|βγδ|bcd",
		},
		{
			name: "w5_f02_slice_array_and_list_and_placeholder",
			src: `let arr = [| 10; 20; 30; 40; 50 |]
let subArr = arr.[1..3]
let _ = Array.set subArr 0 999
let xs = [1; 2; 3; 4; 5]
let ys = xs.[1..3]
let head2 = xs.[..1]
let tail2 = xs.[3..]
let copyAll = xs.[..]
let empty = xs.[10..20]
let words = ["hello"; "world"; "fml"]
let prefixes = words |> List.map _.[0..1]
let viaMod = (List.slice 2 4 xs, Array.slice 2 4 arr)
printfn $"{arr.[1..1]}|{subArr}|{ys}|{head2}|{tail2}|{copyAll}|{empty}|{prefixes}|{viaMod}"`,
			wantOut: "[|20|]|[|999; 30; 40|]|[2; 3; 4]|[1; 2]|[4; 5]|[1; 2; 3; 4; 5]|[]|[he; wo; fm]|([3; 4; 5], [|30; 40; 50|])",
		},
		{
			name: "w5_f02_slice_polymorphic_and_chained",
			src: `let mid xs = xs.[1..3]
let s = mid "012345"
let l = mid [0; 1; 2; 3; 4; 5]
let a = mid [| 0; 1; 2; 3; 4; 5 |]
let ch = "abcdef".[1..4].[1..2]
printfn $"{s}|{l}|{a}|{ch}"`,
			wantOut: "123|[1; 2; 3]|[|1; 2; 3|]|cd",
		},
	}
	runW5ThreeWayParity(t, cases)

	// Compile-time type error on slicing non-sliceable type.
	t.Run("w5_f02_slice_int_type_error", func(t *testing.T) {
		p, root, err := parser.ParseSource([]byte(`let bad = (42).[0..1]`), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, types.NewTypeArena(64, p.Arena.Strings))
		if _, err := chk.Infer(root); err == nil {
			t.Fatalf("expected type error when slicing int")
		} else if !strings.Contains(err.Error(), "cannot slice") {
			t.Fatalf("expected 'cannot slice' error, got: %v", err)
		}
	})
}

func TestW5F03LazyExpressionsAndModule(t *testing.T) {
	cases := []parityCorpusCase{
		{
			name: "w5_f03_lazy_memoization_and_combinators",
			src: `let calls = [| 0 |]
let x: int lazy = lazy
    let _ = Array.set calls 0 (Array.get calls 0 + 1)
    21 * 2
let before = Lazy.isValueCreated x
let v1 = Lazy.force x
let v2 = Lazy.value x
let after = Lazy.isValueCreated x
let mapped: Lazy<int> = x |> Lazy.map (fn n -> n + 8)
let mappedBefore = Lazy.isValueCreated mapped
let mappedVal = Lazy.force mapped
let bound = Lazy.ofValue 10 |> Lazy.bind (fn n -> lazy (n * 3))
let pipeVal = lazy 5 + 7 |> Lazy.force
printfn $"{before},{v1},{v2},{after},{Array.get calls 0},{mappedBefore},{mappedVal},{Lazy.force bound},{pipeVal}"`,
			wantOut: "false,42,42,true,1,false,50,30,12",
		},
		{
			name: "w5_f03_lazy_concurrent_single_eval",
			src: `let d = Dict.create 4
let shared = lazy
    let _ = Time.sleepMs 5
    let prev = match Dict.tryFind d "n" with | Some v -> v | None -> 0
    let _ = Dict.set d "n" (prev + 1)
    123
let workers = [
    async { return Lazy.force shared };
    async { return Lazy.force shared };
    async { return Lazy.force shared };
    async { return Lazy.force shared }
]
let results = Async.RunSynchronously (Async.Parallel workers)
let evalCount = match Dict.tryFind d "n" with | Some v -> v | None -> 0
printfn $"{results}|{evalCount}|{Lazy.isValueCreated shared}"`,
			wantOut: "[123; 123; 123; 123]|1|true",
		},
		{
			name: "w5_f03_lazy_exception_not_memoized",
			src: `let attempt = [| 0 |]
let flaky = lazy
    let n = Array.get attempt 0 + 1
    let _ = Array.set attempt 0 n
    if n == 1 then failwith "boom" else 99
let r1 = try Lazy.force flaky with _ -> -1
let created1 = Lazy.isValueCreated flaky
let r2 = Lazy.force flaky
let created2 = Lazy.isValueCreated flaky
printfn $"{r1},{created1},{r2},{created2},{Array.get attempt 0}"`,
			wantOut: "-1,false,99,true,2",
		},
		{
			name: "w5_f03_lazy_cycle_detection",
			src: `let holder = Dict.create 4
let cyc = lazy
    match Dict.tryFind holder "self" with
    | Some l -> Lazy.force l
    | None -> 0
let _ = Dict.set holder "self" cyc
let _ = Lazy.force cyc`,
			wantErr:         true,
			wantErrContains: "recursive lazy evaluation cycle",
		},
	}
	runW5ThreeWayParity(t, cases)
}

func TestW5F04SystemsStdlib(t *testing.T) {
	cases := []parityCorpusCase{
		{
			name: "w5_f04_path_and_url",
			src: `let p = Path.joinList ["a"; "b"; ".."; "c.tar.gz"]
let dir = Path.dir p
let base = Path.base p
let ext = Path.ext p
let (stem, spExt) = Path.splitExt "dir/file.fml"
let matched = match Path.isMatch "*.fml" "main.fml" with | Ok b -> b | Error _ -> false
let badPat = match Path.isMatch "[" "x" with | Ok _ -> "ok" | Error _ -> "err"
let rel = match Path.rel "/a/b" "/a/b/c/d.txt" with | Ok r -> r | Error _ -> ""
let parsed = match Url.parse "https://example.com:8080/v1/items?b=2&a=1#top" with
    | Ok u -> $"{u.scheme}|{u.host}|{u.path}|{u.rawQuery}|{u.fragment}"
    | Error e -> e
let enc = Url.encode "hello world&x=1"
let dec = match Url.decode enc with | Ok s -> s | Error e -> e
let q = match Url.parseQuery "b=2&a=1" with | Ok xs -> Url.buildQuery xs | Error e -> e
let joined = match Url.joinPath "https://api.example.com/v1" ["users"; "42"] with | Ok s -> s | Error e -> e
printfn $"{p}|{dir}|{base}|{ext}|{stem}:{spExt}|{matched}|{badPat}|{rel}|{parsed}|{dec}|{q}|{joined}"`,
			wantOut: "a/c.tar.gz|a|c.tar.gz|.gz|dir/file:.fml|true|err|c/d.txt|https|example.com:8080|/v1/items|b=2&a=1|top|hello world&x=1|a=1&b=2|https://api.example.com/v1/users/42",
		},
		{
			name: "w5_f04_process_run_and_exit_code",
			src: `let okRes = match Process.run "sh" ["-c"; "printf hi-out; printf hi-err >&2"] with
    | Ok r -> $"{r.exitCode}:{r.stdout}:{r.stderr}"
    | Error e -> $"ERR:{e}"
let failRes = match Process.run "sh" ["-c"; "exit 7"] with
    | Ok r -> $"{r.exitCode}"
    | Error e -> $"ERR:{e}"
let missing = match Process.run "__fml_nonexistent_cmd_xyz__" [] with
    | Ok _ -> "ok"
    | Error _ -> "missing"
let foundSh = match Process.lookPath "sh" with | Some _ -> true | None -> false
let pidOk = Process.pid () > 0
printfn $"{okRes}|{failRes}|{missing}|{foundSh}|{pidOk}"`,
			wantOut: "0:hi-out:hi-err|7|missing|true|true",
		},
		{
			name: "w5_f04_rand_deterministic_and_bounds",
			src: `let a1 = Rand.seededIntList 42 5 10 20
let a2 = Rand.seededIntList 42 5 10 20
let s1 = Rand.seededShuffle 99 [1; 2; 3; 4; 5]
let s2 = Rand.seededShuffle 99 [1; 2; 3; 4; 5]
let f1 = Rand.seededFloatList 7 3
let f2 = Rand.seededFloatList 7 3
let inRange = List.forall (fn x -> x >= 10 && x < 20) a1
let fInRange = List.forall (fn x -> x >= 0.0 && x < 1.0) f1
let rInt = Rand.int 100
let rRange = Rand.intRange 50 60
let cEmpty = match Rand.choice [] with | None -> true | Some _ -> false
let cOne = match Rand.choice [77] with | Some v -> v | None -> 0
printfn $"{a1 == a2}|{s1 == s2}|{f1 == f2}|{inRange}|{fInRange}|{rInt >= 0 && rInt < 100}|{rRange >= 50 && rRange < 60}|{cEmpty}|{cOne}"`,
			wantOut: "true|true|true|true|true|true|true|true|77",
		},
	}
	runW5ThreeWayParity(t, cases)
}

func TestW5F05DataStructsStdlib(t *testing.T) {
	cases := []parityCorpusCase{
		{
			name: "w5_f05_bytes_operations_and_slice",
			src: `let b1: Bytes = Bytes.ofString "hello"
let b2 = Bytes.ofString " world"
let joined = Bytes.append b1 b2
let cat = Bytes.concat [b1; Bytes.ofString "-"; b2]
let sub = joined.[1..4]
let sub2 = Bytes.slice 6 10 joined
let hx = Bytes.toHex (Bytes.ofString "AB")
let fromHx = match Bytes.fromHex hx with | Ok b -> Bytes.toString b | Error e -> e
let b64 = Bytes.toBase64 b1
let fromB64 = match Bytes.fromBase64 b64 with | Ok b -> Bytes.toString b | Error e -> e
let fromLst = match Bytes.ofList [65; 66; 67] with | Ok b -> Bytes.toList b | Error _ -> []
let g0 = match Bytes.get 0 b1 with | Some v -> v | None -> -1
printfn $"{Bytes.length joined}|{Bytes.isEmpty Bytes.empty}|{Bytes.toString sub}|{Bytes.toString sub2}|{Bytes.toString cat}|{hx}|{fromHx}|{b64}|{fromB64}|{fromLst}|{g0}|{Bytes.equal sub (Bytes.ofString "ello")}"`,
			wantOut: "11|true|ello|world|hello- world|4142|AB|aGVsbG8=|hello|[65; 66; 67]|104|true",
		},
		{
			name: "w5_f05_deque_persistent_ops",
			src: `let d = Deque.empty |> Deque.pushBack 2 |> Deque.pushFront 1 |> Deque.pushBack 3 |> Deque.pushFront 0
let pf = match Deque.peekFront d with | Some v -> v | None -> -1
let pb = match Deque.peekBack d with | Some v -> v | None -> -1
let (h, d2) = match Deque.popFront d with | Some p -> p | None -> (-1, d)
let (t, d3) = match Deque.popBack d2 with | Some p -> p | None -> (-1, d2)
printfn $"{Deque.length d}|{pf}|{pb}|{h}|{t}|{Deque.toList d}|{Deque.toList d3}|{Deque.toList (Deque.rev d)}"`,
			wantOut: "4|0|3|0|3|[0; 1; 2; 3]|[1; 2]|[3; 2; 1; 0]",
		},
		{
			name: "w5_f05_priority_queue_heap_sort_and_merge",
			src: `let pq1 = PriorityQueue.ofList [5; 1; 4; 2; 3]
let pq2 = PriorityQueue.empty |> PriorityQueue.push 9 |> PriorityQueue.push 0
let pq3 = PriorityQueue.merge pq1 pq2
let pk = match PriorityQueue.peek pq3 with | Some v -> v | None -> -1
let (m, rest) = match PriorityQueue.pop pq3 with | Some p -> p | None -> (-1, pq3)
printfn $"{PriorityQueue.length pq3}|{pk}|{m}|{PriorityQueue.toList pq1}|{PriorityQueue.toList rest}"`,
			wantOut: "7|0|0|[1; 2; 3; 4; 5]|[1; 2; 3; 4; 5; 9]",
		},
	}
	runW5ThreeWayParity(t, cases)
}
