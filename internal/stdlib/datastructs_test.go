package stdlib

import (
	"testing"
)

func TestW5F05DataStructsEdgeCases(t *testing.T) {
	// Bytes validation, slicing, hex/base64 error paths, structural equality & ordering, Dict key
	res, err := evalStdlibProgram(t, `
let b1 = Bytes.ofString "hello"
let b2 = Bytes.ofString "world"
let eq = b1 == Bytes.ofString "hello"
let lt = b1 < b2
let badByte = match Bytes.ofList [0; 256] with | Ok _ -> "ok" | Error _ -> "oor"
let badNeg = match Bytes.ofList [-1] with | Ok _ -> "ok" | Error _ -> "neg"
let badHex = match Bytes.fromHex "zz" with | Ok _ -> "ok" | Error _ -> "badhex"
let badB64 = match Bytes.fromBase64 "!!!" with | Ok _ -> "ok" | Error _ -> "badb64"
let d = Dict.create 4
let _ = Dict.set d b1 42
let found = match Dict.tryFind d (Bytes.ofString "hello") with | Some v -> v | None -> 0
let outGet = match Bytes.get 99 b1 with | None -> true | Some _ -> false
let negGet = match Bytes.get (-1) b1 with | None -> true | Some _ -> false
$"{eq}|{lt}|{badByte}|{badNeg}|{badHex}|{badB64}|{found}|{outGet}|{negGet}"
`)
	if err != nil {
		t.Fatalf("bytes edge cases failed: %v", err)
	}
	if res.String() != "true|true|oor|neg|badhex|badb64|42|true|true" {
		t.Fatalf("unexpected bytes result: %q", res.String())
	}

	// Persistent Deque alternating front/back pops and persistence across forks
	res2, err := evalStdlibProgram(t, `
let d0: Deque<int> = Deque.empty
let emptyPop = match Deque.popFront d0 with | None -> true | Some _ -> false
let emptyPopB = match Deque.popBack d0 with | None -> true | Some _ -> false
let d1 = Deque.ofList [1; 2; 3; 4; 5]
let d2 = Deque.pushFront 0 d1
let d3 = Deque.pushBack 6 d1
let (f1, d4) = match Deque.popFront d2 with | Some p -> p | None -> (-1, d0)
let (b1, d5) = match Deque.popBack d3 with | Some p -> p | None -> (-1, d0)
let rev = Deque.toList (Deque.rev d1)
$"{emptyPop}|{emptyPopB}|{Deque.toList d1}|{f1}:{Deque.toList d4}|{b1}:{Deque.toList d5}|{rev}"
`)
	if err != nil {
		t.Fatalf("deque edge cases failed: %v", err)
	}
	want2 := "true|true|[1; 2; 3; 4; 5]|0:[1; 2; 3; 4; 5]|6:[1; 2; 3; 4; 5]|[5; 4; 3; 2; 1]"
	if res2.String() != want2 {
		t.Fatalf("unexpected deque result:\nwant: %q\ngot:  %q", want2, res2.String())
	}

	// Persistent PriorityQueue with tuples (priority, label), merge, and persistence
	res3, err := evalStdlibProgram(t, `
let q0: PriorityQueue<(int * string)> = PriorityQueue.empty
let q1 = PriorityQueue.ofList [(3, "c"); (1, "a"); (2, "b")]
let q2 = PriorityQueue.ofList [(0, "z"); (4, "d")]
let merged = PriorityQueue.merge q1 q2
let (top1, rest1) = match PriorityQueue.pop merged with | Some p -> p | None -> ((-1, ""), q0)
let peekOrig = match PriorityQueue.peek q1 with | Some p -> p | None -> (-1, "")
$"{PriorityQueue.isEmpty q0}|{PriorityQueue.length merged}|{top1}|{peekOrig}|{PriorityQueue.toList rest1}"
`)
	if err != nil {
		t.Fatalf("pq edge cases failed: %v", err)
	}
	want3 := "true|5|(0, z)|(1, a)|[(1, a); (2, b); (3, c); (4, d)]"
	if res3.String() != want3 {
		t.Fatalf("unexpected pq result:\nwant: %q\ngot:  %q", want3, res3.String())
	}
}
