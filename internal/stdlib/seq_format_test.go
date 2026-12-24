package stdlib

import (
	"strings"
	"testing"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/types"
)

func TestSeq(t *testing.T) {
	// Evaluate an infinite lazy sequence pipeline: naturals -> filter even -> map square -> take 5 -> sum
	// Even naturals: 0, 2, 4, 6, 8 -> squares: 0, 4, 16, 36, 64 -> sum = 120
	src := `
let naturals = Seq.initInfinite (fn i -> i)
let evens = Seq.filter (fn x -> x % 2 == 0) naturals
let squares = Seq.map (fn x -> x * x) evens
let firstFive = Seq.take 5 squares
Seq.sum firstFive
`
	res := runWithStdlib(t, src)
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 120 {
		t.Fatalf("expected lazy sequence sum 120, got %v", res)
	}
}

func TestSeqExtendedCombinators(t *testing.T) {
	src := `
let base = Seq.initInfinite (fn i -> i + 1)
let window = base |> Seq.skip 2 |> Seq.takeWhile (fn x -> x <= 6)
let extra = Seq.ofList [10; 20]
let combined = Seq.append window (Seq.append Seq.empty extra)
let zipped = Seq.zip combined (Seq.initInfinite (fn i -> i + 1))
let folded =
    zipped
    |> Seq.fold (fn acc pair -> acc + (fst pair) * (snd pair)) 0
let materialized = Seq.toList combined
folded + List.length materialized
`
	// window = [3; 4; 5; 6]
	// combined = [3; 4; 5; 6; 10; 20] (length = 6)
	// zipped with [1; 2; 3; 4; 5; 6]:
	// 3*1 + 4*2 + 5*3 + 6*4 + 10*5 + 20*6 = 3 + 8 + 15 + 24 + 50 + 120 = 220
	// folded + length = 220 + 6 = 226
	res := evalFML(t, src)
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 226 {
		t.Fatalf("expected 226 from extended Seq combinators, got %v", res)
	}
}

func TestFormat(t *testing.T) {
	src := `
let header = Format.text "begin"
let body = Format.cat Format.line (Format.text "let x = 42")
let nested = Format.nest 4 body
let footer = Format.cat Format.line (Format.text "end")
let doc = Format.group (Format.cat (Format.cat header nested) footer)
let wide = Format.pretty 80 doc
let narrow = Format.pretty 10 doc
(wide, narrow)
`
	res := runWithStdlib(t, src)
	tup, ok := res.(runtime.TupleVal)
	if !ok || len(tup.Elems) != 2 {
		t.Fatalf("expected 2-tuple of formatted strings, got %v", res)
	}
	wide := tup.Elems[0].(runtime.StringVal).V
	narrow := tup.Elems[1].(runtime.StringVal).V

	if wide != "begin let x = 42 end" {
		t.Fatalf("expected single-line layout at width 80, got %q", wide)
	}
	if !strings.Contains(narrow, "\n    let x = 42\nend") {
		t.Fatalf("expected multi-line indented layout at width 10, got %q", narrow)
	}

	// Verify UTF-8 text width is counted by runes rather than raw bytes:
	// "héllo" (5 runes, 6 bytes) + " " (1) + "wörld" (5 runes, 6 bytes) = 11 runes <= 11.
	utf8Doc := &Doc{
		Kind: DocGroup,
		Left: &Doc{
			Kind:  DocCat,
			Left:  &Doc{Kind: DocText, Text: "héllo"},
			Right: &Doc{Kind: DocCat, Left: &Doc{Kind: DocLine}, Right: &Doc{Kind: DocText, Text: "wörld"}},
		},
	}
	if got := Pretty(11, utf8Doc); got != "héllo wörld" {
		t.Fatalf("Pretty(11, utf8Doc) = %q, want single-line \"héllo wörld\"", got)
	}
}

func TestSeqComputationExpressionsAndYieldBang(t *testing.T) {
	t.Parallel()
	src := `
let s1 = seq {
  yield 1
  yield 2
  yield 3
}
let s2 = seq {
  yield 1
  yield! [2; 3]
  yield! [| 4; 5 |]
}
let s3 = seq {
  for i in [1; 2; 3] do
    yield (i * 10)
}
let s4 = seq {
  for i = 1 to 1000000 do
    yield i
} |> Seq.take 5
let s5 = seq {
  for i = 5 downto 1 do
    if i % 2 == 1 then
      yield i
}
let s6 = seq {
  let mutable i = 0
  while true do
    yield i
    i <- i + 1
} |> Seq.take 4
let s7 = seq {
  for x in [Some 10; None; Some 20] do
    match x with
    | Some v -> yield v
    | None -> ()
}
let fsum = Seq.sum (seq { yield 1.5; yield 2.5 })
(Seq.toList s1, Seq.toList s2, Seq.toList s3, Seq.toList s4, Seq.toList s5, Seq.toList s6, Seq.toList s7, fsum)
`
	res := evalFML(t, src)
	tup, ok := res.(runtime.TupleVal)
	if !ok || len(tup.Elems) != 8 {
		t.Fatalf("expected 8-tuple, got %v", res)
	}
	wants := []string{
		"[1; 2; 3]",
		"[1; 2; 3; 4; 5]",
		"[10; 20; 30]",
		"[1; 2; 3; 4; 5]",
		"[5; 3; 1]",
		"[0; 1; 2; 3]",
		"[10; 20]",
		"4",
	}
	for i, want := range wants {
		if got := tup.Elems[i].String(); got != want {
			t.Fatalf("seq test element %d = %q, want %q", i, got, want)
		}
	}

	// Cover Seq callback error propagation & edge combinators
	seqOk := `
let a = Seq.init 3 (fn i -> i * 2) |> Seq.toList
let b = Seq.initInfinite (fn i -> i) |> Seq.skip 2 |> Seq.take 3 |> Seq.toList
let c = Seq.ofList [1; 2; 3; 4] |> Seq.takeWhile (fn x -> x < 3) |> Seq.toList
let d = Seq.append (Seq.singleton 10) (Seq.delay (fn () -> Seq.ofSeq (Seq.ofList [20; 30]))) |> Seq.toList
let e = Seq.collect (fn x -> Seq.ofList [x; x + 1]) (Seq.ofList [1; 3]) |> Seq.toList
let f = Seq.zip (Seq.ofList [1; 2]) (Seq.ofList ["a"; "b"]) |> Seq.toList
let g = Seq.fold (fn acc x -> acc + x) 0 (Seq.ofList [1; 2; 3])
let h = Seq.forTo 3 1 (-1) (fn i -> Seq.singleton i) |> Seq.toList
let w =
    let mutable k = 0
    Seq.whileLoop (fn () -> k < 2) (fn () ->
        k <- k + 1
        Seq.singleton k
    ) |> Seq.toList
(a, b, c, d, e, f, g, h, w)
`
	if _, ok := evalFML(t, seqOk).(runtime.TupleVal); !ok {
		t.Fatalf("expected tuple from seqOk")
	}
	seqErrs := []string{
		`Seq.init 2 (fn _ -> failwith "e") |> Seq.toList`,
		`Seq.initInfinite (fn _ -> failwith "e") |> Seq.take 1 |> Seq.toList`,
		`Seq.map (fn _ -> failwith "e") (Seq.ofList [1]) |> Seq.toList`,
		`Seq.filter (fn _ -> failwith "e") (Seq.ofList [1]) |> Seq.toList`,
		`Seq.takeWhile (fn _ -> failwith "e") (Seq.ofList [1]) |> Seq.toList`,
		`Seq.fold (fn _ _ -> failwith "e") 0 (Seq.ofList [1])`,
		`Seq.collect (fn _ -> failwith "e") (Seq.ofList [1]) |> Seq.toList`,
		`Seq.delay (fn () -> failwith "e") |> Seq.toList`,
		`Seq.forTo 1 2 1 (fn _ -> failwith "e") |> Seq.toList`,
		`Seq.whileLoop (fn () -> failwith "e") (fn () -> Seq.empty) |> Seq.toList`,
		`Seq.whileLoop (fn () -> true) (fn () -> failwith "e") |> Seq.toList`,
	}
	for _, es := range seqErrs {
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
			t.Fatalf("expected error for %q", es)
		}
	}
}

func TestSeqConcurrentConsumptionNoVMRace(t *testing.T) {
	t.Parallel()
	src := `
let base = Seq.init 20 (fn i -> i + 1)
let piped =
    base
    |> Seq.filter (fn x -> x % 2 == 0)
    |> Seq.map (fn x -> x * 2)
let inf = Seq.initInfinite (fn i -> i + 1) |> Seq.takeWhile (fn x -> x <= 10)
let delayed = Seq.delay (fn () -> Seq.forTo 1 5 1 (fn i -> Seq.singleton (i * 10)))
let collected = Seq.collect (fn x -> Seq.ofList [x; x + 1]) (Seq.ofList [1; 3; 5])

let makeTask _ =
    async {
        let s1 = Seq.sum piped
        let s2 = Seq.fold (fn acc x -> acc + x) 0 inf
        let s3 = Seq.sum delayed
        let s4 = List.length (Seq.toList collected)
        return (s1 + s2 + s3 + s4)
    }

let tasks = List.init 8 makeTask
let results = Async.RunSynchronously (Async.Parallel tasks)
let parTotal = List.fold (fn acc x -> acc + x) 0 results

let use agent = Mailbox.Start (fn inbox ->
    let req = Mailbox.Receive inbox
    let n = fst req
    let reply = snd req
    let local =
        Seq.whileLoop (fn () -> false) (fn () -> Seq.empty)
        |> Seq.append (Seq.take n piped)
        |> Seq.sum
    reply local
)
let actorSum = Mailbox.PostAndAsyncReply agent 3
parTotal + actorSum
`
	// piped: evens of 1..20 = 2+4+...+20 = 110, *2 = 220; first 3 elements: 4 + 8 + 12 = 24
	// inf: 1..10 = 55
	// delayed: 10+20+30+40+50 = 150
	// collected: [1;2;3;4;5;6] len = 6
	// per task: 220 + 55 + 150 + 6 = 431; 8 tasks = 3448; + actorSum(24) = 3472
	res := runWithAllStdlib(t, src)
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 3472 {
		t.Fatalf("expected 3472, got %v", res)
	}
}
