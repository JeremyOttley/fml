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
