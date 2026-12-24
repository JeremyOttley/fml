package types

import (
	"testing"

	"fml/internal/parser"
)

func TestWP05_AsyncTypeSafety(t *testing.T) {
	t.Parallel()

	validCases := []struct {
		name   string
		src    string
		wantTy string
	}{
		{
			name:   "async_block_returns_async_int",
			src:    `async { return 1 }`,
			wantTy: "Async<int>",
		},
		{
			name:   "task_block_returns_async_string",
			src:    `task { return "hi" }`,
			wantTy: "Async<string>",
		},
		{
			name:   "async_parallel_returns_async_list",
			src:    `Async.Parallel [async { return 1 }]`,
			wantTy: "Async<int list>",
		},
		{
			name:   "async_run_sync_parallel_returns_int_list",
			src:    `Async.RunSynchronously (Async.Parallel [async { return 1 }])`,
			wantTy: "int list",
		},
		{
			name:   "list_length_after_run_synchronously",
			src:    `List.length (Async.RunSynchronously (Async.Parallel [async { return 1 }]))`,
			wantTy: "int",
		},
		{
			name:   "async_sleep_returns_async_unit",
			src:    `Async.Sleep 10`,
			wantTy: "Async<unit>",
		},
		{
			name:   "async_start_unit_workflow",
			src:    `Async.Start (async { do! Async.Sleep 1 })`,
			wantTy: "unit",
		},
		{
			name:   "async_start_implicit_unit_body",
			src:    `Async.Start (async { let x = 1 + 2; ignore x })`,
			wantTy: "unit",
		},
		{
			name:   "async_let_bang_and_return_bang",
			src:    `let f m = async { let! x = m; return! Async.Return (x + 1) } in f`,
			wantTy: "(Async<int> -> Async<int>)",
		},
		{
			name:   "task_let_bang_chain",
			src:    `task { let! xs = Async.Parallel [task { return 10 }; async { return 32 }]; return List.sum xs }`,
			wantTy: "Async<int>",
		},
		{
			name:   "explicit_async_type_annotation",
			src:    `let run (wf: Async<int>) : int = Async.RunSynchronously wf in run (async { return 7 })`,
			wantTy: "int",
		},
	}

	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			ty, err := chk.Infer(root)
			if err != nil {
				t.Fatalf("expected valid inference, got error: %v", err)
			}
			if got := chk.Types.Format(ty); got != tc.wantTy {
				t.Fatalf("type mismatch: got %q, want %q", got, tc.wantTy)
			}
		})
	}

	invalidCases := []struct {
		name string
		src  string
	}{
		{
			name: "st04_repro_list_length_on_async_parallel",
			src:  `List.length (Async.Parallel [async { return 1 }])`,
		},
		{
			name: "add_int_to_async_int",
			src:  `(async { return 1 }) + 1`,
		},
		{
			name: "run_synchronously_on_non_async",
			src:  `Async.RunSynchronously 42`,
		},
		{
			name: "async_parallel_on_non_async_list",
			src:  `Async.Parallel [1; 2; 3]`,
		},
		{
			name: "async_start_on_non_unit_async",
			src:  `Async.Start (async { return 1 })`,
		},
		{
			name: "async_start_on_plain_unit",
			src:  `Async.Start ()`,
		},
		{
			name: "let_bang_on_non_async",
			src:  `async { let! x = 42; return x }`,
		},
		{
			name: "return_bang_on_non_async",
			src:  `async { return! 42 }`,
		},
		{
			name: "do_bang_on_non_unit_async",
			src:  `async { do! async { return 1 }; return () }`,
		},
		{
			name: "async_block_missing_return_for_int",
			src:  `async { 42 }`,
		},
		{
			name: "annotation_confuses_async_int_with_int",
			src:  `let bad (wf: Async<int>) : int = wf in bad`,
		},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse error: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			ty, err := chk.Infer(root)
			if err == nil {
				t.Fatalf("expected type error for %q, but succeeded with type %s", tc.src, chk.Types.Format(ty))
			}
		})
	}
}
