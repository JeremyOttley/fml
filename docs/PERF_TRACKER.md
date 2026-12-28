# FML Incremental Performance Optimization Tracker

Canonical progress tracker and cross-session handoff document for the 53 grounded performance optimization findings across `/home/jottley/.projects/go/fml`.

---

## Cross-Session Handoff

- **Base Commit**: `277f7a5` (`chore(ci,fmt): gofmt wp12 IR test and run multi_file_project test & CLI args in CI`)
- **Current Wave**: Wave 1 **COMPLETE** (`36/36`) & Wave 2 **COMPLETE** (`17/17`) — **ALL 53/53 FINDINGS DONE** on `main`
- **Completed Count**: `53/53` (Done: 53 | In Progress: 0 | Pending: 0)
  - By Priority: `P0`: 9/9 (ALL P0 DONE), `P1`: 25/25 (ALL P1 DONE), `P2`: 15/15 (ALL P2 DONE), `P3`: 4/4 (ALL P3 DONE)
  - By Milestone: `M1`: 5/5 (DONE), `M2`: 9/9 (DONE), `M3`: 10/10 (DONE), `M4`: 11/11 (DONE), `M5`: 18/18 (`M5-LSP`: 7/7 DONE, `M5-Stdlib`: 10/10 DONE, `M5-CLI`: 1/1 DONE)
- **Next Up**:
  - All 53 findings across Wave 1 (`M2`, `M3`, `M5-LSP`, `M5-Stdlib`) and Wave 2 (`M1`, `M5-CLI`, `M4`) are 100% landed and verified on `main` (`go vet ./...`, `go test -race ./...` PASS across all 13 packages; `go.mod` remains zero-dependency stdlib-only).
- **Active Risks / Notes**:
  - Zero external dependencies (`go.mod` must remain stdlib-only).
  - Check `CHALLENGER_REPORT.md` caveats before implementing each batch (notably: `StringTable` concurrency guard under `CloneForWorker` for `M1-F02`; LSP cache invalidation on `didChange`/`didClose`/disk updates for `M5-F01..F03`/`F05`; concurrency safety for `Http.serve`, `Async`, `Channel`, `Mailbox`, and `Array` in `M5-Stdlib`).
  - Never push to a remote; land verified commits on `main` via `git cherry-pick` and verify with `go test ./...`.
- **Exact Resume Instructions (Fresh Session)**:
  1. Run `git status` and `git log -n 10 --oneline` in `/home/jottley/.projects/go/fml` to confirm the latest landed commit on `main`.
  2. Read this `Cross-Session Handoff` section and scan the checklist below for `pending` or `in_progress` rows.
  3. Reference the audit reports (read only the relevant milestone section + `CHALLENGER_REPORT.md` caveats):
     - Consolidated report: `/home/jottley/.gemini/antigravity-cli/brain/742a00bf-c7aa-4d98-97a8-597418909fce/scratch/.agents/teamwork/PERFORMANCE_REPORT.md`
     - Milestone & Challenger reports: `/home/jottley/.gemini/antigravity-cli/brain/742a00bf-c7aa-4d98-97a8-597418909fce/scratch/.agents/teamwork/reports/`
  4. Execute remaining items in small atomic batches (1–3 findings per commit) following the Wave plan below. Each batch must include dedicated unit/regression tests and benchmarks, pass `go test ./...` (and `-race` where concurrency applies), and update this tracker with the landed commit SHA and test/benchmark names.

---

## Overview & Wave Plan

| Wave | Stream / Owner | Scope (Packages / Files) | Findings | Count | Status |
|---|---|---|---|---|---|
| Wave 1 | M2 (`types-eng`) | `internal/types/` | `M2-F01`..`M2-F09` | 9 | `done` (9/9) |
| Wave 1 | M3 (`codegen-eng`) | `internal/ir/`, `internal/codegen/` | `M3-F01`..`M3-F10` | 10 | `done` (10/10) |
| Wave 1 | M5-LSP (`lsp-eng`) | `internal/repl/`, `internal/project/` | `M5-F01`..`M5-F03`, `M5-F05`, `M5-F15`..`M5-F17` | 7 | `done` (7/7) |
| Wave 1 | M5-Stdlib (`stdlib-eng`) | `internal/stdlib/` | `M5-F04`, `M5-F06`..`M5-F14` | 10 | `done` (10/10) |
| Wave 2 | M1 + M5-CLI (`frontend-eng`) | `internal/token/`, `internal/lexer/`, `internal/ast/`, `internal/parser/`, `cmd/fml/` | `M1-F01`..`M1-F05`, `M5-F18` | 6 | `done` (6/6) |
| Wave 2 | M4 (`runtime-eng`) | `internal/runtime/` | `M4-F01`..`M4-F11` | 11 | `done` (11/11) |

---

## Master Finding Checklist (53 Findings)

| ID | Milestone | Priority | Package/Files | Status | Commit SHA | New Tests/Benchmarks |
|---|---|---|---|---|---|---|
| `M1-F01` | M1 | `P1` | `internal/parser/control_module.go`, `internal/parser/parser.go` | `done` | `5f195da` | `TestM1F01OpenResolutionCacheAndAliasReuse`, `BenchmarkM1F01ParseOpenRepeatedAndMultiFile` |
| `M1-F02` | M1 | `P1` | `internal/token/intern.go` | `done` | `da9663c` | `TestM1F02LocalModeSlabsAndConcurrentTransition`, `BenchmarkInternLocalExisting`, `BenchmarkStringZeroAllocM1F02`, `BenchmarkInternMissM1F02` |
| `M1-F03` | M1 | `P1` | `internal/ast/ast.go`, `internal/parser/parser.go`, `internal/parser/control_module.go` | `done` | `5f195da` | `TestM1F03AddOwnedSourceZeroCopy`, `TestM1F03OwnedTokensAndSubTokBufReuse` |
| `M1-F04` | M1 | `P2` | `internal/parser/parser.go` | `done` | `7a60100` | `TestM1F04ParseWithPathsSkipsManifestDiscovery`, `BenchmarkM1F04ParseWithPaths` |
| `M1-F05` | M1 | `P3` | `internal/parser/parser.go` | `done` | `7a60100` | `TestM1F05ParseIntTokNonDecimalZeroAlloc` |
| `M2-F01` | M2 | `P0` | `internal/types/exhaustive.go` | `done` | `3f7518e` | `TestExhaustiveFlatADTAndAtomicFastPaths`, `BenchmarkCheckExhaustiveM2F01` |
| `M2-F02` | M2 | `P0` | `internal/types/infer.go` | `done` | `2521c06` | `TestApplySubstDAGMemoization`, `BenchmarkApplySubstM2F02` |
| `M2-F03` | M2 | `P1` | `internal/types/infer.go`, `internal/types/unify.go`, `internal/types/arena.go` | `done` | `c2420a1` | `TestTypeFlagHasRowAndUnifyFastPaths`, `BenchmarkUnifyM2F03M2F04` |
| `M2-F04` | M2 | `P1` | `internal/types/unify.go` | `done` | `c2420a1` | `TestTypeFlagHasRowAndUnifyFastPaths`, `BenchmarkUnifyM2F03M2F04` |
| `M2-F05` | M2 | `P1` | `internal/types/infer.go` | `done` | `2185d39` | `TestM2F05LazyTypeVarsAndPatternBinding`, `BenchmarkM2F05M2F06` |
| `M2-F06` | M2 | `P1` | `internal/types/infer.go` | `done` | `2185d39` | `TestM2F06QualOpenIndex`, `BenchmarkM2F05M2F06` |
| `M2-F07` | M2 | `P2` | `internal/types/infer.go` | `done` | `516cb5a` | `TestM2F07AndM2F09AllocFreePathsAndParity`, `BenchmarkM2F07M2F09` |
| `M2-F08` | M2 | `P2` | `internal/types/diagnostic.go`, `internal/types/infer.go` | `done` | `516cb5a` | `TestM2F08ExtractSourceLineAndSinglePassDiagnostic`, `BenchmarkFormatDiagnosticM2F08` |
| `M2-F09` | M2 | `P3` | `internal/types/infer.go`, `internal/types/module.go` | `done` | `516cb5a` | `TestM2F07AndM2F09AllocFreePathsAndParity`, `BenchmarkM2F07M2F09` |
| `M3-F01` | M3 | `P0` | `internal/ir/optimize.go` | `done` | `70e16f2` | `TestEliminateDeadBindingsLinearAndInvariants`, `BenchmarkEliminateDeadBindings{SeqBlock,LetChain}` |
| `M3-F02` | M3 | `P0` | `internal/codegen/codegen.go` | `done` | `a40b8aa` | `TestM3F02DAGSharedSwitchMemoizationAndDeadCases`, `BenchmarkM3F02GuardedMatchCodegen` |
| `M3-F03` | M3 | `P0` | `internal/codegen/codegen.go` | `done` | `10cab32` | `TestM3F03ScopedUndoTrailShadowingAndParity`, `BenchmarkM3F03ResolveAndAnalyzeNestedLets` |
| `M3-F04` | M3 | `P1` | `internal/codegen/codegen.go` | `done` | `f8369c7` | `TestM3F04AndM3F05CandidateWorklistAndDeadStoreRecovery`, `BenchmarkM3F04AnalyzeAOTScalars{CandidateChain,CompositeChurn}` |
| `M3-F05` | M3 | `P1` | `internal/ir/optimize.go`, `internal/codegen/codegen.go` | `done` | `f8369c7` | `TestM3F05CompactionAndDeadMutatedFieldRecovery`, `TestComputeMutatedFieldsPreservesPriorTurnsAfterAppendProgram`, `BenchmarkOptimizeM3F05` |
| `M3-F06` | M3 | `P1` | `internal/codegen/codegen.go` | `done` | `44b2c11` | `TestM3F06FastEmitOptionsAndDisassembleParity`, `BenchmarkM3F06{Disassemble,EmitGoSourceBuildFast}` |
| `M3-F07` | M3 | `P1` | `internal/codegen/codegen.go` | `done` | `44b2c11` | `TestM3F07CompileCacheStatFastPathConcurrencyAndEviction`, `BenchmarkM3F07CompileFileCacheHit` |
| `M3-F08` | M3 | `P1` | `internal/ir/optimize.go`, `internal/ir/ir.go` | `done` | `8270ab2` | `TestM3F08InlineUndoTrailAndReachableUsesParity`, `BenchmarkM3F08OptimizeInlineAndReachability` |
| `M3-F09` | M3 | `P2` | `internal/ir/lower.go`, `internal/ir/match_compile.go` | `done` | `8270ab2` | `TestM3F09LowerCompStmtsFieldAccessAndLazyMatch`, `BenchmarkM3F09LowerCompExprAndRecords` |
| `M3-F10` | M3 | `P2` | `internal/codegen/codegen.go` | `done` | `8270ab2` | `TestM3F10BatchedBoxedLoopAndEvalAOTLimits`, `BenchmarkM3F10BoxedAOTLoopExecution` |
| `M4-F01` | M4 | `P1` | `internal/runtime/bytecode.go`, `internal/runtime/bytecode_compile.go` | `done` | `4bafed0` | `TestM4F01HoistedErrHandlingAndSmallClosureStack`, `BenchmarkM4F01ExecClosureCallback` |
| `M4-F02` | M4 | `P1` | `internal/runtime/value.go` | `done` | `fdadd44` | `TestM4F02DictTypedMapsAndMixedKeys`, `BenchmarkM4F02DictIntAndString` |
| `M4-F03` | M4 | `P1` | `internal/runtime/bytecode.go`, `internal/runtime/vm.go` | `done` | `fdadd44` | `TestM4F03AppendTailSharingAndListToSlice`, `BenchmarkM4F03AppendTailSharing` |
| `M4-F04` | M4 | `P1` | `internal/runtime/value.go`, `internal/runtime/bytecode.go`, `internal/runtime/vm.go` | `done` | `fdadd44` | `TestM4F04FormatParityAndValueStringification`, `BenchmarkM4F04OpSprintfInterpolation` |
| `M4-F05` | M4 | `P1` | `internal/runtime/bytecode_compile.go`, `internal/runtime/bytecode.go` | `done` | `a5c4d7a` | `TestM4F05UnclosedLambdaEscapesAndSingletonClosures`, `BenchmarkM4F05SingletonClosureInLoop` |
| `M4-F06` | M4 | `P1` | `internal/runtime/bytecode.go`, `internal/runtime/vm.go` | `done` | `4bafed0` | `TestM4F06GlobalSlotsSyncShadowingAndArgStack`, `BenchmarkM4F06GlobalLookupAndBuiltinCall` |
| `M4-F07` | M4 | `P2` | `internal/runtime/value.go` | `done` | `3dd006e` | `TestM4F07RecordCompareAndEqualFastPaths`, `BenchmarkM4F07RecordCompareAndEqual` |
| `M4-F08` | M4 | `P2` | `internal/runtime/value.go` | `done` | `3dd006e` | `TestM4F08LazyStringBuilderRuneLen`, `BenchmarkM4F08StringBuilderAppend` |
| `M4-F09` | M4 | `P2` | `internal/runtime/bytecode.go`, `internal/runtime/bytecode_compile.go`, `internal/runtime/vm.go`, `internal/runtime/value.go` | `done` | `a5c4d7a` | `TestM4F09SwitchJumpTableBinarySearchAndWideRecord`, `BenchmarkM4F09SwitchAndWideRecord` |
| `M4-F10` | M4 | `P2` | `internal/runtime/vm.go`, `internal/runtime/value.go` | `done` | `7226a88` | `TestM4F10TreeWalkEnvReuseAndShadowing`, `BenchmarkM4F10TreeWalkLetChain` |
| `M4-F11` | M4 | `P3` | `internal/runtime/vm.go`, `internal/runtime/bytecode_compile.go` | `done` | `7226a88` | `TestM4F11SinglePassMetaAndRefreshProgramParity`, `BenchmarkM4F11RefreshProgram` |
| `M5-F01` | M5-LSP | `P0` | `internal/repl/lsp.go` | `done` | `1769cba` | `TestM5F01_*`, `BenchmarkLSP{DocumentSymbols,InlayHints,CodeLenses,CallHierarchy,DocumentHighlights,DocumentLinks}Cached` |
| `M5-F02` | M5-LSP | `P0` | `internal/repl/lsp.go` | `done` | `1769cba` | `TestM5F02_MemoizedFoldingAndSelectionRanges`, `BenchmarkLSP{FoldingRanges,SelectionRanges}DeepNesting` |
| `M5-F03` | M5-LSP | `P0` | `internal/repl/lsp_scope.go`, `internal/repl/lsp_ide.go`, `internal/project/manifest.go` | `done` | `7bd4626` | `TestM5F03_*`, `BenchmarkResolve{PathsDiamond,ModuleFile}`, `BenchmarkLSP{FindModuleDocAnalysis,CompleteOpenModules,WorkspaceSymbols}Cached` |
| `M5-F04` | M5-Stdlib | `P0` | `internal/stdlib/collections.go` | `done` | `ad1fcf1` | `TestM5F04{AVLSortedConstructionAndSetAlgebra,ShortCircuitAndEvaluationOrder}`, `BenchmarkM5F04*` |
| `M5-F05` | M5-LSP | `P1` | `internal/repl/lsp_ide.go` | `done` | `6c98077` | `TestM5F05_*`, `BenchmarkLSPCompletion{MidEditResilient,Prefixed}` |
| `M5-F06` | M5-Stdlib | `P1` | `internal/stdlib/comp_quote.go` | `done` | `0598d26` | `TestM5F06QuotePersistentEnvIsolationAndShadowing`, `BenchmarkM5F06QuoteEval{NestedLet,ClosureCalls}` |
| `M5-F07` | M5-Stdlib | `P1` | `internal/stdlib/io_net_json.go`, `internal/stdlib/async.go` | `done` | `0598d26` | `TestM5F07HTTPWorkerPoolIsolationAndConcurrency`, `BenchmarkM5F07{HandleHTTPRequestPooled,CloneVMPerRequest}` |
| `M5-F08` | M5-Stdlib | `P1` | `internal/stdlib/io_net_json.go` | `done` | `0dc6d66` | `TestM5F08DirectJSONEncodeDecodeParity`, `BenchmarkM5F08JSON{Encode,Decode}{Direct,LegacyGoAny}` |
| `M5-F09` | M5-Stdlib | `P1` | `internal/stdlib/combinators.go`, `internal/stdlib/seq.go` | `done` | `237bb0c` | `TestM5F09ArrayAndSeqNoEagerSnapshot`, `BenchmarkM5F09{ArrayExistsEarlyExit,ArraySubSmall,SeqTakeFromArray}` |
| `M5-F10` | M5-Stdlib | `P1` | `internal/stdlib/combinators.go` | `done` | `237bb0c` | `TestM5F10ListCombinatorsDirectTraversal`, `BenchmarkM5F10List{Collect,Partition,Zip}` |
| `M5-F11` | M5-Stdlib | `P1` | `internal/stdlib/channel.go`, `internal/stdlib/mailbox.go` | `done` | `bf455da` | `TestM5F11{ChannelSelectFastPathsAndFallback,MailboxPooledReplySafety}`, `BenchmarkM5F11*` |
| `M5-F12` | M5-Stdlib | `P2` | `internal/stdlib/io_net_json.go` | `done` | `8c4cf85` | `TestM5F12CsvDecodeHeaderInterningAndEdgeCases`, `BenchmarkM5F12CsvDecode` |
| `M5-F13` | M5-Stdlib | `P2` | `internal/stdlib/combinators.go` | `done` | `8c4cf85` | `TestM5F13InlineFNVHashParityAndZeroAlloc`, `BenchmarkM5F13HashCompositeKey` |
| `M5-F14` | M5-Stdlib | `P2` | `internal/stdlib/combinators.go`, `internal/stdlib/io_net_json.go` | `done` | `8c4cf85` | `TestM5F14SubstringAndLinesParity`, `BenchmarkM5F14{StringSubstringASCII,StringSubstringUTF8,StringLines,FileReadLines}` |
| `M5-F15` | M5-LSP | `P2` | `internal/repl/lsp_ide.go`, `internal/repl/lsp.go` | `done` | `6c98077` | `TestM5F15_*`, `BenchmarkLSP{SemanticTokensLongLine,SemanticTokensRangeViewport,HoverLargeDoc}` |
| `M5-F16` | M5-LSP | `P2` | `internal/repl/repl.go` | `done` | `33d3f9b` | `TestM5F16_IncrementalREPLEvalAndRollback`, `BenchmarkREPL{EvalLine,InspectType}DeepHistory` |
| `M5-F17` | M5-LSP | `P2` | `internal/repl/repl.go` | `done` | `33d3f9b` | `TestM5F17_FormatSourcePooledDocsAndConcurrency`, `BenchmarkFormatSourceLarge` |
| `M5-F18` | M5-CLI | `P3` | `cmd/fml/main.go` | `done` | `7a60100` | `TestM5F18ManifestReuseAndTestSuiteDirCache`, `BenchmarkM5F18RunDoc` |
