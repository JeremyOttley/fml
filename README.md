# FML: Functional ML Compiler and Runtime in Go

FML is a statically typed functional programming language. The compiler and runtime use Go with zero external dependencies. FML combines F# syntax, OCaml semantics, and Standard ML module functors. F# features include significant whitespace, pipelines, active patterns, computation expressions, and units of measure. OCaml features include a flat Lambda-style IR, Wadler pretty-printing, and persistent AVL collections. The implementation uses a data-oriented design with flat memory layouts.

---

## Architectural Principles

1. **Flat Indexed Arenas (`internal/token`, `internal/ast`)**
   * The syntax tree uses flat indexed arrays instead of pointer trees or dynamic interface dispatch.
   * Each `token.Token` occupies 16 bytes, so four tokens fit in one 64-byte CPU cache line.
   * Each `ast.Node` occupies 24 bytes in a contiguous `[]ast.Node` slice indexed by 32-bit `NodeID` values.
   * The `StringTable` interns identifiers and string literals into one contiguous `[]byte` arena.
   * It uses open-addressed FNV-1a hashing with zero allocations per operation on existing symbols.
2. **Zero-Allocation Lexer and Off-Side Indentation Engine (`internal/lexer`)**
   * The lexer scans raw `[]byte` buffers directly into `[]token.Token` with zero heap allocations.
   * A fixed `[64]uint16` column stack resolves F# significant whitespace and emits synthetic `INDENT`, `DEDENT`, and `SEMI` tokens.
3. **Hindley-Milner Type Inference (`internal/types`)**
   * The type checker runs Algorithm W over a flat `[]TypeNode` union-find forest.
   * Each `TypeNode` occupies 20 bytes and uses iterative path compression with zero allocations.
   * An iterative worklist checks occurs-in constraints without recursion.
   * The checker enforces the ML Value Restriction on `let mutable` bindings.
   * It checks Units of Measure (`[<Measure>]`) at compile time through abelian group exponent normalization.
   * It erases all unit metadata before IR lowering to avoid runtime cost.
   * It checks pattern match exhaustiveness and redundancy with a Maranget-style algorithm.
   * It instantiates Standard ML parametric module functors at compile time.
4. **10-Opcode Flat IR, Multi-Pass Optimizer, and 12-Byte Bytecode VM (`internal/ir`, `internal/runtime`)**
   * The compiler lowers FML into 10 flat IR instructions, each 24 bytes in size: `IRConst`, `IRVar`, `IRLet`, `IRFn`, `IRApp`, `IRSwitch`, `IRPrim`, `IRAlloc`, `IRLoad`, and `IRStore`.
   * It compiles `match ... with` expressions into grouped `IRSwitch` decision trees and analyzes free variables for flat closure conversion.
   * An in-place multi-pass IR optimizer (`internal/ir/optimize.go`) runs up to 8 linear fixpoint passes over the contiguous `[]IRInstr` slice performing local alpha-renaming, constant and copy propagation, beta-reduction/inlining of small non-recursive `IRFn` lambdas, constant folding on `IRPrim`, dead-branch elimination on `IRSwitch`, and dead-code elimination (DCE).
   * The default execution engine is a flat Bytecode Compiler and Stack VM (`internal/runtime/bytecode_compile.go`, `internal/runtime/bytecode.go`). `vm.Run()` compiles optimized IR into compact 12-byte `BCInstr` instructions and executes over a stack-resident 24-byte `bcVal` representation with unboxed `int`, `float`, `bool`, and `unit` scalars, tail-call optimization, and stack-managed `try`/`finally`/`use` handler frames.
   * A tree-walking IR evaluator (`internal/runtime/vm.go`, `RunTreeWalk`) also remains available as a reference fallback when custom evaluation hooks are attached.
5. **Standard Library (`internal/stdlib`)**
   * The standard library provides persistent AVL `Map` and `Set` structures whose `sync.Pool` recycles only the transient intermediate nodes created during LR/RL double rotations while leaving shared persistent tree nodes GC-managed.
   * It includes thread-safe mutable $O(1)$ `Dict` and `StringBuilder` types and lazy pull-based `Seq` generators.
   * It also provides Wadler `Format` pretty-printing, `Mailbox` actors (256-slot buffered inbox with backpressure), `Chan` channels with `Chan.select`, and `Async<'a>` workflows.
   * Native `File`, `Json`, `Csv`, `Env`, `Sys`, `Crypto`, and `Http` (client and persistent `Http.serve` server) modules handle I/O, encoding, and networking.
   * Read [STDLIB.md](./STDLIB.md) for the complete Standard Library Reference Manual.

---

## Quick Start

### Prerequisites

Install Go `1.24` or later. FML requires zero external dependencies.

### Build and Run a Program

1. Build the standalone `fml` binary:

```bash
go build -o fml ./cmd/fml
```

2. Create a file named `hello.fml` with this code:

```fsharp
[<Measure>] type kg
[<Measure>] type m
[<Measure>] type s

let (|Even|Odd|) n = if n % 2 == 0 then Even else Odd

let mass = 12.5<kg>
let accel = 9.75<m/s^2>
let thrust = mass * accel

let summary =
    Seq.init 6 (fn i -> i + 1)
    |> Seq.filter (fn n ->
        match n with
        | Even -> true
        | Odd -> false)
    |> Seq.map (fn n -> n * 10)
    |> Seq.sum

printfn "Rocket Thrust (N):"
printfn thrust
summary
```

3. Run the program with `./fml`:

```bash
./fml hello.fml
```

The program prints this output:

```text
Rocket Thrust (N):
121.875
120
```

---

## Language Tour

### 1. Bindings, Literals, Destructuring, Mutability, and Scoped Disposal (`use`)

```fsharp
let x = 10                        // Immutable binding
let mutable counter = 0           // Mutable binding (monomorphic by Value Restriction)
counter <- counter + 1            // In-place mutation

// Numeric, char, verbatim, and triple-quoted raw literals
let hex = 0xFF
let bits = 0b1010_0101
let mode = 0o755
let big = 1_000_000
let eps = 1.5e-3
let ch = 'a'
let path = @"C:\logs\app.log"
let raw = """raw "quoted" text"""

type Stats = { mutable hits: int; label: string }
let stats = { hits = 0; label = "api" }
stats.hits <- stats.hits + 1      // Thread-safe mutable record field update

// Generalized let destructuring (tuples, records, lists, and constructors)
let (lo, hi) = (1, 10)
let { hits = h; label = lbl } = stats
let first :: rest = [10; 20; 30]

let rec fact n =                  // Recursive function
    if n <= 1 then 1 else n * fact (n - 1)

File.writeText "/tmp/fml_tour_cfg.json" "{\"mode\":\"nominal\"}"
let use content = File.openReader "/tmp/fml_tour_cfg.json" // Dispose resource at scope exit
File.delete "/tmp/fml_tour_cfg.json"
```

### 2. Lambdas (`fn`), Shorthand, Optional Parameters, Interpolation, and Pipelines

```fsharp
let add x y = x + y
let double = fn x -> x * 2

// Anonymous lambda shorthand (_.Field, _ * 2, _ > 0)
let scores =
    [1; 4; 7; 10]
    |> List.filter (_ > 3)
    |> List.map (_ * 2)                 // [8; 14; 20]

let names = [{ hits = 1; label = "a" }; { hits = 2; label = "b" }] |> List.map _.label

// String interpolation with optional format specifiers
let avg = 98.456
let report = $"count={List.length scores}, avg={avg:0.00}"

// Optional parameters (?param) default to None on `()` and auto-wrap values in Some
let bump (?step: int) x =
    match step with
    | Some s -> x + s
    | None -> x + 1

let b1 = bump () 10                     // 11
let b2 = bump 5 10                      // 15
let b3 = bump (Some 7) 10               // 17

let forward = 10 |> add 5 |> double     // 30
let backward = double <| add 5 10       // 30
let transform = add 5 >> double         // Left-to-right composition
let result = transform 10               // 30
```

### 3. Algebraic Data Types, Mutually Recursive Types, Pattern Matching, and Active Patterns

```fsharp
type UserID = int                       // Transparent type alias
type Pair<'a> = 'a * 'a                 // Parameterized type alias
type Person = { Name: string; Age: int }
type Shape = Circle of float | Rect of float * float | Point

// Mutually recursive algebraic data types and records (`type ... and ...`)
type CalcExpr =
    | Lit of int
    | Add of CalcTerm * CalcTerm
and CalcTerm =
    | Num of int
    | Group of CalcExpr

let describe s =
    match s with
    | Circle 0.0 -> "degenerate circle"
    | Circle r when r > 100.0 -> "large circle"
    | Circle r as whole -> $"circle({r})"
    | Rect (w, h) -> "rectangle"
    | Point -> "point"

// Parameterized active patterns and array patterns
let (|DivBy|_|) d n = if n % d == 0 then Some (n / d) else None

let pairSum arr =
    match arr with
    | [| a; b |] -> a + b
    | _ -> 0

// Negative number patterns, `as` aliases, `&` conjunctions, and active patterns
let classify n =
    match n with
    | -1 -> "minus one"
    | DivBy 5 q -> $"5 * {q}"
    | x & y when x > 0 -> $"positive {y}"
    | _ -> "other"
```

### 4. Units of Measure

```fsharp
[<Measure>] type kg
[<Measure>] type m
[<Measure>] type s

let m1 = 5.0<kg>
let d = 20.0<m>
let t = 2.0<s>
let f = m1 * (d / (t * t))        // Type is float<kg*m*s^-2>
// let bad = m1 + d               // Compile-time error: unit-of-measure mismatch <kg> vs <m>
```

### 5. Module Signatures (`sig ... end`), Parametric Functors, and Multi-File `open`

```fsharp
// Dotted module paths resolve to subdirectories first (e.g. `open Flight.Guidance`
// resolves `Flight/Guidance.fml`, lowercase/snake_case variants, and `fml.toml`
// `src_dirs` / `[dependencies]`). Opening a missing module is a compile-time error.
module FlightMath =
    let clamp lo hi x = if x < lo then lo elif x > hi then hi else x

open FlightMath
let throttled = clamp 0 100 115

// Abstract module signature with information hiding
module type COUNTER = sig
    type t
    val create : unit -> t
    val increment : t -> int -> t
    val read : t -> int
end

module Counter : COUNTER =
    type t = { count: int }
    let validateStep step = if step <= 0 then 1 else step  // Private to Counter
    let create () = { count = 0 }
    let increment c step = { count = c.count + (validateStep step) }
    let read c = c.count

// Standard ML functor checked against COMPARABLE (supports functor expression syntax)
module type COMPARABLE = sig
    type t
    val eq : t -> t -> bool
end

module IntOrd = struct
    type t = int
    let eq a b = a == b
end

module MakeSetChecker = functor (Ord: COMPARABLE) -> struct
    type Item = Ord.t
    let isSame (x: Item) (y: Item) = Ord.eq x y
end

module IntChecker = MakeSetChecker(IntOrd)
let elem : IntChecker.Item = 42
let ok = IntChecker.isSame elem 42  // true
```

### 6. Typed Exceptions, `try ... with ... finally`, Classes, Interfaces, and Type Extensions

```fsharp
namespace Demo.Core

exception NotFound of string

let mutable cleanupRuns = 0

let safeLookup id =
    try
        if id == 0 then raise (NotFound "missing") else "ok"
    with
    | :? NotFound as ex ->
        match ex with
        | NotFound msg -> msg
        | _ -> "unknown"
    | :? System.Exception -> "error"
    finally
        cleanupRuns <- cleanupRuns + 1

type IFormat =
    abstract member Format : int -> string

type Base(seed: int) =
    member _.Seed = seed

type Tally(init: int) =
    inherit Base(init)
    val mutable count : int
    member this.Add n = this.count <- this.count + n
    member this.Total () = this.Seed + this.count

type System.Int32 with
    member this.IsEven = this % 2 == 0

let fmt = { new IFormat with member _.Format n = $"total={n}" }
let t = Tally 10
t.Add 5
let label = fmt.Format (t.Total ())  // "total=15"
let even = (4).IsEven                // true
```

### 7. Computation Expressions, Lazy `seq`, Mutable Collections, CSP Channels, and I/O

```fsharp
let safeDiv a b = if b == 0 then Error "div_by_zero" else Ok (a / b)

let calc = result {
    let! x = safeDiv 100 5
    let! y = safeDiv x 2
    return y + 7
}

// Lazy pull-based sequence expressions with `yield` and `yield!`
let nums = seq {
    yield 10
    yield! [20; 30]
}

// Scoped disposal inside computation expressions with `use!`
let readAsync path = async {
    use! text = async { return File.openReader path }
    return String.trim text
}

// Thread-safe O(1) mutable hash map and string builder
let counts = Dict.create 16
Dict.add counts "ok" 3
let sb = StringBuilder.create ()
StringBuilder.append sb ($"ok={Dict.get counts "ok"}")
let text = StringBuilder.toString sb

// Go-native CSP channel multiplexing with Chan.select
let ch = Chan.create 1
Async.Start (async {
    Chan.send ch 21
})
let received =
    Chan.select [
        Chan.onReceive ch (fn v -> v * 2);
        Chan.onTimeout 1000 (fn () -> -1)
    ]

// Persistent HTTP server (`let use` stops the server at scope exit) and custom HTTP requests
let use srv = Http.serve "127.0.0.1:0" (fn req ->
    { Status = 200; Body = $"{req.Method} {req.Path}" }
)
let resp = Http.request "PUT" $"{srv.url}/items" "application/json" "{}"
srv.stop ()

// File helpers: writeText, appendText, readLines, readDir, exists, and delete
File.writeText "/tmp/demo.log" "start\n"
File.appendText "/tmp/demo.log" "ready\n"
let lines = File.readLines "/tmp/demo.log"
File.delete "/tmp/demo.log"
```

### 8. AST Quotations and Compile-Time Type Providers (`JsonProvider`, `CsvProvider`, `EnvProvider`)

```fsharp
// Generate record fields and types from JSON, CSV, and .env files at compile time
type ServiceConfig = JsonProvider<"service.json">
type Metrics       = CsvProvider<"metrics.csv">
type AppEnv        = EnvProvider<".env">

let cfg  = ServiceConfig.Sample
let rows = Metrics.Sample
let env  = AppEnv.Sample

// Turn FML syntax into an inspectable `Expr` value (`QInfix`, `QInt`, `QVar`, ...)
let expr = <@ 20 + 22 @>
let code = Quote.toString expr    // "(20 + 22)"
let ans  = Quote.eval expr        // 42
```

> **Compile-Time & Quotation Sandboxing**:
> * **Type Provider `BaseDir` confinement**: `JsonProvider`, `CsvProvider`, and `EnvProvider` resolve file paths strictly relative to the source file's directory (`BaseDir`). Absolute paths, NUL bytes, `..` parent escapes, and symlinks resolving outside `BaseDir` are rejected at compile time (unless explicitly enabled via `Checker.AllowExternalProviderPaths` in the Go API).
> * **`Quote.eval` sandboxing**: `Quote.eval` denies access to privileged I/O, network, OS, and concurrency globals (`File`, `Http`, `Sys`, `Env`, `Net`, `Process`, `OS`, `IO`, `Async`, `Chan`, `Mailbox`, `ReplyChannel`, `async`, `task`, `print`, `printfn`, `Time.sleepMs`), caps evaluation recursion depth at 256, and honors VM context cancellation (`--timeout`).

### 9. CLI Commands, Flags, AOT Compilation, Formatter, Doc, Bench, LSP, and REPL

```bash
# Show CLI help or compiler version
./fml -h
./fml --help
./fml -v
./fml --version

# Scaffold a new project with fml.toml and src/main.fml
./fml init my_app

# Run a program on the VM with optional guards and `--` argument passthrough to `Sys.args ()`
./fml run --max-steps 100000 --timeout 5s program.fml -- --port 8080

# Compile a portable standalone native binary (`go build -trimpath`).
# Falls back to the embedded runtime in `embed.go` when run outside the repository tree.
./fml build --max-steps 100000 --timeout 5s program.fml -o program_bin
./program_bin

# Override execution guards at runtime on any AOT-compiled binary
./program_bin --max-steps 50000 --timeout 2s

# Emit standalone Go source without building a binary
./fml emit-go --max-steps 100000 program.fml

# Type-check a program and print inferred top-level signatures
./fml check program.fml

# Inspect stdlib module signatures, a single symbol, or an FML source file
./fml doc List
./fml doc Http.serve
./fml doc program.fml

# Format FML source files or stdin (`-`) with the Wadler layout engine
./fml fmt program.fml
./fml fmt -w --width 100 examples
./fml fmt --check -l ./...
cat program.fml | ./fml fmt -

# Run all *_test.fml unit and property test suites (supports `./...` recursion)
./fml test examples

# Run FML benchmark suites (discovers `let bench_*` bindings, e.g. examples/bench_suite.fml)
./fml bench examples

# Start the JSON-RPC 2.0 Language Server Protocol server (UTF-16 positions, strict shutdown/exit lifecycle)
./fml lsp

# Start the interactive multiline REPL (:type/:t, :ir, :quote, :fmt, :bench, :help/:h, :quit/:q/exit, ;;)
./fml repl
```

#### Project Manifests (`fml.toml`) and `fml init`

`internal/project/` implements zero-dependency `fml.toml` discovery, TOML parsing, source-root resolution, and local path-dependency loading.

* **`fml init [name]`**: Scaffolds `fml.toml` and `src/main.fml` in the current directory (defaulting `name` to the current directory basename; fails if `fml.toml` already exists).
* **Schema (`fml.toml`)**:

```toml
[package]
name = "orbital_nav"
version = "0.1.0"
entry = "src/main.fml"
description = "Orbital guidance and telemetry pipeline"
authors = ["Flight Dynamics Team"]

[build]
entry = "src/main.fml"          # Optional override of [package].entry
output = "bin/orbital_nav"      # Default output binary path for `fml build`
src_dirs = ["src"]              # Source roots for `open` resolution (default: ["src"])

[dependencies]
telemetry = "../telemetry_lib"  # Shorthand relative path dependency
guidance = { path = "../guidance_lib", src_dirs = ["src"] }
```

* **Implicit entry and output resolution**: `fml run`, `fml check`, `fml build`, and `fml emit-go` discover the nearest `fml.toml` by walking upward from the current directory (or target file). When no `.fml` file argument is given, they resolve the entry file in order: `[build].entry` → `[package].entry` → `<src_dir>/main.fml` → `main.fml`. When `fml build` is invoked without an explicit file or `-o`, it writes to `[build].output` or `<project_root>/<package.name>` (falling back to the source file stem when an explicit `.fml` file is given).
* **Strict manifest & CLI validation**:
  * Project-internal paths (`entry`, `output`, `src_dirs`) must be relative and stay within the project root.
  * Dependencies require a non-empty local relative `path` (version-only registry dependencies are rejected) bounded to at most one parent directory (`../sibling` inside the workspace root; absolute paths, bare `..`, deeper `../..` traversals, and symlink escapes outside the workspace root are rejected).
  * Unknown CLI flags are rejected with an error across all subcommands, extra positional arguments require `--` before program arguments passed to `Sys.args ()`, `fml test` runs all discovered test files before returning a non-zero exit code on failure, and `fml fmt -w` writes atomically while preserving file permissions.

#### Benchmarking (`fml bench`)

`fml bench <file_or_dir>` (supporting `./...` recursion) scans `.fml` files for top-level `let bench_*` bindings, executes each benchmark repeatedly, and reports iterations, `ns/op`, `steps/op`, and `allocs/op`. For an end-to-end example, run `./fml bench examples` to execute the three aerospace benchmarks in [`examples/bench_suite.fml`](./examples/bench_suite.fml) (`bench_rk4_orbit_step`, `bench_kepler_newton`, and `bench_trajectory_frechet`).

#### Language Server Protocol (`fml lsp`)

`fml lsp` speaks **JSON-RPC 2.0** over `stdin`/`stdout` with **UTF-16 code-unit position encoding**, incremental document caching, and strict `initialize`/`shutdown`/`exit` lifecycle enforcement. It advertises **19 LSP capabilities/providers**:

1. `textDocumentSync` (full sync with push diagnostics via `textDocument/publishDiagnostics`)
2. `hoverProvider` (`textDocument/hover`)
3. `definitionProvider` (`textDocument/definition`)
4. `documentSymbolProvider` (`textDocument/documentSymbol`)
5. `referencesProvider` (`textDocument/references`)
6. `renameProvider` (`textDocument/rename`)
7. `documentFormattingProvider` (`textDocument/formatting`)
8. `codeActionProvider` (`textDocument/codeAction`)
9. `inlayHintProvider` (`textDocument/inlayHint`)
10. `workspaceSymbolProvider` (`workspace/symbol`)
11. `foldingRangeProvider` (`textDocument/foldingRange`)
12. `callHierarchyProvider` (`textDocument/prepareCallHierarchy`, `callHierarchy/incomingCalls`, `callHierarchy/outgoingCalls`)
13. `documentHighlightProvider` (`textDocument/documentHighlight`)
14. `selectionRangeProvider` (`textDocument/selectionRange`)
15. `documentLinkProvider` (`textDocument/documentLink`)
16. `codeLensProvider` (`textDocument/codeLens`)
17. `semanticTokensProvider` (`textDocument/semanticTokens/full`, `textDocument/semanticTokens/range`)
18. `signatureHelpProvider` (`textDocument/signatureHelp`)
19. `completionProvider` (`textDocument/completion`)

#### Interactive REPL (`fml repl`)

The interactive REPL supports AST-based binding persistence across turns, lexer-driven multiline continuation, optional trailing `;;` terminators, and the following meta-commands and aliases:

| Command | Alias(es) | Description |
| :--- | :--- | :--- |
| `:type <expr>` | `:t <expr>` | Inspect inferred Hindley-Milner type (including units of measure). |
| `:ir <expr>` | — | Disassemble lowered 10-opcode Lambda IR. |
| `:quote <expr>` | — | Reify and format an `<@ expr @>` AST quotation. |
| `:fmt <expr>` | — | Pretty-print FML source via the Wadler layout engine. |
| `:bench <expr>` | — | Micro-benchmark an expression (`ns/op`, `steps/op`, `allocs/op`). |
| `:help` | `:h` | Show REPL command help. |
| `:quit` | `:q`, `exit` | Exit the REPL. |

---

## Aerospace Examples

All programs in [`examples/`](./examples/) follow an aerospace engineering theme (flight dynamics, orbital mechanics, propulsion, avionics telemetry, and corridor verification) and run identically on the VM (`./fml run`) and AOT native binaries (`./fml build`):

* [`examples/physics_units.fml`](./examples/physics_units.fml) — Zero-overhead `[<Measure>]` propulsion and LEO orbital mechanics (exhaust velocity, rocket thrust, Tsiolkovsky delta-v, circular orbital velocity, kinetic energy) with active patterns, lazy `Seq`, and Wadler `Format` wide-vs-narrow wrapping.
* [`examples/actor_pipeline.fml`](./examples/actor_pipeline.fml) — Stateful recursive `Mailbox` telemetry downlink aggregator actor with `ReplyChannel.Reply`, persistent AVL `Map`/`Set`, and concurrent `Async.Parallel` spacecraft ingest.
* [`examples/type_providers_and_quotations.fml`](./examples/type_providers_and_quotations.fml) — Compile-time `JsonProvider`, `CsvProvider`, and `EnvProvider` mission audit over [`service.json`](./examples/service.json), [`metrics.csv`](./examples/metrics.csv), and [`.env`](./examples/.env), SML parametric functors, `result` workflows, and symbolic quotation `Expr` simplification of aerodynamic drag formulas.
* [`examples/trajectory_frechet.fml`](./examples/trajectory_frechet.fml) — Discrete Fréchet distance dynamic-programming analyzer comparing planned and flown ENU flight tracks with units of measure, active-pattern corridor classification (`Nominal` / `Caution` / `Abort`), and self-checking assertions.
* [`examples/http_telemetry_kv.fml`](./examples/http_telemetry_kv.fml) — Self-testing concurrent HTTP JSON mission telemetry KV microservice with `let use Http.serve`, Regex route active patterns, mutable `Dict`, HMAC-SHA256 constant-time verification, `Http.request`/`getResult`, and `result { let! }`.
* [`examples/orbital_propellant_ledger.fml`](./examples/orbital_propellant_ledger.fml) — Unit-safe multi-stage propellant, mass, and delta-v risk ledger using `[<Measure>]` (`kg`/`m`/`s`/`N`), persistent AVL `Map`/`Set` snapshots, `{ r with ... }` record updates, `result { let! }`, and Wadler `Format` width 36 vs 80 comparison.
* [`examples/symbolic_flight_dynamics.fml`](./examples/symbolic_flight_dynamics.fml) — AST quotation (`<@ ... @>`) algebraic optimizer and symbolic differentiator over aerodynamic drag and ascent kinematics laws with `Quote.eval`/`toString`, Wadler AST diff formatting, and `Test.assertEq` equivalence checks.
* [`examples/csp_telemetry_pool.fml`](./examples/csp_telemetry_pool.fml) — Backpressured CSP downlink worker pool (`Chan.create`/`close`/`receiveOption`, `Chan.select` with `onReceive`/`onTimeout`, `Async.Start`) feeding a stateful `let rec` `Mailbox` flight-metrics actor with `ReplyChannel` and `Time.measureMs`.
* [`examples/functor_flight_recorder.fml`](./examples/functor_flight_recorder.fml) — SML-sealed generic flight-recorder event store and projection functor (`module type sig ... end`, opaque abstract `type t`, `functor (D: EVENT_DOMAIN) -> struct ... end`) instantiated for Propulsion Burn and Attitude/Guidance domains with persistent `Map`/`Set`.
* [`examples/flight_log_stream.fml`](./examples/flight_log_stream.fml) — Lazy pull-based flight-data log analyzer using `seq { yield; yield!; for }`, Regex partial active patterns, `option { let! }`, `Time.parseIso`/`formatIso`, `StringBuilder`, and temp `File` I/O with `try ... finally` cleanup.
* [`examples/guidance_expr_interpreter.fml`](./examples/guidance_expr_interpreter.fml) — Mutually recursive (`type ... and ...`, `let rec ... and ...`) guidance-law expression language, evaluator, and multi-width Wadler pretty-printer exercising array, OR, negative, `as`, and `&` patterns plus typed exceptions with `try ... with ... finally`.
* [`examples/typed_mission_audit.fml`](./examples/typed_mission_audit.fml) — Compile-time typed flight-ops and mission SLO auditor covering every field of [`service.json`](./examples/service.json), [`metrics.csv`](./examples/metrics.csv), and [`.env`](./examples/.env) via `JsonProvider`/`CsvProvider`/`EnvProvider`, `task { let!; use! }`, `Crypto.sha256` + Base64 attestation, and `result { let! }`.
* [`examples/multi_file_project/`](./examples/multi_file_project/fml.toml) — Multi-file `fml.toml` aerospace mission-planner CLI using dotted `open Domain.Propulsion` and `open Engine.MissionPlan`, cross-module `[<Measure>]`, `?optional` parameters, `Sys.args ()` (`-- --reserve 10`), `fml test src` suites, and standalone AOT compilation.
* [`examples/avionics_oop_pipeline.fml`](./examples/avionics_oop_pipeline.fml) — Hybrid FP + OOP avionics sensor-filter middleware pipeline combining `abstract member` interfaces, class `inherit` + `val mutable`, `{ new ISensorFilter with ... }` object expressions, `type System.Int32 with ...` extensions, `?cap` optional parameters, and `_` lambda shorthand.
* [`examples/core_suite_test.fml`](./examples/core_suite_test.fml) — Comprehensive aerospace unit and property test suite (`fml test examples/`) covering modules, functors, pattern matching, lambda shorthand, `struct ... end`, channels, classes, and type extensions.
* [`examples/exception_test.fml`](./examples/exception_test.fml) — Flight-envelope and sensor-fault exception test suite covering `match`, typed exceptions, `:?` type-test patterns, `failwith`, `try ... with ... finally`, and `let use` scoped disposal.
* [`examples/bench_suite.fml`](./examples/bench_suite.fml) — Aerospace benchmark suite (`fml bench examples/`) measuring RK4 two-body orbit propagation, Kepler-equation Newton-Raphson solving, and discrete Fréchet trajectory distance.
* [`examples/isentropic_area_mach.fml`](./examples/isentropic_area_mach.fml) — Isentropic area-Mach solver solving both subsonic (`M < 1`) and supersonic (`M > 1`) branches across the `M = 1` singularity via Brent's method and guarded Newton-Raphson, verified against NACA 1135 values.
* [`examples/nozzle_normal_shock.fml`](./examples/nozzle_normal_shock.fml) — Standing normal shock placement in an overexpanded converging-diverging nozzle coupling inner isentropic solvers and Rankine-Hugoniot jump relations inside an outer Brent loop with regime classification.
* [`examples/chemical_equilibrium_cea.fml`](./examples/chemical_equilibrium_cea.fml) — NASA CEA-style LOX/CH₄ high-temperature combustion chemical equilibrium (`CO2`, `CO`, `H2O`, `H2`, `O2`, `OH`) via 3D Gibbs free-energy minimization Newton-Raphson + outer enthalpy balance for adiabatic flame temperature `T_ad`.
* [`examples/shapiro_1d_nozzle_flow.fml`](./examples/shapiro_1d_nozzle_flow.fml) — Quasi-1D generalized Shapiro nozzle flow ODEs with simultaneous area change, Darcy friction, and heat addition using adaptive step-doubling RK4 and L'Hôpital `0/0` removable singularity crossing at `M = 1`.
* [`examples/solid_rocket_ballistics.fml`](./examples/solid_rocket_ballistics.fml) — Zero-dimensional solid rocket motor internal ballistics (Saint-Robert burn-rate law, star-perforated grain regression, ignition & tail-off) comparing explicit RK4 vs. stiff implicit Backward Euler against Klemmung theory.
* [`examples/gravity_turn_ascent.fml`](./examples/gravity_turn_ascent.fml) — Two-stage spherical-Earth gravity-turn launch ascent simulation with exponential atmosphere, transonic `Cd(M)` drag, staging, and shooting-method pitch-over optimization to horizontal LEO insertion.
* [`examples/moc_supersonic_nozzle.fml`](./examples/moc_supersonic_nozzle.fml) — 2D minimum-length supersonic nozzle contour (`M_e = 2.4`) via Method of Characteristics (`C+`/`C-` Mach-line mesh, Prandtl-Meyer expansion fan, wave-canceling wall contour).
* [`examples/sod_shock_tube_roe.fml`](./examples/sod_shock_tube_roe.fml) — 1D unsteady compressible Euler Sod shock tube solved with a MUSCL-minmod finite-volume Roe approximate Riemann solver (Harten entropy fix) verified against the exact analytical Riemann solution.
* [`examples/regen_cooling_cht.fml`](./examples/regen_cooling_cht.fml) — Counter-flow supercritical CH₄ regenerative cooling conjugate heat transfer solver combining Bartz hot-gas convection, 1D copper liner conduction, Peng-Robinson real-gas EOS, Dittus-Boelter coolant convection, and Darcy-Weisbach pressure drop.
* [`examples/turbopump_power_balance.fml`](./examples/turbopump_power_balance.fml) — Gas-generator cycle LOX/RP-1 turbopump steady-state power balance solving a coupled 5D nonlinear system (pump affinity curves, feed resistances, chamber choking, and turbine-to-pump shaft power) via damped Newton-Raphson across a 70%–109% throttle sweep.

---

## Testing and Benchmarks

1. Run `go vet` and the full test suite with the Go race detector:

```bash
go vet ./...
go test -race -v ./...
```

2. Run the zero-allocation lexer and string interner benchmarks:

```bash
go test -bench=. -benchmem ./internal/token ./internal/lexer ./cmd/fml
```

### Profile-Guided Optimization (PGO) & Local Builds

`cmd/fml/default.pgo` ships a representative CPU profile covering bytecode VM execution (`examples/bench_suite.fml`), the full compiler pipeline (`examples/physics_units.fml`), AOT Go codegen, and source formatting. Go 1.21+ applies it automatically (`-pgo=auto`) when building `./cmd/fml`:

```bash
# Default build (automatically uses cmd/fml/default.pgo)
go build -o fml ./cmd/fml

# Optional static, x86-64-v3 (AVX2/BMI2/FMA) local build
CGO_ENABLED=0 GOAMD64=v3 go build -pgo=auto -o fml ./cmd/fml

# Refresh cmd/fml/default.pgo after compiler/VM changes
go test -run=^$ -bench=BenchmarkW6F04PGOWorkload -benchtime=4s -pgo=off -cpuprofile=cmd/fml/default.pgo ./cmd/fml
```

---

## Repository Structure

```text
.
├── cmd/fml/                 # Standalone CLI entry point (`init`, `run`, `build`, `emit-go`, `check`, `fmt`, `doc`, `test`, `bench`, `lsp`, `repl`)
├── embed.go                 # Embedded `go.mod` and runtime packages used by portable `fml build` outside the repository tree
├── examples/                # End-to-end FML example programs, schemas, and `*_test.fml` suites
├── internal/
│   ├── token/               # 16-byte Token definitions and contiguous []byte StringTable interner
│   ├── ast/                 # 24-byte indexed AST Node and flat Arena allocator
│   ├── lexer/               # Zero-allocation state-machine lexer and off-side indentation stack
│   ├── parser/              # Recursive descent parser, Pratt expression parser, and dotted-path module loader
│   ├── project/             # Zero-dependency `fml.toml` manifest discovery, TOML parser, path-bounded dep/module resolution, and `fml init`
│   ├── types/               # Union-Find TypeArena, Algorithm W, Units of Measure, Functors, BaseDir-confined TypeProviders, Diagnostics
│   ├── ir/                  # 10-opcode flat IR, AST lowering, IRSwitch decision trees, multi-pass optimizer (`optimize.go`), and closure conversion
│   ├── codegen/             # Ahead-of-Time Go jump-table emitter, unboxed scalar specializer, and `-trimpath` binary builder
│   ├── repl/                # Interactive multiline REPL (`repl.go`), 19-capability JSON-RPC 2.0 LSP server (`lsp.go`, `lsp_ide.go`, `lsp_scope.go`), and file checker
│   ├── runtime/             # Default 12-byte Bytecode Compiler & Stack VM (`bytecode_compile.go`, `bytecode.go`), Value sum-type (`value.go`), and tree-walk fallback (`vm.go`)
│   └── stdlib/              # Map, Set, Dict, StringBuilder, List, Array, String, Option, Result, Seq, Format, Mailbox, Chan, Async, File, Json, Http, Quote, Regex, Math, Time, Sys, Crypto, Csv, Env, Test
├── STDLIB.md                # Standard Library Reference Manual
└── README.md                # Project overview, language tour, and CLI reference
```
