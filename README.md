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
4. **10-Opcode Flat IR and Decision-Tree Compiler (`internal/ir`, `internal/runtime`)**
   * The compiler lowers FML into 10 flat IR instructions, each 24 bytes in size.
   * The opcodes are `IRConst`, `IRVar`, `IRLet`, `IRFn`, `IRApp`, `IRSwitch`, `IRPrim`, `IRAlloc`, `IRLoad`, and `IRStore`.
   * It compiles `match ... with` expressions into grouped `IRSwitch` decision trees.
   * It analyzes free variables for flat closure conversion.
   * The tail-call-optimized Virtual Machine (`runtime.VM`) runs the IR with closed Go sum-type interfaces (`isValue()`).
5. **Standard Library (`internal/stdlib`)**
   * The standard library provides persistent AVL `Map` and `Set` structures that recycle nodes with `sync.Pool`.
   * It includes thread-safe mutable $O(1)$ `Dict` and `StringBuilder` types and lazy pull-based `Seq` generators.
   * It also provides Wadler `Format` pretty-printing, `Mailbox` actors, `Chan` channels with `Chan.select`, and `Async` workflows.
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
let accel = 9.8<m/s^2>
let force = mass * accel

let summary =
    Seq.init 6 (fn i -> i + 1)
    |> Seq.filter (fn n ->
        match n with
        | Even -> true
        | Odd -> false)
    |> Seq.map (fn n -> n * 10)
    |> Seq.sum

printfn "Force (N):"
printfn force
summary
```

3. Run the program with `./fml`:

```bash
./fml hello.fml
```

The program prints this output:

```text
Force (N):
122.5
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

let use content = File.openReader "config.json" // Dispose resource at scope exit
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
// Dotted module paths resolve to subdirectories first (Foo.Bar -> Foo/Bar.fml).
// The type checker raises an error if an opened module does not exist.
open MathUtils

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

# Run FML benchmark suites (measures ns/op, steps/op, and allocs/op)
./fml bench examples

# Start the JSON-RPC 2.0 Language Server Protocol server (UTF-16 positions, strict shutdown/exit lifecycle)
./fml lsp

# Start the interactive multiline REPL (:type, :ir, :quote, :fmt, :bench, :help, :quit)
./fml repl
```

> **Project manifests (`fml.toml`)**: Dependencies require a local relative `path` (version-only registry dependencies are rejected) bounded to at most one parent directory (`../sibling` within the workspace root; absolute paths and deeper `..` escapes are rejected). Unknown CLI flags are rejected with an error, `fml test` executes all discovered test files before returning a non-zero exit code on failure, and `fml fmt -w` writes atomically while preserving file permissions.

---

## Aerospace Examples

All programs in [`examples/`](./examples/) follow an aerospace engineering theme (flight dynamics, orbital mechanics, propulsion, avionics telemetry, and corridor verification) and run identically on the VM (`./fml run`) and AOT native binaries (`./fml build`):

* [`examples/physics_units.fml`](./examples/physics_units.fml) — Zero-overhead `[<Measure>]` propulsion and LEO orbital mechanics (exhaust velocity, rocket thrust, Tsiolkovsky delta-v, circular orbital velocity, kinetic energy) with active patterns, lazy `Seq`, and Wadler `Format` wide-vs-narrow wrapping.
* [`examples/actor_pipeline.fml`](./examples/actor_pipeline.fml) — Stateful recursive `Mailbox` telemetry downlink aggregator actor with `ReplyChannel.Reply`, persistent AVL `Map`/`Set`, and concurrent `Async.Parallel` spacecraft ingest.
* [`examples/type_providers_and_quotations.fml`](./examples/type_providers_and_quotations.fml) — Compile-time `JsonProvider`, `CsvProvider`, and `EnvProvider` mission audit over [`service.json`](./examples/service.json), [`metrics.csv`](./examples/metrics.csv), and [`.env`](./examples/.env), SML parametric functors, `result` workflows, and symbolic quotation `Expr` simplification of aerodynamic drag formulas.
* [`examples/trajectory_frechet.fml`](./examples/trajectory_frechet.fml) — Discrete Fréchet distance dynamic-programming analyzer comparing planned and flown ENU flight tracks with units of measure, active-pattern corridor classification (`Nominal` / `Caution` / `Abort`), and self-checking assertions.
* [`examples/core_suite_test.fml`](./examples/core_suite_test.fml) — Comprehensive aerospace unit and property test suite (`fml test examples/`) covering modules, functors, pattern matching, lambda shorthand, `struct ... end`, channels, classes, and type extensions.
* [`examples/exception_test.fml`](./examples/exception_test.fml) — Flight-envelope and sensor-fault exception test suite covering `match`, typed exceptions, `:?` type-test patterns, `failwith`, `try ... with ... finally`, and `let use` scoped disposal.
* [`examples/bench_suite.fml`](./examples/bench_suite.fml) — Aerospace benchmark suite (`fml bench examples/`) measuring RK4 two-body orbit propagation, Kepler-equation Newton-Raphson solving, and discrete Fréchet trajectory distance.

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
│   ├── types/               # Union-Find TypeArena, Algorithm W, Units of Measure, Functors, TypeProviders, Diagnostics
│   ├── ir/                  # 10-opcode flat IR, AST lowering, IRSwitch decision trees, optimizer, and closure conversion
│   ├── codegen/             # Ahead-of-Time Go jump-table emitter, unboxed scalar specializer, and `-trimpath` binary builder
│   ├── repl/                # Interactive multiline REPL, :type/:ir/:quote/:fmt/:bench inspectors, LSP server, and file checker
│   ├── runtime/             # Closed Value sum-type interface and tail-call-optimized VM
│   └── stdlib/              # Map, Set, Dict, StringBuilder, List, Array, String, Option, Result, Seq, Format, Mailbox, Chan, Async, File, Json, Http, Quote, Regex, Math, Time, Sys, Crypto, Csv, Env, Test
├── STDLIB.md                # Standard Library Reference Manual
└── README.md                # Project overview, language tour, and CLI reference
```
