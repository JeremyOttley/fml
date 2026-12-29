# FML Standard Library Manual (`stdlib`)

The FML standard library takes inspiration from OCaml `Stdlib`, the Standard ML Basis Library, and `FSharp.Core`. The `fml` binary registers every module in this manual in the global environment with zero external dependencies.

---

## Table of Contents

1. [Core Prelude Functions](#1-core-prelude-functions)
2. [`Map`: Persistent AVL Key-Value Maps](#2-map-persistent-avl-key-value-maps)
3. [`Set`: Persistent AVL Ordered Sets](#3-set-persistent-avl-ordered-sets)
4. [`Seq`: Lazy Pull-Based Sequences](#4-seq-lazy-pull-based-sequences)
5. [`Format`: Wadler Pretty-Printing Engine](#5-format-wadler-pretty-printing-engine)
6. [`Mailbox`: Erlang and F# Actor Concurrency](#6-mailbox-erlang-and-f-actor-concurrency)
7. [`File`: File System I/O and Scoped Resources](#7-file-file-system-io-and-scoped-resources)
8. [`Json`: Native JSON Serialization](#8-json-native-json-serialization)
9. [`Http`: Native HTTP Client & Server](#9-http-native-http-client--server)
10. [`option`, `result`, and `Quote`: Computation Builders and AST Quotations](#10-option-result-and-quote-computation-builders-and-ast-quotations)
11. [`List`, `Array`, `String`, `Option`, `Result`, `Regex`, `Math`, `Time`, `Sys`, `Crypto`, `Test`, `Csv`, and `Env`: Core & Utility Modules](#11-list-array-string-option-result-regex-math-time-sys-crypto-test-csv-and-env-core--utility-modules)
12. [`Async`, `async`, and `task`: Concurrent Goroutine Workflows](#12-async-async-and-task-concurrent-goroutine-workflows)
13. [`Dict`: Mutable O(1) Thread-Safe Hash Dictionaries](#13-dict-mutable-o1-thread-safe-hash-dictionaries)
14. [`StringBuilder`: Mutable Linear-Time String Assembly](#14-stringbuilder-mutable-linear-time-string-assembly)
15. [`Chan`: First-Class CSP Channels and `select` Multiplexing](#15-chan-first-class-csp-channels-and-select-multiplexing)
16. [`Lazy`: Thread-Safe Single-Evaluation Deferred Values](#16-lazy-thread-safe-single-evaluation-deferred-values)
17. [`Path`, `Process`, `Url`, and `Rand`: Systems & Scripting Modules](#17-path-process-url-and-rand-systems--scripting-modules)
18. [`Bytes`, `Deque`, and `PriorityQueue`: Binary Buffers & Persistent Data Structures](#18-bytes-deque-and-priorityqueue-binary-buffers--persistent-data-structures)

---

## 1. Core Prelude Functions

Every FML program can call these functions and constructors without a module prefix:

| Function / Constructor | Type Signature | Description |
| :--- | :--- | :--- |
| `id` | `'a -> 'a` | Returns the argument unchanged. |
| `ignore` | `'a -> unit` | Discards the argument and returns `()`. |
| `string` | `'a -> string` | Converts any value to its string representation. |
| `fst` | `'a * 'b -> 'a` | Returns the first element of a 2-tuple. |
| `snd` | `'a * 'b -> 'b` | Returns the second element of a 2-tuple. |
| `print` | `'a -> unit` | Formats and writes a value to standard output without a trailing newline. |
| `printfn` | `'a -> unit` | Formats and writes a single value to standard output with a trailing newline. Use `$"..."` string interpolation for formatted output. |
| `failwith` | `string -> 'a` | Raises a `Failure` exception with the given message string. |
| `Failure` | `string -> exn` | Built-in exception constructor raised by `failwith` and standard library runtime errors. |
| `Some` / `None` | `'a -> 'a option` / `'a option` | Built-in `Option` constructors. |
| `Ok` / `Error` | `'a -> Result<'a, 'e>` / `'e -> Result<'a, 'e>` | Built-in `Result` constructors. |

### Example

```fsharp
let telemetry = (408, "ISS altitude (km)")
let alt = fst telemetry
let label = snd telemetry
printfn label
printfn $"{label}: {alt}"
```

---

## 2. `Map`: Persistent AVL Key-Value Maps

**Implementation:** [`internal/stdlib/collections.go`](internal/stdlib/collections.go)

`Map` is an immutable, height-balanced AVL binary search tree. Its `sync.Pool` recycles only the transient intermediate nodes created during LR/RL double rotations while leaving shared persistent tree nodes GC-managed. `Map.add` returns a new map root in $O(\log N)$ time, sharing unchanged subtrees and keeping all earlier map bindings intact.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Map.empty` | `Map<'k, 'v>` | Returns an empty persistent map. |
| `Map.isEmpty` | `Map<'k, 'v> -> bool` | Returns `true` if the map has zero entries. |
| `Map.add` | `'k -> 'v -> Map<'k, 'v> -> Map<'k, 'v>` | Returns a new map with `(key, value)` inserted or updated. |
| `Map.remove` | `'k -> Map<'k, 'v> -> Map<'k, 'v>` | Returns a new map without `key` in $O(\log N)$ time. |
| `Map.find` | `'k -> Map<'k, 'v> -> 'v` | Finds `key` in $O(\log N)$ time. Raises a runtime error if `key` is absent. |
| `Map.tryFind` | `'k -> Map<'k, 'v> -> 'v option` | Finds `key` and returns `Some value`, or `None` if `key` is absent. |
| `Map.findKey` | `('k -> 'v -> bool) -> Map<'k, 'v> -> 'k` | Returns the first key matching `predicate`, or raises a runtime error if none matches. |
| `Map.tryFindKey` | `('k -> 'v -> bool) -> Map<'k, 'v> -> 'k option` | Returns `Some key` for the first entry matching `predicate`, or `None`. |
| `Map.containsKey` | `'k -> Map<'k, 'v> -> bool` | Returns `true` if `key` exists in the map, or `false` otherwise. |
| `Map.count` | `Map<'k, 'v> -> int` | Returns the total number of key-value pairs in the map. |
| `Map.keys` | `Map<'k, 'v> -> 'k list` | Returns all keys in ascending order as a list. |
| `Map.values` | `Map<'k, 'v> -> 'v list` | Returns all values in ascending key order as a list. |
| `Map.toList` | `Map<'k, 'v> -> ('k * 'v) list` | Converts all `(key, value)` pairs into a list ordered by ascending key. |
| `Map.ofList` | `('k * 'v) list -> Map<'k, 'v>` | Builds a persistent map from a list of `(key, value)` pairs. |
| `Map.map` | `('k -> 'v -> 'u) -> Map<'k, 'v> -> Map<'k, 'u>` | Applies a function to every `(key, value)` pair and returns a new map. |
| `Map.filter` | `('k -> 'v -> bool) -> Map<'k, 'v> -> Map<'k, 'v>` | Keeps only `(key, value)` pairs that satisfy the predicate. |
| `Map.fold` | `('s -> 'k -> 'v -> 's) -> 's -> Map<'k, 'v> -> 's` | Folds over `(key, value)` pairs in ascending key order. |
| `Map.exists` | `('k -> 'v -> bool) -> Map<'k, 'v> -> bool` | Returns `true` if at least one `(key, value)` pair satisfies `predicate`. |
| `Map.forall` | `('k -> 'v -> bool) -> Map<'k, 'v> -> bool` | Returns `true` if every `(key, value)` pair satisfies `predicate`. |
| `Map.partition` | `('k -> 'v -> bool) -> Map<'k, 'v> -> (Map<'k, 'v> * Map<'k, 'v>)` | Splits the map into `(matching, nonMatching)` persistent maps. |

### Example

```fsharp
let m0 = Map.empty
let m1 = Map.add "alice" 100 m0
let m2 = Map.add "bob" 200 m1
let m1Updated = Map.add "alice" 999 m2

// m1Updated does not change m1
let originalAlice = Map.find "alice" m1          // 100
let updatedAlice  = Map.find "alice" m1Updated   // 999

let lookupUnknown =
    match Map.tryFind "charlie" m2 with
    | Some score -> score
    | None -> 0
```

---

## 3. `Set`: Persistent AVL Ordered Sets

**Implementation:** [`internal/stdlib/collections.go`](internal/stdlib/collections.go)

`Set` is an immutable, height-balanced AVL tree that stores unique ordered elements in $O(\log N)$ time. Like `Map`, its `sync.Pool` recycles only transient intermediate nodes created during double rotations while leaving persistent tree nodes GC-managed.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Set.empty` | `Set<'a>` | Returns an empty persistent set. |
| `Set.isEmpty` | `Set<'a> -> bool` | Returns `true` if the set has zero elements. |
| `Set.add` | `'a -> Set<'a> -> Set<'a>` | Returns a new set that contains the element. |
| `Set.remove` | `'a -> Set<'a> -> Set<'a>` | Returns a new set without the element in $O(\log N)$ time. |
| `Set.contains` | `'a -> Set<'a> -> bool` | Returns `true` if the element is in the set. |
| `Set.count` | `Set<'a> -> int` | Returns the number of elements in the set. |
| `Set.union` | `Set<'a> -> Set<'a> -> Set<'a>` | Returns the union of two sets. |
| `Set.intersect` | `Set<'a> -> Set<'a> -> Set<'a>` | Returns the intersection of two sets. |
| `Set.diff` | `Set<'a> -> Set<'a> -> Set<'a>` | Returns elements in the first set that are absent from the second set. |
| `Set.isSubset` | `Set<'a> -> Set<'a> -> bool` | Returns `true` if every element of the first set exists in the second set. |
| `Set.isSuperset` | `Set<'a> -> Set<'a> -> bool` | Returns `true` if the first set contains every element of the second set. |
| `Set.toList` | `Set<'a> -> 'a list` | Converts the set into a list sorted in ascending order. |
| `Set.ofList` | `'a list -> Set<'a>` | Builds a persistent ordered set from a list. |
| `Set.map` | `('a -> 'b) -> Set<'a> -> Set<'b>` | Applies a function to each element and returns a new ordered set. |
| `Set.filter` | `('a -> bool) -> Set<'a> -> Set<'a>` | Keeps only elements that satisfy the predicate. |
| `Set.fold` | `('s -> 'a -> 's) -> 's -> Set<'a> -> 's` | Folds over set elements in ascending order. |
| `Set.exists` | `('a -> bool) -> Set<'a> -> bool` | Returns `true` if at least one element satisfies `predicate`. |
| `Set.forall` | `('a -> bool) -> Set<'a> -> bool` | Returns `true` if every element satisfies `predicate`. |
| `Set.partition` | `('a -> bool) -> Set<'a> -> (Set<'a> * Set<'a>)` | Splits the set into `(matching, nonMatching)` persistent sets. |
| `Set.minElement` | `Set<'a> -> 'a` | Returns the smallest element in the set, or raises a runtime error if empty. |
| `Set.maxElement` | `Set<'a> -> 'a` | Returns the largest element in the set, or raises a runtime error if empty. |

### Example

```fsharp
let s =
    Set.empty
    |> Set.add 10
    |> Set.add 20
    |> Set.add 10   // Duplicate ignored

let has20 = Set.contains 20 s   // true
let size  = Set.count s         // 2
```

---

## 4. `Seq`: Lazy Pull-Based Sequences

**Implementation:** [`internal/stdlib/seq.go`](internal/stdlib/seq.go)

`Seq` provides pull-based sequence iterators (`SeqIter` state machines). Functions such as `Seq.map`, `Seq.filter`, and `Seq.take` avoid intermediate list allocations. They also work on infinite streams from `Seq.initInfinite`.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Seq.empty` | `'a seq` | Returns an empty lazy sequence with zero elements. |
| `Seq.singleton` | `'a -> 'a seq` | Returns a lazy sequence containing a single element. |
| `Seq.delay` | `(unit -> 'a seq) -> 'a seq` | Defers sequence construction until iteration begins. |
| `Seq.ofList` | `'a list -> 'a seq` | Wraps an immutable list as a lazy pull-based sequence. |
| `Seq.ofSeq` | `'a -> 'b seq` | Coerces a `seq`, `list`, or `array` into a lazy pull-based sequence iterator. |
| `Seq.init` | `int -> (int -> 'a) -> 'a seq` | Creates a lazy sequence of `count` elements from `f index`. |
| `Seq.initInfinite` | `(int -> 'a) -> 'a seq` | Creates an unbounded lazy sequence `f 0, f 1, f 2, ...`. |
| `Seq.map` | `('a -> 'b) -> 'a seq -> 'b seq` | Applies `f` to each element lazily. |
| `Seq.collect` | `('a -> 'b seq) -> 'a seq -> 'b seq` | Maps each element to a sequence and concatenates the results lazily. |
| `Seq.filter` | `('a -> bool) -> 'a seq -> 'a seq` | Yields only elements that satisfy `predicate`. |
| `Seq.take` | `int -> 'a seq -> 'a seq` | Limits a sequence to at most `n` elements. |
| `Seq.skip` | `int -> 'a seq -> 'a seq` | Skips the first `n` elements of a sequence. |
| `Seq.takeWhile` | `('a -> bool) -> 'a seq -> 'a seq` | Yields elements while `predicate` returns `true`. |
| `Seq.append` | `'a seq -> 'a seq -> 'a seq` | Joins two sequences lazily. |
| `Seq.zip` | `'a seq -> 'b seq -> ('a * 'b) seq` | Pairs elements from two sequences until one sequence ends. |
| `Seq.forTo` | `int -> int -> int -> (int -> 'a seq) -> 'a seq` | Lazily generates and concatenates sequences across an integer range with `step`. |
| `Seq.whileLoop` | `(unit -> bool) -> (unit -> 'a seq) -> 'a seq` | Lazily repeats a sequence generator while `guard ()` returns `true`. |
| `Seq.fold` | `('s -> 'a -> 's) -> 's -> 'a seq -> 's` | Consumes the sequence and folds elements into an accumulator. |
| `Seq.toList` | `'a seq -> 'a list` | Converts a lazy sequence into an immutable singly-linked list. |
| `Seq.sum` | `'a seq -> 'a` | Consumes the sequence and returns the sum of its numeric elements (`int` or `float`; returns `0` for an empty sequence). |

### Example

```fsharp
// Sum the squares of the first 5 even natural numbers from an infinite stream
let total =
    Seq.initInfinite (fn i -> i)
    |> Seq.filter (fn x -> x % 2 == 0)
    |> Seq.map (fn x -> x * x)
    |> Seq.take 5
    |> Seq.sum      // 0 + 4 + 16 + 36 + 64 = 120
```

---

## 5. `Format`: Wadler Pretty-Printing Engine

**Implementation:** [`internal/stdlib/format.go`](internal/stdlib/format.go)

`Format` implements Philip Wadler's layout algorithm and follows OCaml `Format`. It builds algebraic layout documents (`Doc`). If a `Format.group` fits in the target width, it renders each inner `Format.line` as a space. If the group exceeds the target width, it breaks each `Format.line` into an indented newline.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Format.empty` | `Doc` | Returns an empty document node (`DocNil`). |
| `Format.line` | `Doc` | Returns a breakable newline (`' '` in flat mode, or `'\n'` plus indentation in break mode). |
| `Format.text` / `Format.doc` | `string -> Doc` | Returns a literal text node. |
| `Format.cat` / `Format.concat` | `Doc -> Doc -> Doc` | Joins two documents in order. |
| `Format.nest` | `int -> Doc -> Doc` | Increases indentation for breaks inside `Doc` by `n` columns. |
| `Format.group` | `Doc -> Doc` | Flattens a sub-document onto one line if it fits the remaining page width. |
| `Format.pretty` | `int -> Doc -> string` | Renders `Doc` for a maximum column width of `maxWidth`. |

### Example

```fsharp
let header = Format.text "begin"
let body   = Format.nest 4 (Format.cat Format.line (Format.text "let x = 42"))
let footer = Format.cat Format.line (Format.text "end")
let doc    = Format.group (Format.cat (Format.cat header body) footer)

let oneLine   = Format.pretty 80 doc   // "begin let x = 42 end"
let multiLine = Format.pretty 12 doc   // "begin\n    let x = 42\nend"
```

---

## 6. `Mailbox`: Erlang and F# Actor Concurrency

**Implementation:** [`internal/stdlib/mailbox.go`](internal/stdlib/mailbox.go)

`Mailbox` implements the F# `MailboxProcessor` actor model on Go goroutines and a **256-slot buffered channel** (`sync.Pool` recycles message envelopes). Each actor runs with an isolated VM state snapshot for race-free execution.

* **Backpressure**: `Mailbox.Post` enqueues onto the 256-slot buffer without blocking while capacity is available, and **blocks with backpressure** once the 256-slot inbox is full until the actor consumes a message, stops, or the VM context is cancelled.
* **Lifecycle, `Stop`, errors, and cancellation**: Actors implement `DisposableVal`, so `use` or `let use` calls `Stop()` at scope exit. Returning from the actor body or panicking also stops the actor and records any exit error or recovered panic. Subsequent `Mailbox.Post`, `Mailbox.Receive`, and `Mailbox.PostAndAsyncReply` calls on a stopped or exited actor fail immediately with `mailbox actor stopped` (wrapping any recorded actor error/panic). `PostAndAsyncReply` still delivers a reply if the actor exits immediately after replying, or unblocks with `mailbox actor stopped` if the actor stops without replying. All blocking mailbox operations respect VM context cancellation (`--timeout`).
* **One-shot replies**: `ReplyChannel.Reply` delivers at most one reply per request (`sync.Once`); additional replies on the same channel are no-ops.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Mailbox.Start` | `(Mailbox -> 'a) -> Mailbox` | Starts a background actor goroutine running the message-loop function and returns a disposable `Mailbox` handle. |
| `Mailbox.Post` | `Mailbox -> 'a -> unit` | Enqueues a fire-and-forget message into the 256-slot actor inbox, blocking with backpressure when full until space opens, the actor stops, or the VM context cancels. |
| `Mailbox.Receive` | `Mailbox -> 'a` | Blocks the actor until the next message arrives, the actor stops, or the VM context cancels. Returns `(msg, replyFn)` for `PostAndAsyncReply`. |
| `Mailbox.PostAndAsyncReply` | `Mailbox -> 'a -> 'b` | Sends a message with a one-shot reply channel and waits for the reply (or fails immediately if the actor stops without replying or the VM context cancels). |
| `ReplyChannel.Reply` | `('a -> unit) -> 'a -> unit` | Sends a one-shot reply value through a `Mailbox.PostAndAsyncReply` reply function. |

### Example

```fsharp
let use telemetryActor = Mailbox.Start (fn inbox ->
    let d1 = Mailbox.Receive inbox
    let d2 = Mailbox.Receive inbox
    let req = Mailbox.Receive inbox
    let finalDelta = fst req
    let reply = snd req
    ReplyChannel.Reply reply (d1 + d2 + finalDelta)
)

Mailbox.Post telemetryActor 10
Mailbox.Post telemetryActor 25
let total = Mailbox.PostAndAsyncReply telemetryActor 7   // 42
```

---

## 7. `File`: File System I/O and Scoped Resources

**Implementation:** [`internal/stdlib/io_net_json.go`](internal/stdlib/io_net_json.go)

`File` exposes Go `os` and `io` file operations to FML. `File.openReader` returns a disposable string value that works with `use` and `let use` bindings.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `File.readText` | `string -> string` | Reads the entire file at `path` into a UTF-8 string. |
| `File.writeText` | `string -> string -> unit` | Writes `content` to `path` with permissions `0600`. |
| `File.appendText` | `string -> string -> unit` | Appends `content` to `path` (creating the file if needed with mode `0600`). |
| `File.delete` | `string -> unit` | Removes the file or empty directory at `path`. |
| `File.readDir` | `string -> string list` | Returns the sorted entry names inside directory `path`. |
| `File.readLines` | `string -> string list` | Reads `path` and splits its contents into a list of lines. |
| `File.exists` | `string -> bool` | Returns `true` if `path` exists on disk. |
| `File.openReader` | `string -> string` | Reads the file text at `path`, closes the OS file descriptor immediately, and returns a disposable string compatible with `use` and `let use`. |

### Example

```fsharp
File.writeText "/tmp/notes.txt" "hello from FML"

if File.exists "/tmp/notes.txt" then
    let use text = File.openReader "/tmp/notes.txt"
    printfn text
else
    ()
```

---

## 8. `Json`: Native JSON Serialization

**Implementation:** [`internal/stdlib/io_net_json.go`](internal/stdlib/io_net_json.go)

`Json` connects FML values (`RecordVal`, `ListVal`, `ArrayVal`, `TupleVal`, `IntVal`, `FloatVal`, `BoolVal`, `StringVal`, `UnitVal`) to Go `encoding/json`.

* **Encoding (`Json.encode`):** FML records encode to JSON objects (`{...}`). Lists, arrays, and tuples encode to JSON arrays (`[...]`). Primitives encode to their JSON equivalents.
* **Decoding (`Json.decode`):** JSON objects decode to FML records that support dot notation (`obj.Field`). JSON arrays decode to FML lists. Numbers keep 64-bit precision through `json.Number`.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Json.encode` | `'a -> string` | Encodes an FML value into a compact JSON string. |
| `Json.decode` | `string -> 'b` | Parses a JSON string into FML records, lists, and primitives. |
| `Json.tryDecode` | `string -> Result<'b, string>` | Parses a JSON string into `Ok value`, or `Error msg` on invalid input. |

### Example

```fsharp
type ServerConfig = { Host: string; Port: int }

let cfg = { Host = "127.0.0.1"; Port = 9000 }
let raw = Json.encode cfg              // "{\"Host\":\"127.0.0.1\",\"Port\":9000}"
let parsed = Json.decode raw
let port = parsed.Port                 // 9000
```

---

## 9. `Http`: Native HTTP Client & Server

**Implementation:** [`internal/stdlib/io_net_json.go`](internal/stdlib/io_net_json.go)

`Http` exposes the Go `net/http` client and server for synchronous HTTP requests and local HTTP handlers.

* **Polymorphic handler signature & runtime contract**: Both `Http.serve` and `Http.serveOnce` have polymorphic handler type `'a -> 'b`. At runtime the server invokes the handler with a request record `{ Method: string; Path: string; Body: string }` (request bodies are capped at 64 MiB; oversized bodies receive `413 Request Entity Too Large`). Returning a record `{ Status: int; Body: string }` sets the HTTP status code and body; returning a `string` (or any other value) responds with `200 OK` and its string representation.
* **Status code validation**: When returning a response record, `Status` must be in `[100, 999]`; out-of-range status codes respond with `500 Internal Server Error`.
* **Context propagation & worker isolation**: Each request runs in an isolated worker VM clone whose context derives from both the incoming HTTP `r.Context()` and the parent VM context (`--timeout`), so client disconnects or VM cancellation abort in-flight handlers cleanly.
* **Stoppable `DisposableVal` handles**: Both `Http.serve` (returning `{ url: string; stop: unit -> unit }`) and `Http.serveOnce` (returning the bound URL `string`) return `DisposableVal` handles that shut down gracefully on `let use` scope exit or parent VM cancellation; `Http.serve` also provides explicit `srv.stop ()`.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Http.get` | `string -> string` | Sends an HTTP `GET` request to `url` (30s timeout, 64 MiB max body) and returns the response body. |
| `Http.getResult` | `string -> Result<string, string>` | Sends an HTTP `GET` request and returns `Ok body`, or `Error msg` on transport error or HTTP status ≥ 400. |
| `Http.post` | `string -> string -> string -> string` | Sends an HTTP `POST` to `url` with `contentType` and `body`, then returns the response body. |
| `Http.request` | `string -> string -> string -> string -> Result<string, string>` | Sends an HTTP request with custom `method`, `url`, `contentType`, and `body`, returning `Ok body` or `Error msg` (including HTTP status ≥ 400). |
| `Http.serveOnce` | `string -> ('a -> 'b) -> string` | Binds a local TCP listener on `addr`, serves a single request through the polymorphic handler, shuts down automatically, and returns a disposable URL string handle. |
| `Http.serve` | `string -> ('a -> 'b) -> { url: string; stop: unit -> unit }` | Starts a persistent HTTP server on `addr` and returns a disposable `{ url; stop }` handle supporting both `let use` scope-exit shutdown and explicit `srv.stop ()`. |

### Example

```fsharp
let use srv = Http.serve "127.0.0.1:0" (fn req ->
    if req.Path == "/health" then
        { Status = 200; Body = "ok" }
    else
        { Status = 404; Body = "not found" }
)

let body = Http.get $"{srv.url}/health"
printfn body
srv.stop ()
```

---

## 10. `option`, `result`, and `Quote`: Computation Builders and AST Quotations

**Implementation:** [`internal/stdlib/comp_quote.go`](internal/stdlib/comp_quote.go)

FML desugars `builder { let! x = m; return expr }` into calls to `builder.Bind`, `builder.Return`, `builder.ReturnFrom`, `builder.Zero`, and `builder.Delay`. FML supports built-in (`option`, `result`, `async`, `task`) and user-defined builder records. See [Section 12](#12-async-async-and-task-concurrent-goroutine-workflows) for the `async` and `task` builder modules.

Code quotations `<@ expr @>` convert FML expressions into the built-in `Expr` algebraic data type. The registered constructors are `QInt`, `QFloat`, `QBool`, `QString`, `QVar`, `QInfix`, `QApp`, `QLambda`, `QLet`, and `QUnit` (the runtime evaluator also handles `QIf`, `QUnary`, `QTuple`, and `QList`).

* **`Quote.eval` sandboxing**: `Quote.eval` blocks access to privileged I/O, network, OS, and concurrency globals (`File`, `Http`, `Sys`, `Env`, `Net`, `Process`, `OS`, `IO`, `Async`, `Chan`, `Mailbox`, `ReplyChannel`, `async`, `task`, `print`, `printfn`, `Time.sleepMs`), caps evaluation recursion depth at 256, and honors VM context cancellation (`--timeout`).

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `option.Bind` | `'a option -> ('a -> 'b option) -> 'b option` | Runs monadic bind over `Some` and `None` with short-circuiting. |
| `option.Return` | `'a -> 'a option` | Wraps a value in `Some`. |
| `option.ReturnFrom` | `'a option -> 'a option` | Returns an existing option value directly for `return!`. |
| `option.Zero` | `unit -> 'a option` | Returns `None` for empty branches inside an `option { ... }` block. |
| `result.Bind` | `Result<'a, 'e> -> ('a -> Result<'b, 'e>) -> Result<'b, 'e>` | Runs monadic bind over `Ok` and `Error` with short-circuiting. |
| `result.Return` | `'a -> Result<'a, 'e>` | Wraps a value in `Ok`. |
| `result.ReturnFrom` | `Result<'a, 'e> -> Result<'a, 'e>` | Returns an existing result value directly for `return!`. |
| `result.Zero` | `unit -> Result<unit, 'e>` | Returns `Ok ()` for empty branches inside a `result { ... }` block. |
| `Quote.toString` | `Expr -> string` | Formats a quoted `Expr` AST into FML syntax. |
| `Quote.eval` | `Expr -> 'a` | Evaluates a quoted `Expr` AST inside the quotation sandbox (max depth 256, privileged globals denied). |

### Example

```fsharp
let safeDiv a b = if b == 0 then Error "division by zero" else Ok (a / b)

let stageRatio = result {
    let! q = safeDiv 100 4
    return q + 5
}

let dragExpr = <@ (2 * 25) + 10 @>
let dragCode = Quote.toString dragExpr   // "((2 * 25) + 10)"
let dragVal  = Quote.eval dragExpr       // 60
```

---

## 11. `List`, `Array`, `String`, `Option`, `Result`, `Regex`, `Math`, `Time`, `Sys`, `Crypto`, `Test`, `Csv`, and `Env`: Core & Utility Modules

**Implementations:** [`internal/stdlib/combinators.go`](internal/stdlib/combinators.go) (`List`, `Array`, `String`, `Option`, `Result`, `Regex`, `Math`, `Time`, `Sys`, `Crypto`, `Test`) and [`internal/stdlib/io_net_json.go`](internal/stdlib/io_net_json.go) (`Csv`, `Env`).

### 11.1 `List` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `List.empty` | `'a list` | The empty immutable list `[]`. |
| `List.isEmpty` | `'a list -> bool` | Returns `true` if the list has zero elements. |
| `List.length` | `'a list -> int` | Returns the number of elements in the list. |
| `List.head` | `'a list -> 'a` | Returns the first element, or raises a runtime error on an empty list. |
| `List.tail` | `'a list -> 'a list` | Returns all elements after the head, or raises a runtime error on an empty list. |
| `List.rev` | `'a list -> 'a list` | Returns a new list with elements in reverse order. |
| `List.map` | `('a -> 'b) -> 'a list -> 'b list` | Applies `f` to every element and returns the resulting list. |
| `List.filter` | `('a -> bool) -> 'a list -> 'a list` | Returns a list containing only elements satisfying `predicate`. |
| `List.fold` | `('s -> 'a -> 's) -> 's -> 'a list -> 's` | Left-folds elements with `folder` starting from `state`. |
| `List.reduce` | `('a -> 'a -> 'a) -> 'a list -> 'a` | Left-folds a non-empty list using the first element as the initial state; errors if empty. |
| `List.sortBy` | `('a -> 'k) -> 'a list -> 'a list` | Returns a stably sorted list ordered by ascending projected key `proj x`. |
| `List.sum` | `'a list -> 'a` | Returns the sum of numeric (`int` or `float`) elements, or `0` if empty. |
| `List.tryFind` | `('a -> bool) -> 'a list -> 'a option` | Returns `Some x` for the first element matching `predicate`, or `None`. |
| `List.exists` | `('a -> bool) -> 'a list -> bool` | Returns `true` if at least one element satisfies `predicate`. |
| `List.forall` | `('a -> bool) -> 'a list -> bool` | Returns `true` if every element satisfies `predicate`. |
| `List.zip` | `'a list -> 'b list -> ('a * 'b) list` | Pairs corresponding elements of two lists up to the length of the shorter list. |
| `List.partition` | `('a -> bool) -> 'a list -> ('a list * 'a list)` | Splits the list into `(matching, nonMatching)` lists preserving relative order. |
| `List.choose` | `('a -> 'b option) -> 'a list -> 'b list` | Maps each element with `chooser` and keeps unwrapped `Some` results. |
| `List.collect` | `('a -> 'b list) -> 'a list -> 'b list` | Maps each element to a list and concatenates all results (`flatMap`). |
| `List.init` | `int -> (int -> 'a) -> 'a list` | Builds a list of `count` elements from `f 0, f 1, ..., f (count - 1)`. |
| `List.distinct` | `'a list -> 'a list` | Removes duplicate elements by structural equality while preserving first-seen order. |
| `List.distinctBy` | `('a -> 'k) -> 'a list -> 'a list` | Keeps the first element for each distinct projected key `proj x`. |
| `List.groupBy` | `('a -> 'k) -> 'a list -> ('k * 'a list) list` | Groups elements by projected key `proj x` in first-seen key order. |
| `List.chunkBySize` | `int -> 'a list -> 'a list list` | Splits the list into consecutive chunks of at most `size` elements (`size > 0`). |
| `List.windowed` | `int -> 'a list -> 'a list list` | Returns sliding windows of length `size` (`size > 0`), or `[]` if shorter than `size`. |

### 11.2 `Array` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Array.length` | `'a array -> int` | Returns the number of elements in the array. |
| `Array.get` | `'a array -> int -> 'a` | Returns the element at `index`, or raises an out-of-bounds runtime error. |
| `Array.set` | `'a array -> int -> 'a -> unit` | Updates the element at `index` in place (thread-safe), or raises an out-of-bounds error. |
| `Array.map` | `('a -> 'b) -> 'a array -> 'b array` | Applies `f` to every element and returns a new array. |
| `Array.filter` | `('a -> bool) -> 'a array -> 'a array` | Returns a new array containing only elements satisfying `predicate`. |
| `Array.fold` | `('s -> 'a -> 's) -> 's -> 'a array -> 's` | Left-folds array elements with `folder` starting from `state`. |
| `Array.ofList` | `'a list -> 'a array` | Copies a list into a new array. |
| `Array.toList` | `'a array -> 'a list` | Copies an array snapshot into an immutable list. |
| `Array.init` | `int -> (int -> 'a) -> 'a array` | Allocates an array of `count` elements populated via `f index`. |
| `Array.find` | `('a -> bool) -> 'a array -> 'a` | Returns the first element matching `predicate`, or raises a runtime error if none matches. |
| `Array.tryFind` | `('a -> bool) -> 'a array -> 'a option` | Returns `Some x` for the first element matching `predicate`, or `None`. |
| `Array.exists` | `('a -> bool) -> 'a array -> bool` | Returns `true` if at least one element satisfies `predicate`. |
| `Array.forall` | `('a -> bool) -> 'a array -> bool` | Returns `true` if every element satisfies `predicate`. |
| `Array.sort` | `'a array -> 'a array` | Returns a new stably sorted array in ascending structural order. |
| `Array.sortBy` | `('a -> 'k) -> 'a array -> 'a array` | Returns a new stably sorted array ordered by ascending projected key `proj x`. |
| `Array.rev` | `'a array -> 'a array` | Returns a new array with elements in reverse order. |
| `Array.append` | `'a array -> 'a array -> 'a array` | Returns a new array concatenating the elements of both arrays. |
| `Array.sub` | `'a array -> int -> int -> 'a array` | Returns a slice copy starting at `start` with `count` elements; validates bounds. |

### 11.3 `String` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `String.length` | `string -> int` | Returns the UTF-8 rune count of the string. |
| `String.isEmpty` | `string -> bool` | Returns `true` if the string has zero length. |
| `String.trim` | `string -> string` | Removes leading and trailing Unicode whitespace. |
| `String.split` | `string -> string -> string list` | Splits `str` on every occurrence of `sep`. |
| `String.lines` | `string -> string list` | Normalizes `\r\n` to `\n` and splits `str` into lines (`[]` for `""`). |
| `String.join` | `string -> string list -> string` | Joins a list of strings with `sep` between elements. |
| `String.contains` | `string -> string -> bool` | Returns `true` if `sub` occurs inside `str`. |
| `String.toUpper` | `string -> string` | Converts all Unicode letters in `str` to uppercase. |
| `String.toLower` | `string -> string` | Converts all Unicode letters in `str` to lowercase. |
| `String.startsWith` | `string -> string -> bool` | Returns `true` if `str` starts with `prefix`. |
| `String.endsWith` | `string -> string -> bool` | Returns `true` if `str` ends with `suffix`. |
| `String.replace` | `string -> string -> string -> string` | Replaces all occurrences of `oldSub` with `newSub` in `str`. |
| `String.indexOf` | `string -> string -> int` | Returns the 0-based rune index of the first occurrence of `sub` in `str`, or `-1`. |
| `String.lastIndexOf` | `string -> string -> int` | Returns the 0-based rune index of the last occurrence of `sub` in `str`, or `-1`. |
| `String.substring` | `int -> int -> string -> string` | Extracts up to `length` runes starting at rune index `start` (clamped safely to bounds). |
| `String.padLeft` | `int -> string -> string -> string` | Left-pads `str` to rune width `width` using the first rune of `padStr` (defaults to space). |
| `String.padRight` | `int -> string -> string -> string` | Right-pads `str` to rune width `width` using the first rune of `padStr` (defaults to space). |
| `String.repeat` | `int -> string -> string` | Repeats `str` `count` times (returns `""` if `count <= 0`; enforces maximum output cap). |
| `String.rev` | `string -> string` | Reverses the string by Unicode runes. |
| `String.exists` | `(string -> bool) -> string -> bool` | Returns `true` if `predicate` holds for at least one single-rune string in `str`. |
| `String.forall` | `(string -> bool) -> string -> bool` | Returns `true` if `predicate` holds for every single-rune string in `str`. |

### 11.4 `Option` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Option.isSome` | `'a option -> bool` | Returns `true` for `Some _`, `false` for `None`. |
| `Option.isNone` | `'a option -> bool` | Returns `true` for `None`, `false` for `Some _`. |
| `Option.get` | `'a option -> 'a` | Unwraps `Some x`, or raises a runtime error for `None`. |
| `Option.defaultValue` | `'a -> 'a option -> 'a` | Returns `x` for `Some x`, or `fallback` for `None`. |
| `Option.map` | `('a -> 'b) -> 'a option -> 'b option` | Transforms `Some x` into `Some (f x)`, leaving `None` unchanged. |
| `Option.bind` | `('a -> 'b option) -> 'a option -> 'b option` | Applies `f` to `Some x`, returning `None` unchanged. |
| `Option.filter` | `('a -> bool) -> 'a option -> 'a option` | Keeps `Some x` if `predicate x` is `true`, otherwise returns `None`. |
| `Option.orElse` | `'a option -> 'a option -> 'a option` | Returns the second argument when it is `Some _`, otherwise returns the first (`fallback`) option. |
| `Option.toList` | `'a option -> 'a list` | Converts `Some x` to `[x]` and `None` to `[]`. |
| `Option.toResult` | `'e -> 'a option -> Result<'a, 'e>` | Converts `Some x` to `Ok x` and `None` to `Error errVal`. |

### 11.5 `Result` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Result.isOk` | `Result<'a, 'e> -> bool` | Returns `true` for `Ok _`, `false` for `Error _`. |
| `Result.isError` | `Result<'a, 'e> -> bool` | Returns `true` for `Error _`, `false` for `Ok _`. |
| `Result.defaultValue` | `'a -> Result<'a, 'e> -> 'a` | Returns `x` for `Ok x`, or `fallback` for `Error _`. |
| `Result.map` | `('a -> 'b) -> Result<'a, 'e> -> Result<'b, 'e>` | Transforms `Ok x` into `Ok (f x)`, leaving `Error e` unchanged. |
| `Result.mapError` | `('e -> 'f) -> Result<'a, 'e> -> Result<'a, 'f>` | Transforms `Error e` into `Error (f e)`, leaving `Ok x` unchanged. |
| `Result.bind` | `('a -> Result<'b, 'e>) -> Result<'a, 'e> -> Result<'b, 'e>` | Applies `f` to `Ok x`, propagating `Error e` unchanged. |
| `Result.toOption` | `Result<'a, 'e> -> 'a option` | Converts `Ok x` to `Some x` and `Error _` to `None`. |
| `Result.orElse` | `Result<'a, 'e> -> Result<'a, 'e> -> Result<'a, 'e>` | Returns the second argument when it is `Ok _`, otherwise returns the first (`fallback`) result. |

### 11.6 `Regex` ([`combinators.go`](internal/stdlib/combinators.go))

Uses Go RE2 (`regexp`) with a bounded 1024-entry compiled pattern cache.

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Regex.isMatch` | `string -> string -> bool` | Returns `true` if `pattern` matches anywhere in `input`. |
| `Regex.find` | `string -> string -> string option` | Returns `Some match` for the first match of `pattern` in `input`, or `None`. |
| `Regex.findAll` | `string -> string -> string list` | Returns all non-overlapping matches of `pattern` in `input`. |
| `Regex.replace` | `string -> string -> string -> string` | Replaces all matches of `pattern` in `input` with `replacement`. |
| `Regex.split` | `string -> string -> string list` | Splits `input` around matches of `pattern`. |
| `Regex.groups` | `string -> string -> string list option` | Returns `Some captureGroups` (excluding full match group 0) for the first match, or `None`. |

### 11.7 `Math` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Math.pi` | `float` | The mathematical constant $\pi$ (`3.141592653589793`). |
| `Math.abs` | `'a -> 'a` | Returns the absolute value of an `int` or `float` (errors on `MinInt64` overflow). |
| `Math.min` | `'a -> 'a -> 'a` | Returns the smaller of two comparable values. |
| `Math.max` | `'a -> 'a -> 'a` | Returns the larger of two comparable values. |
| `Math.sqrt` | `float -> float` | Returns the square root $\sqrt{x}$. |
| `Math.pow` | `float -> float -> float` | Returns $x^y$. |
| `Math.sin` | `float -> float` | Returns the sine of `x` (radians). |
| `Math.cos` | `float -> float` | Returns the cosine of `x` (radians). |
| `Math.floor` | `float -> float` | Returns the greatest integer value $\le x$ as a `float`. |
| `Math.ceil` | `float -> float` | Returns the least integer value $\ge x$ as a `float`. |
| `Math.round` | `float -> float` | Rounds `x` to the nearest integer (ties away from zero) as a `float`. |

### 11.8 `Time` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Time.nowUnixMs` | `unit -> int` | Returns the current UTC Unix timestamp in milliseconds. |
| `Time.nowMs` | `unit -> int` | Alias for `Time.nowUnixMs`. |
| `Time.nowIso` | `unit -> string` | Returns the current UTC timestamp formatted as RFC 3339 (`YYYY-MM-DDTHH:MM:SSZ`). |
| `Time.sleepMs` | `int -> unit` | Sleeps for `ms` milliseconds, aborting early on VM context cancellation (`--timeout`). |
| `Time.measureMs` | `(unit -> 'a) -> ('a * int)` | Invokes `thunk ()` and returns `(result, elapsedMs)`. |
| `Time.parseIso` | `string -> Result<int, string>` | Parses an RFC 3339 / RFC 3339 Nano timestamp into `Ok unixMs`, or `Error msg`. |
| `Time.formatIso` | `int -> string` | Formats a Unix millisecond timestamp as a UTC RFC 3339 string. |

### 11.9 `Sys` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Sys.args` | `unit -> string list` | Returns CLI program arguments (those passed after `--` to `fml run` / `fml <file>`, or process args). |
| `Sys.getenv` | `string -> string option` | Looks up environment variable `key`, returning `Some value` or `None`. |
| `Sys.setenv` | `string -> string -> unit` | Sets environment variable `key` to `value`. |
| `Sys.cwd` | `unit -> string` | Returns the current working directory path. |
| `Sys.fileExists` | `string -> bool` | Returns `true` if `path` exists on disk. |

### 11.10 `Crypto` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Crypto.sha256` | `string -> string` | Returns the lowercase hex SHA-256 digest of `msg`. |
| `Crypto.hmacSha256` | `string -> string -> string` | Computes the lowercase hex HMAC-SHA256 of `msg` using `key`. |
| `Crypto.base64Encode` | `string -> string` | Encodes `msg` using standard Base64. |
| `Crypto.base64Decode` | `string -> Result<string, string>` | Decodes standard Base64 into `Ok decoded`, or `Error msg`. |
| `Crypto.uuid4` | `unit -> string` | Generates a cryptographically random RFC 4122 version 4 UUID string. |
| `Crypto.randomBytesHex` | `int -> string` | Generates `n` cryptographically random bytes encoded as lowercase hex (capped safely). |
| `Crypto.constantTimeEq` | `string -> string -> bool` | Compares two strings in constant time via `hmac.Equal`. |

### 11.11 `Test` ([`combinators.go`](internal/stdlib/combinators.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Test.assert` | `string -> bool -> unit` | Succeeds if `cond` is `true`, otherwise fails with `assertion failed [<label>]`. |
| `Test.assertEq` | `string -> 'a -> 'a -> unit` | Checks structural equality between `expected` and `actual`, failing with details on mismatch. |
| `Test.forall` | `string -> 'a list -> ('a -> bool) -> unit` | Property check: verifies `predicate` holds for every sample in `inputs`, reporting the first counterexample on failure. |

### 11.12 `Csv` ([`io_net_json.go`](internal/stdlib/io_net_json.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Csv.decode` | `string -> 'a list` | Parses CSV text with a header row into a list of typed scalar records (`bool`, `int`, `float`, `string`). Backs `CsvProvider<"file.csv">` (compile-time provider paths are confined to `BaseDir`). |

### 11.13 `Env` ([`io_net_json.go`](internal/stdlib/io_net_json.go))

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Env.decode` | `string -> 'a` | Parses `.env` `KEY=VALUE` lines (supporting `#` comments, `export` prefix, quotes, and scalar inference) into a record. Backs `EnvProvider<".env">` (compile-time provider paths are confined to `BaseDir`). |

### Example

```fsharp
let readings = [120; 135; 120; 150; 135]
let uniqueSorted =
    readings
    |> List.distinct
    |> List.sortBy (fn x -> x)

let digest = Crypto.sha256 "orbital-check"
Test.assertEq "unique count" 3 (List.length uniqueSorted)
Test.assert "sha256 hex len" (String.length digest == 64)
```

---

## 12. `Async`, `async`, and `task`: Concurrent Goroutine Workflows

**Implementation:** [`internal/stdlib/async.go`](internal/stdlib/async.go)

`Async` runs lazy `Async<'a>` workflows on Go goroutines with isolated worker VM snapshots. Both `async { ... }` and `task { ... }` computation expressions statically infer as `Async<'a>` (supporting `let!`, `do!`, `use!`, `return`, `return!`, and explicit `Async<'a>` type annotations).

* **Fail-fast cancellation (`Async.Parallel`)**: Spawns one isolated worker VM per workflow under a shared cancellable child context; the first error or recovered panic cancels sibling workflows and propagates the error, while successful runs return results in input order.
* **Cancellation & background safety**: `Async.Sleep` aborts early on VM context cancellation (`--timeout`). `Async.Start` requires `Async<unit>` and recovers background panics or errors to `stderr`.

### `Async` Module Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Async.RunSynchronously` | `Async<'a> -> 'a` | Runs an `Async<'a>` workflow on the current goroutine and returns its unwrapped result. |
| `Async.Parallel` | `Async<'a> list -> Async<'a list>` | Runs a list of `Async<'a>` workflows concurrently in isolated goroutines with fail-fast group cancellation and collects results in input order. |
| `Async.Sleep` | `int -> Async<unit>` | Lazily pauses the current workflow for `ms` milliseconds, honoring VM context cancellation. |
| `Async.Start` | `Async<unit> -> unit` | Starts an `Async<unit>` workflow in a background goroutine (logging any error or recovered panic to `stderr`) and returns `()` immediately. |
| `Async.Return` | `'a -> Async<'a>` | Wraps a value in a lazy `Async<'a>` workflow. |

### `async` and `task` Computation Builder Modules

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `async.Bind` | `Async<'a> -> ('a -> Async<'b>) -> Async<'b>` | Evaluates an `Async<'a>` workflow and passes its unwrapped result to the continuation. |
| `async.Delay` | `(unit -> Async<'a>) -> Async<'a>` | Wraps a thunk so an `async { ... }` block stays lazy until executed. |
| `async.Return` | `'a -> Async<'a>` | Wraps a value in a lazy `Async<'a>` workflow. |
| `async.ReturnFrom` | `Async<'a> -> Async<'a>` | Returns an inner `Async<'a>` workflow directly for `return!`. |
| `async.Zero` | `unit -> Async<unit>` | Returns a lazy `Async<unit>` workflow that evaluates to `()` for empty branches. |
| `task.Bind` | `Async<'a> -> ('a -> Async<'b>) -> Async<'b>` | Evaluates a `task { ... }` workflow (`Async<'a>`) and passes its unwrapped result to the continuation. |
| `task.Delay` | `(unit -> Async<'a>) -> Async<'a>` | Wraps a thunk so a `task { ... }` block stays lazy until executed. |
| `task.Return` | `'a -> Async<'a>` | Wraps a value in a lazy `Async<'a>` workflow. |
| `task.ReturnFrom` | `Async<'a> -> Async<'a>` | Returns an inner `Async<'a>` workflow directly for `return!`. |
| `task.Zero` | `unit -> Async<unit>` | Returns a lazy `Async<unit>` workflow that evaluates to `()` for empty branches. |

### Example

```fsharp
let stageCheck (stageId: int) : Async<int> = async {
    do! Async.Sleep 1
    return stageId * 10
}

let report : Async<int> = task {
    let! scores = Async.Parallel [stageCheck 1; stageCheck 2; stageCheck 3]
    return List.sum scores
}

let totalScore = Async.RunSynchronously report   // 60
```

---

## 13. `Dict`: Mutable O(1) Thread-Safe Hash Dictionaries

**Implementation:** [`internal/stdlib/dict.go`](internal/stdlib/dict.go)

`Dict<'k, 'v>` is an $O(1)$ amortized mutable hash table built on a Go map. A `sync.RWMutex` protects concurrent access from goroutines and actors. Scalar keys (`int`, `string`, `bool`, `float`, `unit`) use the Go map directly. Compound keys (tuples, lists, records, ADTs) use structural FNV-1a bucketing with `ValuesEqual`.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Dict.create` | `int -> Dict<'k, 'v>` | Allocates a new mutable dictionary with an initial capacity hint. |
| `Dict.add` | `Dict<'k, 'v> -> 'k -> 'v -> unit` | Inserts or overwrites `(key, value)` in place. |
| `Dict.set` | `Dict<'k, 'v> -> 'k -> 'v -> unit` | Alias for `Dict.add`. |
| `Dict.tryFind` | `Dict<'k, 'v> -> 'k -> 'v option` | Finds `key` and returns `Some value` or `None`. |
| `Dict.get` | `Dict<'k, 'v> -> 'k -> 'v` | Finds `key`, or raises a `Failure` exception if `key` is absent. |
| `Dict.remove` | `Dict<'k, 'v> -> 'k -> bool` | Removes `key` and returns `true` if `key` existed. |
| `Dict.containsKey` | `Dict<'k, 'v> -> 'k -> bool` | Returns `true` if `key` exists in the dictionary. |
| `Dict.count` | `Dict<'k, 'v> -> int` | Returns the current entry count. |
| `Dict.clear` | `Dict<'k, 'v> -> unit` | Removes all entries from the dictionary. |
| `Dict.keys` | `Dict<'k, 'v> -> 'k list` | Returns a snapshot list of all keys. |
| `Dict.values` | `Dict<'k, 'v> -> 'v list` | Returns a snapshot list of all values. |
| `Dict.toList` | `Dict<'k, 'v> -> ('k * 'v) list` | Converts all `(key, value)` pairs into a list. |
| `Dict.ofList` | `('k * 'v) list -> Dict<'k, 'v>` | Builds a mutable dictionary from `(key, value)` pairs. |
| `Dict.toMap` | `Dict<'k, 'v> -> Map<'k, 'v>` | Copies the dictionary into a persistent AVL `Map<'k, 'v>`. |

### Example

```fsharp
let countFrequencies (tokens: string list) =
    let dict = Dict.create (List.length tokens)
    for t in tokens do
        let count = Dict.tryFind dict t |> Option.defaultValue 0
        Dict.add dict t (count + 1)
    dict
```

---

## 14. `StringBuilder`: Mutable Linear-Time String Assembly

**Implementation:** [`internal/stdlib/string_builder.go`](internal/stdlib/string_builder.go)

`StringBuilder` wraps Go `strings.Builder` with a mutex. It builds strings in $O(N)$ amortized time without intermediate string allocations.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `StringBuilder.create` | `unit -> StringBuilder` | Allocates a new mutable `StringBuilder`. |
| `StringBuilder.append` | `StringBuilder -> string -> unit` | Appends a string to the buffer. |
| `StringBuilder.appendLine` | `StringBuilder -> string -> unit` | Appends a string and `\n` to the buffer. |
| `StringBuilder.clear` | `StringBuilder -> unit` | Resets the buffer to empty. |
| `StringBuilder.length` | `StringBuilder -> int` | Returns the current UTF-8 rune count in O(1), matching `String.length`. |
| `StringBuilder.toString` | `StringBuilder -> string` | Returns the accumulated string. |

### Example

```fsharp
let sb = StringBuilder.create ()
StringBuilder.appendLine sb "=== System Report ==="
StringBuilder.append sb ($"Status: {"OK"} | Count: {42}\n")
let report = StringBuilder.toString sb
```

---

## 15. `Chan`: First-Class CSP Channels and `select` Multiplexing

**Implementation:** [`internal/stdlib/channel.go`](internal/stdlib/channel.go)

`Chan<'a>` exposes Go CSP channels and dynamic `reflect.Select` multiplexing to FML. It guards against double-close errors with atomic state, stops unused timers, and respects VM context cancellation.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Chan.create` | `int -> Chan<'a>` | Allocates a buffered (`cap > 0`) or unbuffered (`cap <= 0`) channel. |
| `Chan.send` | `Chan<'a> -> 'a -> unit` | Blocks until the channel accepts `val`. Raises `Failure` if the channel is closed. |
| `Chan.trySend` | `Chan<'a> -> 'a -> bool` | Tries a non-blocking send. Returns `true` if sent, or `false` if full or closed. |
| `Chan.receive` | `Chan<'a> -> 'a` | Blocks until a value arrives. Raises `Failure` if the channel is closed and empty. |
| `Chan.receiveOption` | `Chan<'a> -> 'a option` | Blocks until a value arrives (`Some v`) or the channel closes (`None`). |
| `Chan.tryReceive` | `Chan<'a> -> 'a option` | Tries a non-blocking receive. Returns `Some v` if ready, or `None` otherwise. |
| `Chan.close` | `Chan<'a> -> unit` | Closes the channel safely even if called more than once. |
| `Chan.isClosed` | `Chan<'a> -> bool` | Returns `true` if the channel is closed. |
| `Chan.len` | `Chan<'a> -> int` | Returns the number of elements queued in the buffer. |
| `Chan.cap` | `Chan<'a> -> int` | Returns the channel buffer capacity. |
| `Chan.onReceive` | `Chan<'a> -> ('a -> 'b) -> SelectCase<'b>` | Builds a `select` case that receives a value and calls the handler. |
| `Chan.onReceiveOption` | `Chan<'a> -> ('a option -> 'b) -> SelectCase<'b>` | Builds a `select` case that passes `Some v` or `None` (if closed) to the handler. |
| `Chan.onSend` | `Chan<'a> -> 'a -> (unit -> 'b) -> SelectCase<'b>` | Builds a `select` case that sends `val` when the channel is ready. |
| `Chan.onTimeout` | `int -> (unit -> 'a) -> SelectCase<'a>` | Builds a `select` timeout branch in milliseconds. Stops the timer if unused. |
| `Chan.onDefault` | `(unit -> 'a) -> SelectCase<'a>` | Builds a non-blocking default branch for `Chan.select`. |
| `Chan.select` | `SelectCase<'a> list -> 'a` | Waits on channel sends, receives, timeouts, and default cases with `reflect.Select`. |

### Example

```fsharp
let jobs = Chan.create 100
let results = Chan.create 100

Async.Start (async {
    let job = Chan.receive jobs
    Chan.send results (job * 2)
})

Chan.send jobs 21

let event =
    Chan.select [
        Chan.onReceive results (fn r -> $"Completed: {r}");
        Chan.onTimeout 2000 (fn () -> "Timed out waiting for worker")
    ]
```

---

## 16. `Lazy`: Thread-Safe Single-Evaluation Deferred Values

**Implementation:** [`internal/stdlib/lazy.go`](internal/stdlib/lazy.go), [`internal/runtime/value.go`](internal/runtime/value.go)

First-class `lazy expr` expressions and the `Lazy` module defer evaluation until first forced. Concurrent goroutines forcing the same `Lazy<'a>` synchronize so the thunk executes at most once; re-entrant self-forcing on the same VM returns a cycle error.

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Lazy.create` | `(unit -> 'a) -> 'a lazy` | Wraps a thunk in an unevaluated lazy value. |
| `Lazy.ofValue` | `'a -> 'a lazy` | Wraps an already-evaluated value (`isValueCreated` is `true`). |
| `Lazy.force` / `Lazy.value` | `'a lazy -> 'a` | Evaluates the thunk on first call and memoizes the result. |
| `Lazy.isValueCreated` | `'a lazy -> bool` | Returns `true` if the value has already been evaluated. |
| `Lazy.map` | `('a -> 'b) -> 'a lazy -> 'b lazy` | Lazily transforms the value when forced. |
| `Lazy.bind` | `('a -> 'b lazy) -> 'a lazy -> 'b lazy` | Lazily chains dependent lazy computations. |

---

## 17. `Path`, `Process`, `Url`, and `Rand`: Systems & Scripting Modules

**Implementation:** [`internal/stdlib/systems.go`](internal/stdlib/systems.go)

- **`Path`**: `join`, `joinList`, `dir`, `base`, `ext`, `clean`, `abs`, `isAbs`, `rel`, `splitExt`, `isMatch`.
- **`Process`**: `run`, `runWithTimeout`, `runWithCwd` (returning `Result<{ exitCode: int; stdout: string; stderr: string }, string>`), `lookPath`, `pid`.
- **`Url`**: `parse` (returning `Result<{ scheme: string; host: string; path: string; rawQuery: string; fragment: string }, string>`), `encode`, `decode`, `pathEscape`, `pathUnescape`, `parseQuery`, `buildQuery`, `joinPath`.
- **`Rand`**: thread-safe `int`, `intRange`, `float`, `bool`, `choice`, `shuffle`, plus deterministic PCG `seededIntList`, `seededFloatList`, `seededShuffle`.

---

## 18. `Bytes`, `Deque`, and `PriorityQueue`: Binary Buffers & Persistent Data Structures

**Implementation:** [`internal/stdlib/datastructs.go`](internal/stdlib/datastructs.go), [`internal/runtime/value.go`](internal/runtime/value.go)

- **`Bytes`**: immutable byte buffer with structural equality (`==`), lexicographical ordering (`<`/`>`), and `b.[a..c]` inclusive slicing: `empty`, `ofString`, `toString`, `ofList`, `toList`, `length`, `isEmpty`, `get`, `slice`, `append`, `concat`, `toHex`, `fromHex`, `toBase64`, `fromBase64`, `equal`.
- **`Deque`**: persistent amortized O(1) banker's two-list double-ended queue (`Deque<'a>`): `empty`, `isEmpty`, `length`, `pushFront`, `pushBack`, `peekFront`, `peekBack`, `popFront`, `popBack`, `ofList`, `toList`, `rev`.
- **`PriorityQueue`**: persistent min-heap leftist heap (`PriorityQueue<'a>`): `empty`, `isEmpty`, `length`, `push`, `peek`, `pop`, `merge`, `ofList`, `toList`.

