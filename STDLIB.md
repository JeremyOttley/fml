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
11. [`List`, `Array`, `String`, `Option`, and `Result`: Core Combinators](#11-list-array-string-option-and-result-core-combinators)
12. [`Async`, `async`, and `task`: Concurrent Goroutine Workflows](#12-async-async-and-task-concurrent-goroutine-workflows)
13. [`Dict`: Mutable O(1) Thread-Safe Hash Dictionaries](#13-dict-mutable-o1-thread-safe-hash-dictionaries)
14. [`StringBuilder`: Mutable Linear-Time String Assembly](#14-stringbuilder-mutable-linear-time-string-assembly)
15. [`Chan`: First-Class CSP Channels and `select` Multiplexing](#15-chan-first-class-csp-channels-and-select-multiplexing)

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
| `printfn` | `'a -> unit` | Writes a value or formatted string (`"%d"`, `"%s"`, `"%v"`) to standard output with a newline. |
| `failwith` | `string -> 'a` | Raises a `Failure` exception with the given message string. |
| `Failure` | `string -> exn` | Built-in exception constructor raised by `failwith` and standard library runtime errors. |
| `Some` / `None` | `'a -> 'a option` / `'a option` | Built-in `Option` constructors. |
| `Ok` / `Error` | `'a -> Result<'a, 'e>` / `'e -> Result<'a, 'e>` | Built-in `Result` constructors. |

### Example

```fsharp
let pair = (42, "answer")
let n = fst pair
let label = snd pair
printfn label
printfn "%d" n
```

---

## 2. `Map`: Persistent AVL Key-Value Maps

**Implementation:** [`internal/stdlib/collections.go`](internal/stdlib/collections.go)

`Map` is an immutable, height-balanced AVL binary search tree. It uses Go `sync.Pool` to recycle internal nodes. `Map.add` returns a new map root in $O(\log N)$ time. The new map shares unchanged subtrees and keeps all earlier map bindings intact.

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

`Set` is an immutable, height-balanced AVL tree. It stores unique ordered elements in $O(\log N)$ time.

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
| `Seq.ofSeq` | `'a seq -> 'a seq` | Coerces a sequence or collection into a lazy sequence iterator. |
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
| `Seq.sum` | `'a seq -> 'a` | Consumes the sequence and returns the sum of its integer elements. |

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

`Mailbox` implements the F# `MailboxProcessor` actor model on Go goroutines and buffered channels. It recycles message envelopes with `sync.Pool`. Each actor runs with an isolated VM state snapshot for race-free execution. Actors implement `DisposableVal`, so `use` or `let use` stops the mailbox when the scope ends.

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Mailbox.Start` | `(Mailbox<'msg> -> unit) -> Mailbox<'msg>` | Starts a background actor goroutine that runs the message-loop function. |
| `Mailbox.Post` | `Mailbox<'msg> -> 'msg -> unit` | Sends a fire-and-forget message to the actor inbox without blocking. |
| `Mailbox.Receive` | `Mailbox<'msg> -> 'msg` | Blocks the actor until the next message arrives. Returns `(msg, replyFn)` for `PostAndAsyncReply`. |
| `Mailbox.PostAndAsyncReply` | `Mailbox<'msg> -> 'msg -> 'reply` | Sends a message with a one-shot reply channel and waits for the response. |
| `ReplyChannel.Reply` | `('reply -> unit) -> 'reply -> unit` | Sends a reply value through a `Mailbox.PostAndAsyncReply` reply channel. |

### Example

```fsharp
let counterActor = Mailbox.Start (fn inbox ->
    let d1 = Mailbox.Receive inbox
    let d2 = Mailbox.Receive inbox
    let req = Mailbox.Receive inbox
    let finalDelta = fst req
    let reply = snd req
    reply (d1 + d2 + finalDelta)
)

Mailbox.Post counterActor 10
Mailbox.Post counterActor 25
let total = Mailbox.PostAndAsyncReply counterActor 7   // 42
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

### Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Http.get` | `string -> string` | Sends an HTTP `GET` request to `url` and returns the response body. |
| `Http.getResult` | `string -> Result<string, string>` | Sends an HTTP `GET` request and returns `Ok body`, or `Error msg` on failure. |
| `Http.post` | `string -> string -> string -> string` | Sends an HTTP `POST` to `url` with `contentType` and `body`, then returns the body. |
| `Http.request` | `string -> string -> string -> string -> Result<string, string>` | Sends an HTTP request with custom `method`, `url`, `contentType`, and `body`, returning `Ok body` or `Error msg`. |
| `Http.serveOnce` | `string -> ({ Method: string; Path: string; Body: string } -> { Status: int; Body: string }) -> string` | Binds a local listener on `addr`, serves one request with the handler, and returns the URL. |
| `Http.serve` | `string -> (req -> resp) -> { url: string; stop: unit -> unit }` | Starts a persistent HTTP server on `addr` and returns a disposable `{ url; stop }` record. Supports `let use srv = Http.serve ...` for automatic shutdown at scope exit and `srv.stop ()` for explicit shutdown. |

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

Code quotations `<@ expr @>` convert FML expressions into the built-in `Expr` algebraic data type. The constructors are `QInt`, `QFloat`, `QBool`, `QString`, `QVar`, `QInfix`, `QApp`, `QLambda`, `QLet`, and `QUnit`.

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
| `Quote.eval` | `Expr -> 'a` | Evaluates a quoted `Expr` AST at runtime. |

---

## 11. `List`, `Array`, `String`, `Option`, and `Result`: Core Combinators

**Implementation:** [`internal/stdlib/combinators.go`](internal/stdlib/combinators.go)

| Module | Functions |
| :--- | :--- |
| `List` | `List.empty`, `List.isEmpty`, `List.length`, `List.head`, `List.tail`, `List.rev`, `List.map`, `List.filter`, `List.fold`, `List.reduce`, `List.sortBy`, `List.sum`, `List.tryFind`, `List.exists`, `List.forall`, `List.zip`, `List.partition`, `List.choose`, `List.collect`, `List.init`, `List.distinct`, `List.distinctBy`, `List.groupBy`, `List.chunkBySize`, `List.windowed` |
| `Array` | `Array.length`, `Array.get`, `Array.set`, `Array.map`, `Array.filter`, `Array.fold`, `Array.ofList`, `Array.toList`, `Array.init`, `Array.find`, `Array.tryFind`, `Array.exists`, `Array.forall`, `Array.sort`, `Array.sortBy`, `Array.rev`, `Array.append`, `Array.sub` |
| `String` | `String.length`, `String.isEmpty`, `String.trim`, `String.split`, `String.lines`, `String.join`, `String.contains`, `String.toUpper`, `String.toLower`, `String.startsWith`, `String.endsWith`, `String.replace`, `String.indexOf`, `String.lastIndexOf`, `String.substring`, `String.padLeft`, `String.padRight`, `String.repeat`, `String.rev`, `String.exists`, `String.forall` |
| `Option` | `Option.isSome`, `Option.isNone`, `Option.get`, `Option.defaultValue`, `Option.map`, `Option.bind`, `Option.filter`, `Option.orElse`, `Option.toList`, `Option.toResult` |
| `Result` | `Result.isOk`, `Result.isError`, `Result.defaultValue`, `Result.map`, `Result.mapError`, `Result.bind`, `Result.toOption`, `Result.orElse` |
| `Regex` | `Regex.isMatch`, `Regex.find`, `Regex.findAll`, `Regex.replace`, `Regex.split`, `Regex.groups` |
| `Math` | `Math.pi`, `Math.abs`, `Math.min`, `Math.max`, `Math.sqrt`, `Math.pow`, `Math.sin`, `Math.cos`, `Math.floor`, `Math.ceil`, `Math.round` |
| `Time` | `Time.nowUnixMs`, `Time.nowMs`, `Time.nowIso`, `Time.sleepMs`, `Time.measureMs`, `Time.parseIso`, `Time.formatIso` |
| `Sys` | `Sys.args`, `Sys.getenv`, `Sys.setenv`, `Sys.cwd`, `Sys.fileExists` |
| `Crypto` | `Crypto.sha256`, `Crypto.hmacSha256`, `Crypto.base64Encode`, `Crypto.base64Decode`, `Crypto.uuid4`, `Crypto.randomBytesHex`, `Crypto.constantTimeEq` |
| `Test` | `Test.assert`, `Test.assertEq`, `Test.forall` (property testing) |
| `Csv` / `Env` | `Csv.decode`, `Env.decode` (runtime parsers for `CsvProvider` and `EnvProvider`) |

---

## 12. `Async`, `async`, and `task`: Concurrent Goroutine Workflows

**Implementation:** [`internal/stdlib/async.go`](internal/stdlib/async.go)

`Async` runs lazy workflows on Go goroutines with isolated VM snapshots. The `async` and `task` builder modules back `async { ... }` and `task { ... }` computation expressions, including `let!`, `do!`, `use!`, `return`, and `return!`.

### `Async` Module Functions

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `Async.RunSynchronously` | `Async<'a> -> 'a` | Runs an `async { ... }` workflow and waits for its final value. |
| `Async.Parallel` | `Async<'a> list -> Async<'a list>` | Runs a list of async workflows in isolated goroutines and collects results in order. |
| `Async.Sleep` | `int -> Async<unit>` | Pauses the current workflow for `ms` milliseconds. |
| `Async.Start` | `Async<unit> -> unit` | Starts a workflow in a background goroutine and returns `()` immediately. |
| `Async.Return` | `'a -> Async<'a>` | Wraps a value in an `Async<'a>` workflow. |

### `async` and `task` Computation Builder Modules

| Symbol | Signature | Description |
| :--- | :--- | :--- |
| `async.Bind` | `Async<'a> -> ('a -> Async<'b>) -> Async<'b>` | Evaluates an async workflow and passes its unwrapped result to the continuation. |
| `async.Delay` | `(unit -> Async<'a>) -> Async<'a>` | Wraps a thunk so an `async { ... }` block stays lazy until execution. |
| `async.Return` | `'a -> Async<'a>` | Wraps a value in a lazy async workflow. |
| `async.ReturnFrom` | `Async<'a> -> Async<'a>` | Returns an inner async workflow directly for `return!`. |
| `async.Zero` | `unit -> Async<unit>` | Returns a lazy workflow that evaluates to `()` for empty branches. |
| `task.Bind` | `Async<'a> -> ('a -> Async<'b>) -> Async<'b>` | Evaluates a task workflow and passes its unwrapped result to the continuation. |
| `task.Delay` | `(unit -> Async<'a>) -> Async<'a>` | Wraps a thunk so a `task { ... }` block stays lazy until execution. |
| `task.Return` | `'a -> Async<'a>` | Wraps a value in a lazy task workflow. |
| `task.ReturnFrom` | `Async<'a> -> Async<'a>` | Returns an inner task workflow directly for `return!`. |
| `task.Zero` | `unit -> Async<unit>` | Returns a lazy workflow that evaluates to `()` for empty branches. |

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
