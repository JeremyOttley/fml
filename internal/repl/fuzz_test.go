package repl

import (
	"bufio"
	"bytes"
	"io"
	"strings"
	"testing"

	"fml/internal/parser"
)

func FuzzFormatterIdempotency(f *testing.F) {
	seeds := []string{
		`let x = 42`,
		`let add x y = x + y`,
		`let rec fib n = if n <= 1 then n else fib (n - 1) + fib (n - 2)`,
		`type UserID = int
type Person = { mutable Age: int; Name: string }`,
		`exception NotFound of string
let lookup k =
    try
        raise (NotFound k)
    with
    | NotFound msg -> msg
    | _ -> "ok"`,
		`module type S = sig
    type t
    val show : t -> string
end
module M = struct
    type t = int
    let show x = $"{x:00}"
end`,
		`let xs = [1; 2; 3] |> List.filter (_ > 1) |> List.map (_ * 2)`,
		`let bump (?step: int) x =
    match step with
    | Some s -> x + s
    | None -> x + 1`,
		`let (a, b) = (10, 20)
let { Name = n } = { Name = "ok" }`,
		`type IRender =
    abstract member Render : int -> string
type Counter(init: int) =
    val mutable count : int
    member this.Add n = this.count <- this.count + n`,
		`let a = (1 + 2) * 3
let b = 1 - (2 - 3)
let c = -(1 + 2)
let d = ("x" ^ "y") ^ "z"
let e = not (true && false)`,
		`type Shape =
    // circle
    | Circle of int
    // point
    | Point
type Rec = {
    // name
    Name: string
    Age: int
}
let s = $"url=http://a/b status={if true then "ok" else "no"}" // trailing`,
		// Malformed inputs to ensure FormatSource never panics
		``,
		`let =`,
		`$"unclosed {1 +`,
	}
	for _, s := range seeds {
		f.Add([]byte(s))
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 2048 {
			data = data[:2048]
		}
		out1, err1 := FormatSource(data, 80)
		if err1 != nil {
			return
		}
		// Only assert round-trip idempotency when input itself parses cleanly without syntax errors.
		if _, _, pErr := parser.ParseSource(data, nil); pErr != nil {
			return
		}
		out2, err2 := FormatSource([]byte(out1), 80)
		if err2 != nil {
			t.Fatalf("formatted output failed to re-format:\ninput:\n%s\nout1:\n%s\nerr: %v", string(data), out1, err2)
		}
		if out1 != out2 {
			t.Fatalf("formatter not idempotent:\ninput:\n%s\nout1:\n%s\nout2:\n%s", string(data), out1, out2)
		}
	})
}

func FuzzLSPReadPayload(f *testing.F) {
	seeds := []string{
		"Content-Length: 44\r\n\r\n{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"shutdown\"}",
		"Content-Type: application/vscode-jsonrpc; charset=utf-8\r\nContent-Length: 2\r\n\r\n{}",
		"\r\n\r\n{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}\n",
		"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\"}",
		"Content-Length: -1\r\n\r\n{}",
		"Content-Length: abc\r\n\r\n{}",
		"Content-Length: 999999999999\r\n\r\n{}",
		"Content-Length: 50\r\n\r\n{\"truncated\":true",
		"Content-Length: 0\r\n\r\n",
		"garbage header\r\n\r\nnot json",
		"",
	}
	for _, s := range seeds {
		f.Add([]byte(s))
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 4096 {
			data = data[:4096]
		}
		var out bytes.Buffer
		_ = RunLSP(bytes.NewReader(data), &out)

		// Also exercise HandleJSONRPC directly with arbitrary bytes.
		srv := NewLSPServer(&bytes.Buffer{})
		srv.Docs["file:///fuzz.fml"] = "let x = 1\nlet y = x + 2\n"
		_ = srv.HandleJSONRPC(data)
	})
}

func TestLSPReadPayloadFramingAndErrors(t *testing.T) {
	t.Run("ValidContentLengthWithExtraHeadersAndLeadingBlankLines", func(t *testing.T) {
		body := `{"jsonrpc":"2.0","id":1,"method":"initialize"}`
		stream := "\r\n\r\nContent-Type: application/vscode-jsonrpc\r\nContent-Length: " +
			"46\r\n\r\n" + body
		got, err := readLSPPayload(bufio.NewReader(strings.NewReader(stream)))
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if string(got) != body {
			t.Fatalf("got %q, want %q", string(got), body)
		}
	})

	t.Run("RawJSONLineWithNewline", func(t *testing.T) {
		body := `{"jsonrpc":"2.0","method":"exit"}`
		got, err := readLSPPayload(bufio.NewReader(strings.NewReader(body + "\n")))
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if string(got) != body {
			t.Fatalf("got %q, want %q", string(got), body)
		}
	})

	t.Run("RawJSONLineAtEOFWithoutNewline", func(t *testing.T) {
		body := `{"jsonrpc":"2.0","id":2,"method":"shutdown"}`
		got, err := readLSPPayload(bufio.NewReader(strings.NewReader(body)))
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if string(got) != body {
			t.Fatalf("got %q, want %q", string(got), body)
		}
	})

	t.Run("EmptyStreamReturnsEOF", func(t *testing.T) {
		if _, err := readLSPPayload(bufio.NewReader(strings.NewReader(""))); err != io.EOF {
			t.Fatalf("expected io.EOF, got %v", err)
		}
	})

	t.Run("TruncatedPayloadReturnsUnexpectedEOF", func(t *testing.T) {
		stream := "Content-Length: 40\r\n\r\n{\"short\":1}"
		if _, err := readLSPPayload(bufio.NewReader(strings.NewReader(stream))); err != io.ErrUnexpectedEOF {
			t.Fatalf("expected io.ErrUnexpectedEOF, got %v", err)
		}
	})

	t.Run("InvalidNegativeAndOversizedContentLength", func(t *testing.T) {
		badStreams := []string{
			"Content-Length: -5\r\n\r\n{}",
			"Content-Length: notanumber\r\n\r\n{}",
			"Content-Length: 999999999\r\n\r\n{}",
		}
		for _, s := range badStreams {
			if _, err := readLSPPayload(bufio.NewReader(strings.NewReader(s))); err == nil {
				t.Fatalf("expected error for malformed header %q, got nil", s)
			}
		}
	})

	t.Run("RunLSPPropagatesFramingErrorsAndHandlesOutOfBoundsPositions", func(t *testing.T) {
		var out bytes.Buffer
		if err := RunLSP(strings.NewReader("Content-Length: -1\r\n\r\n"), &out); err == nil {
			t.Fatalf("expected RunLSP to return framing error")
		}
		// Hover/definition with huge out-of-bounds line/character must not panic.
		srv := NewLSPServer(&bytes.Buffer{})
		srv.Docs["file:///oob.fml"] = "let x = 1\n"
		oobReq := `{"jsonrpc":"2.0","id":9,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///oob.fml"},"position":{"line":999,"character":999}}}`
		if srv.HandleJSONRPC([]byte(oobReq)) {
			t.Fatalf("unexpected exit on hover request")
		}
	})
}
