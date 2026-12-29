package stdlib

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	goruntime "runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/runtime"
	"fml/internal/token"
	"fml/internal/types"
)

func TestFileJSONAndHTTP(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	filePath := filepath.Join(tmpDir, "sample.json")

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method == http.MethodPost {
			w.WriteHeader(http.StatusOK)
			_, _ = w.Write([]byte(`{"status":"created","code":201}`))
			return
		}
		_, _ = w.Write([]byte(`{"service":"fml-node","ok":true}`))
	}))
	defer srv.Close()

	src := fmt.Sprintf(`
type Config = { Host: string; Port: int }
let cfg = { Host = "localhost"; Port = 8080 }
let encoded = Json.encode cfg
File.writeText %q encoded
let exists = File.exists %q
let use readerContent = File.openReader %q
let decoded = Json.decode readerContent
let port = decoded.Port

let getResp = Http.get %q
let getObj = Json.decode getResp
let postResp = Http.post %q "application/json" encoded
let postObj = Json.decode postResp

if exists && getObj.ok then port + postObj.code else 0
`, filePath, filePath, filePath, srv.URL, srv.URL)

	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	res, err := vm.Run()
	if err != nil {
		t.Fatalf("runtime error: %v", err)
	}

	// port (8080) + postObj.code (201) = 8281
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 8281 {
		t.Fatalf("expected 8281 from File/Json/Http integration, got %v", res)
	}
}

func TestHttpServeOnceGetResultAndJsonTryDecode(t *testing.T) {
	t.Parallel()
	src := `
let baseUrl = Http.serveOnce "127.0.0.1:0" (fn req ->
    let payload = Json.encode { Method = req.Method; Path = req.Path; Value = 321 }
    { Status = 200; Body = payload }
)

let respRes = Http.getResult (baseUrl + "/api/v1/health")
let bodyText = Result.defaultValue "{}" respRes
let parsedRes = Json.tryDecode bodyText
let badJsonRes = Json.tryDecode "{invalid_json"

let score =
    match parsedRes with
    | Ok obj ->
        if (obj.Method == "GET") && (obj.Path == "/api/v1/health") then obj.Value else 0
    | Error _ -> 0

if (Result.isOk respRes) && (Result.isError badJsonRes) then
    score
else
    0
`
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse error: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("type error: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	res, err := vm.Run()
	if err != nil {
		t.Fatalf("runtime error: %v", err)
	}
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 321 {
		t.Fatalf("expected 321 from Http.serveOnce + Http.getResult + Json.tryDecode, got %v", res)
	}
}

func TestJSONConversionAllTypesAndCSVEnvErrors(t *testing.T) {
	t.Parallel()
	t.Run("fmlValueToGoJSON_and_goJSONToFMLValue_all_variants", func(t *testing.T) {
		st := token.NewStringTable(32, 32)
		dict := runtime.NewDictVal(4)
		dict.Set(runtime.StringVal{V: "k"}, runtime.IntVal{V: 9})
		rec := runtime.NewRecordVal(1, true)
		rec.PutFieldInit(st.InternString("a"), "a", runtime.BoolVal{V: true})
		tup := runtime.TupleVal{Elems: []runtime.Value{
			runtime.Unit,
			runtime.BoolVal{V: false},
			runtime.IntVal{V: 42},
			runtime.FloatVal{V: 3.25},
			runtime.StringVal{V: "hi"},
			&runtime.ArrayVal{Elems: []runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: 2}}},
			runtime.SliceToList([]runtime.Value{runtime.StringVal{V: "x"}}),
			rec,
			dict,
		}}
		raw, err := fmlValueToGoJSON(tup)
		if err != nil {
			t.Fatalf("fmlValueToGoJSON failed: %v", err)
		}
		// Unsupported ADT values must return an explicit error rather than silent stringification.
		if _, err := fmlValueToGoJSON(runtime.ADTVal{TagName: "Custom", Payload: runtime.IntVal{V: 5}}); err == nil {
			t.Fatalf("expected error encoding ADT value to JSON")
		}
		b, err := json.Marshal(raw)
		if err != nil {
			t.Fatalf("json.Marshal failed: %v", err)
		}
		dec := json.NewDecoder(strings.NewReader(string(b)))
		dec.UseNumber()
		var parsed any
		if err := dec.Decode(&parsed); err != nil {
			t.Fatalf("json.Decode failed: %v", err)
		}
		back := goJSONToFMLValue(st, parsed)
		list, ok := back.(*runtime.ListVal)
		if !ok || list.Empty {
			t.Fatalf("expected non-empty ListVal round-trip, got %T %v", back, back)
		}

		// Direct coverage of float64, invalid json.Number, and default fallback in goJSONToFMLValue
		if v := goJSONToFMLValue(st, float64(2.5)); !runtime.ValuesEqual(v, runtime.FloatVal{V: 2.5}) {
			t.Fatalf("float64 conversion failed: %v", v)
		}
		if v := goJSONToFMLValue(st, json.Number("not-a-num")); v.String() != "not-a-num" {
			t.Fatalf("invalid json.Number fallback failed: %v", v)
		}
		if v := goJSONToFMLValue(st, struct{ X int }{X: 7}); v.String() != "{7}" {
			t.Fatalf("default fallback failed: %v", v)
		}
	})

	t.Run("parseScalarCell_all_types", func(t *testing.T) {
		if v := parseScalarCell("true"); !runtime.ValuesEqual(v, runtime.BoolVal{V: true}) {
			t.Fatalf("expected true, got %v", v)
		}
		if v := parseScalarCell("false"); !runtime.ValuesEqual(v, runtime.BoolVal{V: false}) {
			t.Fatalf("expected false, got %v", v)
		}
		if v := parseScalarCell("42"); !runtime.ValuesEqual(v, runtime.IntVal{V: 42}) {
			t.Fatalf("expected 42, got %v", v)
		}
		if v := parseScalarCell("3.14"); !runtime.ValuesEqual(v, runtime.FloatVal{V: 3.14}) {
			t.Fatalf("expected 3.14, got %v", v)
		}
		if v := parseScalarCell("hello"); !runtime.ValuesEqual(v, runtime.StringVal{V: "hello"}) {
			t.Fatalf("expected hello, got %v", v)
		}
	})

	t.Run("csv_and_env_decode_and_error_paths", func(t *testing.T) {
		tmpDir := t.TempDir()
		csvPath := filepath.Join(tmpDir, "data.csv")
		if err := os.WriteFile(csvPath, []byte("name,count,ratio,active\nalpha,10,1.5,true\nbeta,20,2.5,false\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		envPath := filepath.Join(tmpDir, ".env")
		if err := os.WriteFile(envPath, []byte("# comment\n\nINVALID_LINE\nPORT=8080\nENABLED=true\nRATE=0.5\nHOST=\"localhost\"\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		src := fmt.Sprintf(`
let rows = Csv.decode (File.readText %q)
let env = Env.decode (File.readText %q)
let r1 = List.head rows
if r1.active && env.ENABLED then r1.count + env.PORT else 0
`, csvPath, envPath)
		res := runWithAllStdlib(t, src)
		if iv, ok := res.(runtime.IntVal); !ok || iv.V != 8090 {
			t.Fatalf("expected 8090 from Csv/Env decode, got %v", res)
		}

		// Negative error paths: missing file, malformed JSON, unreachable HTTP URL
		runErr := func(code string) error {
			p, root, err := parser.ParseSource([]byte(code), nil)
			if err != nil {
				return err
			}
			chk := types.NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				return err
			}
			prog := ir.Lower(p.Arena, chk.Types, root)
			vm := runtime.NewVM(prog)
			RegisterAll(vm)
			_, err = vm.Run()
			return err
		}
		missing := filepath.Join(tmpDir, "does_not_exist.txt")
		if err := runErr(fmt.Sprintf(`File.readText %q`, missing)); err == nil {
			t.Fatalf("expected File.readText missing file error")
		}
		if err := runErr(fmt.Sprintf(`File.openReader %q`, missing)); err == nil {
			t.Fatalf("expected File.openReader missing file error")
		}
		if err := runErr(`Json.decode "{bad"`); err == nil {
			t.Fatalf("expected Json.decode malformed JSON error")
		}
		if err := runErr(`Http.get "http://127.0.0.1:1"`); err == nil {
			t.Fatalf("expected Http.get connection refused error")
		}
		if err := runErr(`Http.post "http://127.0.0.1:1" "text/plain" "hi"`); err == nil {
			t.Fatalf("expected Http.post connection refused error")
		}
		// Http.getResult returns Error instead of throwing
		res = runWithAllStdlib(t, `Result.isError (Http.getResult "http://127.0.0.1:1")`)
		if bv, ok := res.(runtime.BoolVal); !ok || !bv.V {
			t.Fatalf("expected Http.getResult to return Error, got %v", res)
		}
	})
}

func TestHttpServeOnceConcurrentGlobalsNoRace(t *testing.T) {
	t.Parallel()
	// Start Http.serveOnce, fire an async client request while the main VM keeps
	// writing new global bindings. Under -race, this verifies parentVM.Globals is
	// snapshotted before spawning the HTTP server goroutine.
	src := `
let base = "ok"
let url = Http.serveOnce "127.0.0.1:0" (fn req -> $"{base}:{req.Path}")
let bg = async {
  return Http.get $"{url}/ping"
}
let g1 = 1
let g2 = 2
let g3 = g1 + g2
let g4 = g3 * 10
let resp = Async.RunSynchronously bg
$"{resp}:{g4}"
`
	res := runWithAllStdlib(t, src)
	sv, ok := res.(runtime.StringVal)
	if !ok || sv.V != "ok:/ping:30" {
		t.Fatalf("expected \"ok:/ping:30\", got %v", res)
	}
}

func TestHttpGetContextCancellation(t *testing.T) {
	t.Parallel()
	unblock := make(chan struct{})
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		select {
		case <-unblock:
		case <-r.Context().Done():
		}
		_, _ = w.Write([]byte("late"))
	}))
	defer func() {
		close(unblock)
		srv.Close()
	}()

	src := fmt.Sprintf(`Http.get %q`, srv.URL)
	p, root, err := parser.ParseSource([]byte(src), nil)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	chk := types.NewChecker(p.Arena, nil)
	if _, err := chk.Infer(root); err != nil {
		t.Fatalf("infer failed: %v", err)
	}
	prog := ir.Lower(p.Arena, chk.Types, root)
	vm := runtime.NewVM(prog)
	cancel := vm.SetTimeout(60 * time.Millisecond)
	defer cancel()
	RegisterAll(vm)

	start := time.Now()
	_, err = vm.Run()
	elapsed := time.Since(start)
	if err == nil {
		t.Fatalf("expected timeout/cancellation error from Http.get")
	}
	if elapsed > 2*time.Second {
		t.Fatalf("Http.get ignored VM context timeout (took %v)", elapsed)
	}
}

func TestStdlibWrongArgTypesReturnErrorNotPanic(t *testing.T) {
	t.Parallel()
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)

	callBuiltin := func(name string, args ...runtime.Value) error {
		sym := prog.Strings.InternString(name)
		fn, ok := vm.Globals[sym]
		if !ok {
			t.Fatalf("missing stdlib builtin %q", name)
		}
		cur := fn
		var err error
		for _, a := range args {
			cur, err = vm.Apply(cur, a)
			if err != nil {
				return err
			}
		}
		return nil
	}

	intVal := runtime.IntVal{V: 7}
	strVal := runtime.StringVal{V: "abc"}
	badCases := []struct {
		name string
		args []runtime.Value
	}{
		{"File.readText", []runtime.Value{intVal}},
		{"File.writeText", []runtime.Value{intVal, strVal}},
		{"File.appendText", []runtime.Value{intVal, strVal}},
		{"File.delete", []runtime.Value{intVal}},
		{"File.readDir", []runtime.Value{intVal}},
		{"File.readLines", []runtime.Value{intVal}},
		{"File.exists", []runtime.Value{intVal}},
		{"File.openReader", []runtime.Value{intVal}},
		{"Json.decode", []runtime.Value{intVal}},
		{"Http.get", []runtime.Value{intVal}},
		{"Http.getResult", []runtime.Value{intVal}},
		{"Http.post", []runtime.Value{intVal, strVal, strVal}},
		{"Http.post", []runtime.Value{strVal, intVal, strVal}},
		{"Http.request", []runtime.Value{intVal, strVal, strVal, strVal}},
		{"Http.request", []runtime.Value{strVal, intVal, strVal, strVal}},
		{"Http.request", []runtime.Value{strVal, strVal, intVal, strVal}},
		{"Http.serveOnce", []runtime.Value{intVal, strVal}},
		{"Http.serveOnce", []runtime.Value{strVal, intVal}},
		{"Http.serve", []runtime.Value{intVal, strVal}},
		{"Http.serve", []runtime.Value{strVal, intVal}},
		{"Csv.decode", []runtime.Value{intVal}},
		{"Env.decode", []runtime.Value{intVal}},
		{"Async.Sleep", []runtime.Value{strVal}},
		{"Format.nest", []runtime.Value{strVal, intVal}},
		{"Format.pretty", []runtime.Value{strVal, intVal}},
		{"Seq.init", []runtime.Value{strVal, intVal}},
		{"Seq.take", []runtime.Value{strVal, runtime.EmptyList}},
		{"Seq.skip", []runtime.Value{strVal, runtime.EmptyList}},
		{"Seq.map", []runtime.Value{intVal, intVal}},
		{"Seq.filter", []runtime.Value{intVal, intVal}},
		{"Seq.take", []runtime.Value{intVal, intVal}},
		{"Seq.ofList", []runtime.Value{intVal}},
		{"Seq.skip", []runtime.Value{intVal, intVal}},
		{"Seq.takeWhile", []runtime.Value{intVal, intVal}},
		{"Seq.append", []runtime.Value{intVal, runtime.EmptyList}},
		{"Seq.append", []runtime.Value{runtime.EmptyList, intVal}},
		{"Seq.zip", []runtime.Value{intVal, runtime.EmptyList}},
		{"Seq.zip", []runtime.Value{runtime.EmptyList, intVal}},
		{"Seq.fold", []runtime.Value{intVal, intVal, intVal}},
		{"Seq.toList", []runtime.Value{intVal}},
		{"Seq.sum", []runtime.Value{intVal}},
		{"Seq.sum", []runtime.Value{runtime.SliceToList([]runtime.Value{strVal})}},
		{"Seq.collect", []runtime.Value{intVal, intVal}},
		{"Seq.forTo", []runtime.Value{strVal, intVal, intVal, intVal}},
		{"Seq.forTo", []runtime.Value{intVal, strVal, intVal, intVal}},
		{"Seq.forTo", []runtime.Value{intVal, intVal, strVal, intVal}},
		{"List.length", []runtime.Value{intVal}},
		{"List.head", []runtime.Value{intVal}},
		{"List.tail", []runtime.Value{intVal}},
		{"List.rev", []runtime.Value{intVal}},
		{"List.map", []runtime.Value{intVal, intVal}},
		{"List.filter", []runtime.Value{intVal, intVal}},
		{"List.fold", []runtime.Value{intVal, intVal, intVal}},
		{"List.reduce", []runtime.Value{intVal, intVal}},
		{"List.sortBy", []runtime.Value{intVal, intVal}},
		{"List.sum", []runtime.Value{intVal}},
		{"List.sum", []runtime.Value{runtime.SliceToList([]runtime.Value{strVal})}},
		{"List.tryFind", []runtime.Value{intVal, intVal}},
		{"List.exists", []runtime.Value{intVal, intVal}},
		{"List.forall", []runtime.Value{intVal, intVal}},
		{"List.zip", []runtime.Value{intVal, runtime.EmptyList}},
		{"List.zip", []runtime.Value{runtime.EmptyList, intVal}},
		{"List.partition", []runtime.Value{intVal, intVal}},
		{"List.choose", []runtime.Value{intVal, intVal}},
		{"List.collect", []runtime.Value{intVal, intVal}},
		{"List.init", []runtime.Value{strVal, intVal}},
		{"List.distinct", []runtime.Value{intVal}},
		{"List.distinctBy", []runtime.Value{intVal, intVal}},
		{"List.groupBy", []runtime.Value{intVal, intVal}},
		{"List.chunkBySize", []runtime.Value{strVal, runtime.EmptyList}},
		{"List.chunkBySize", []runtime.Value{intVal, intVal}},
		{"List.windowed", []runtime.Value{strVal, runtime.EmptyList}},
		{"List.windowed", []runtime.Value{intVal, intVal}},
		{"Array.length", []runtime.Value{intVal}},
		{"Array.get", []runtime.Value{intVal, intVal}},
		{"Array.get", []runtime.Value{&runtime.ArrayVal{Elems: []runtime.Value{intVal}}, strVal}},
		{"Array.set", []runtime.Value{intVal, intVal, intVal}},
		{"Array.set", []runtime.Value{&runtime.ArrayVal{Elems: []runtime.Value{intVal}}, strVal, intVal}},
		{"Array.map", []runtime.Value{intVal, intVal}},
		{"Array.filter", []runtime.Value{intVal, intVal}},
		{"Array.fold", []runtime.Value{intVal, intVal, intVal}},
		{"Array.ofList", []runtime.Value{intVal}},
		{"Array.toList", []runtime.Value{intVal}},
		{"Array.init", []runtime.Value{strVal, intVal}},
		{"Array.find", []runtime.Value{intVal, intVal}},
		{"Array.tryFind", []runtime.Value{intVal, intVal}},
		{"Array.exists", []runtime.Value{intVal, intVal}},
		{"Array.forall", []runtime.Value{intVal, intVal}},
		{"Array.sort", []runtime.Value{intVal}},
		{"Array.sortBy", []runtime.Value{intVal, intVal}},
		{"Array.rev", []runtime.Value{intVal}},
		{"Array.append", []runtime.Value{intVal, &runtime.ArrayVal{}}},
		{"Array.append", []runtime.Value{&runtime.ArrayVal{}, intVal}},
		{"Array.sub", []runtime.Value{intVal, intVal, intVal}},
		{"Array.sub", []runtime.Value{&runtime.ArrayVal{Elems: []runtime.Value{intVal}}, strVal, intVal}},
		{"Array.sub", []runtime.Value{&runtime.ArrayVal{Elems: []runtime.Value{intVal}}, intVal, strVal}},
		{"String.length", []runtime.Value{intVal}},
		{"String.trim", []runtime.Value{intVal}},
		{"String.split", []runtime.Value{intVal, strVal}},
		{"String.split", []runtime.Value{strVal, intVal}},
		{"String.join", []runtime.Value{intVal, runtime.EmptyList}},
		{"String.join", []runtime.Value{strVal, intVal}},
		{"String.contains", []runtime.Value{intVal, strVal}},
		{"String.contains", []runtime.Value{strVal, intVal}},
		{"String.toUpper", []runtime.Value{intVal}},
		{"String.toLower", []runtime.Value{intVal}},
		{"String.startsWith", []runtime.Value{intVal, strVal}},
		{"String.startsWith", []runtime.Value{strVal, intVal}},
		{"String.endsWith", []runtime.Value{intVal, strVal}},
		{"String.endsWith", []runtime.Value{strVal, intVal}},
		{"String.replace", []runtime.Value{intVal, strVal, strVal}},
		{"String.replace", []runtime.Value{strVal, intVal, strVal}},
		{"String.replace", []runtime.Value{strVal, strVal, intVal}},
		{"String.substring", []runtime.Value{strVal, intVal, strVal}},
		{"String.substring", []runtime.Value{intVal, intVal, intVal}},
		{"String.substring", []runtime.Value{intVal, strVal, strVal}},
		{"String.isEmpty", []runtime.Value{intVal}},
		{"String.indexOf", []runtime.Value{intVal, strVal}},
		{"String.indexOf", []runtime.Value{strVal, intVal}},
		{"String.lastIndexOf", []runtime.Value{intVal, strVal}},
		{"String.lastIndexOf", []runtime.Value{strVal, intVal}},
		{"String.padLeft", []runtime.Value{strVal, strVal, strVal}},
		{"String.padLeft", []runtime.Value{intVal, intVal, strVal}},
		{"String.padLeft", []runtime.Value{intVal, strVal, intVal}},
		{"String.padRight", []runtime.Value{strVal, strVal, strVal}},
		{"String.padRight", []runtime.Value{intVal, intVal, strVal}},
		{"String.padRight", []runtime.Value{intVal, strVal, intVal}},
		{"String.repeat", []runtime.Value{strVal, strVal}},
		{"String.repeat", []runtime.Value{intVal, intVal}},
		{"String.lines", []runtime.Value{intVal}},
		{"String.rev", []runtime.Value{intVal}},
		{"String.forall", []runtime.Value{intVal, intVal}},
		{"String.exists", []runtime.Value{intVal, intVal}},
		{"Regex.isMatch", []runtime.Value{intVal, strVal}},
		{"Regex.find", []runtime.Value{strVal, intVal}},
		{"Regex.replace", []runtime.Value{intVal, strVal, strVal}},
		{"Time.parseIso", []runtime.Value{intVal}},
		{"Time.formatIso", []runtime.Value{strVal}},
		{"Crypto.randomBytesHex", []runtime.Value{strVal}},
	}

	for _, tc := range badCases {
		if err := callBuiltin(tc.name, tc.args...); err == nil {
			t.Fatalf("%s(%v): expected type error, got nil", tc.name, tc.args)
		}
	}
}

func TestFileAndHttpRequestAdditions(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	path := filepath.Join(dir, "log.txt")

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		body, _ := io.ReadAll(r.Body)
		if r.URL.Path == "/err" {
			w.WriteHeader(http.StatusBadRequest)
			_, _ = w.Write([]byte("bad"))
			return
		}
		_, _ = fmt.Fprintf(w, "%s:%s:%s", r.Method, r.Header.Get("Content-Type"), string(body))
	}))
	defer srv.Close()

	src := fmt.Sprintf(`
File.writeText %q "line1\n"
File.appendText %q "line2\n"
let lines = File.readLines %q
let entries = File.readDir %q
File.delete %q
let stillExists = File.exists %q
let okResp =
    match Http.request "PUT" %q "text/plain" "payload" with
    | Ok body -> body
    | Error e -> "ERR:" ^ e
let errResp = Result.isError (Http.request "GET" %q "" "")
$"{List.length lines}:{String.join "," entries}:{stillExists}:{okResp}:{errResp}"
`, path, path, path, dir, path, path, srv.URL+"/ok", srv.URL+"/err")

	res := runWithAllStdlib(t, src)
	sv, ok := res.(runtime.StringVal)
	if !ok || sv.V != "2:log.txt:false:PUT:text/plain:payload:true" {
		t.Fatalf("unexpected File/Http.request result: %v", res)
	}

	// Cover File/Json/Http/Chan error branches
	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	call := func(name string, args ...runtime.Value) (runtime.Value, error) {
		fn := vm.Globals[prog.Strings.InternString(name)]
		cur := fn
		var err error
		for _, a := range args {
			cur, err = vm.Apply(cur, a)
			if err != nil {
				return nil, err
			}
		}
		return cur, nil
	}
	missing := runtime.StringVal{V: filepath.Join(dir, "nope_dir", "missing.txt")}
	for _, tc := range []struct {
		fn   string
		args []runtime.Value
	}{
		{"File.appendText", []runtime.Value{missing, runtime.StringVal{V: "x"}}},
		{"File.delete", []runtime.Value{missing}},
		{"File.readDir", []runtime.Value{missing}},
		{"File.readLines", []runtime.Value{missing}},
		{"Chan.create", []runtime.Value{runtime.StringVal{V: "bad"}}},
		{"Chan.send", []runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: 2}}},
		{"Chan.trySend", []runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: 2}}},
		{"Chan.receive", []runtime.Value{runtime.IntVal{V: 1}}},
		{"Chan.receiveOption", []runtime.Value{runtime.IntVal{V: 1}}},
		{"Chan.tryReceive", []runtime.Value{runtime.IntVal{V: 1}}},
		{"Chan.close", []runtime.Value{runtime.IntVal{V: 1}}},
		{"Chan.isClosed", []runtime.Value{runtime.IntVal{V: 1}}},
		{"Chan.len", []runtime.Value{runtime.IntVal{V: 1}}},
		{"Chan.cap", []runtime.Value{runtime.IntVal{V: 1}}},
		{"Chan.onReceive", []runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: 2}}},
		{"Chan.onReceiveOption", []runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: 2}}},
		{"Chan.onSend", []runtime.Value{runtime.IntVal{V: 1}, runtime.IntVal{V: 2}, runtime.IntVal{V: 3}}},
		{"Chan.onTimeout", []runtime.Value{runtime.StringVal{V: "bad"}, runtime.IntVal{V: 2}}},
		{"Chan.select", []runtime.Value{runtime.IntVal{V: 1}}},
	} {
		if _, err := call(tc.fn, tc.args...); err == nil {
			t.Fatalf("%s(%v): expected error, got nil", tc.fn, tc.args)
		}
	}
	// Http.request bad URL and connection refused return Error Result
	for _, url := range []string{"://bad-url", "http://127.0.0.1:1"} {
		v, err := call("Http.request", runtime.StringVal{V: "GET"}, runtime.StringVal{V: url}, runtime.StringVal{V: ""}, runtime.StringVal{V: ""})
		if err != nil {
			t.Fatalf("Http.request %q should return Result Error, not panic/err: %v", url, err)
		}
		if adt, ok := v.(runtime.ADTVal); !ok || adt.TagName != "Error" {
			t.Fatalf("expected Error Result for %q, got %v", url, v)
		}
	}
	// Http.getResult HTTP 400 returns Error Result
	if v, err := call("Http.getResult", runtime.StringVal{V: srv.URL + "/err"}); err != nil {
		t.Fatalf("Http.getResult /err failed: %v", err)
	} else if adt, ok := v.(runtime.ADTVal); !ok || adt.TagName != "Error" {
		t.Fatalf("expected Error Result for /err, got %v", v)
	}
	// Json.tryDecode invalid JSON & non-string
	if v, err := call("Json.tryDecode", runtime.StringVal{V: "{bad"}); err != nil {
		t.Fatalf("Json.tryDecode failed: %v", err)
	} else if adt, ok := v.(runtime.ADTVal); !ok || adt.TagName != "Error" {
		t.Fatalf("expected Error Result from Json.tryDecode, got %v", v)
	}
	if _, err := call("Json.tryDecode", runtime.IntVal{V: 1}); err == nil {
		t.Fatalf("expected error from Json.tryDecode(int)")
	}
}

func TestFileOpenReaderClosesFDImmediatelyAndIdempotentDispose(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	filePath := filepath.Join(tmpDir, "eager_close.txt")
	const wantContent = "hello eager close\nline2"
	if err := os.WriteFile(filePath, []byte(wantContent), 0600); err != nil {
		t.Fatalf("write temp file: %v", err)
	}

	prog := ir.NewProgram(8, token.NewStringTable(256, 32))
	vm := runtime.NewVM(prog)
	RegisterAll(vm)

	openFn := vm.Globals[prog.Strings.InternString("File.openReader")]
	val, err := vm.Apply(openFn, runtime.StringVal{V: filePath})
	if err != nil {
		t.Fatalf("File.openReader failed: %v", err)
	}
	dv, ok := val.(*runtime.DisposableVal)
	if !ok {
		t.Fatalf("expected *runtime.DisposableVal, got %T", val)
	}
	if sv, ok := dv.Inner.(runtime.StringVal); !ok || sv.V != wantContent {
		t.Fatalf("expected Inner %q, got %v", wantContent, dv.Inner)
	}

	// Verify the OS file descriptor is already closed before Dispose is called.
	if goruntime.GOOS == "linux" {
		entries, err := os.ReadDir("/proc/self/fd")
		if err == nil {
			for _, e := range entries {
				target, lerr := os.Readlink(filepath.Join("/proc/self/fd", e.Name()))
				if lerr == nil && (target == filePath || target == filePath+" (deleted)") {
					t.Fatalf("File.openReader retained open FD %s -> %s before disposal", e.Name(), target)
				}
			}
		}
	}

	// Removing the file before disposal must succeed cleanly.
	if err := os.Remove(filePath); err != nil {
		t.Fatalf("expected file to be removable before disposal: %v", err)
	}

	// Idempotent disposal must not panic and must mark the value disposed.
	dv.Dispose()
	dv.Dispose()
	if !dv.Disposed {
		t.Fatalf("expected DisposableVal.Disposed to be true")
	}
	if sv, ok := dv.Inner.(runtime.StringVal); !ok || sv.V != wantContent {
		t.Fatalf("expected Inner %q to remain readable after disposal, got %v", wantContent, dv.Inner)
	}

	// Verify `let use` backwards compatibility, including deleting the file inside the `let use` scope.
	filePath2 := filepath.Join(tmpDir, "let_use.txt")
	if err := os.WriteFile(filePath2, []byte("from-let-use"), 0600); err != nil {
		t.Fatalf("write temp file 2: %v", err)
	}
	src := fmt.Sprintf(`
let readAndUnlink () =
    let use content = File.openReader %q
    File.delete %q
    content
readAndUnlink ()
`, filePath2, filePath2)
	res := runWithAllStdlib(t, src)
	if sv, ok := res.(runtime.StringVal); !ok || sv.V != "from-let-use" {
		t.Fatalf("expected \"from-let-use\", got %v", res)
	}
}

func TestHttpServePersistentLifecycleAndConcurrency(t *testing.T) {
	t.Parallel()

	t.Run("SequentialConcurrentAndLetUseAutoShutdown", func(t *testing.T) {
		t.Parallel()
		src := `
let runServer () =
    let prefix = "srv"
    let use srv = Http.serve "127.0.0.1:0" (fn req ->
        if req.Path == "/json" then
            { Status = 201; Body = $"{prefix}:{req.Method}:{req.Body}" }
        else
            { Status = 200; Body = $"{prefix}:{req.Method}:{req.Path}" }
    )
    let r1 = Http.get $"{srv.url}/one"
    let r2 = Http.post $"{srv.url}/json" "text/plain" "payload"
    let t1 = async { return Http.get $"{srv.url}/c1" }
    let t2 = async { return Http.get $"{srv.url}/c2" }
    let t3 = async { return Http.get $"{srv.url}/c3" }
    let t4 = async { return Http.get $"{srv.url}/c4" }
    let tasks = [t1; t2; t3; t4]
    let g1 = 10
    let g2 = g1 * 2
    let parallelRes = Async.RunSynchronously (Async.Parallel tasks)
    let joined = String.join "," parallelRes
    (srv.url, $"{r1}|{r2}|{joined}|{g2}")

runServer ()
`
		res := runWithAllStdlib(t, src)
		tup, ok := res.(runtime.TupleVal)
		if !ok || len(tup.Elems) != 2 {
			t.Fatalf("expected 2-tuple (url, summary), got %v", res)
		}
		srvURL := tup.Elems[0].(runtime.StringVal).V
		summary := tup.Elems[1].(runtime.StringVal).V
		want := "srv:GET:/one|srv:POST:payload|srv:GET:/c1,srv:GET:/c2,srv:GET:/c3,srv:GET:/c4|20"
		if summary != want {
			t.Fatalf("expected %q, got %q", want, summary)
		}

		// After `let use` scope exits, the server must be shut down.
		client := &http.Client{Timeout: 500 * time.Millisecond}
		resp, err := client.Get(srvURL + "/after")
		if err == nil {
			_ = resp.Body.Close()
			t.Fatalf("expected connection failure after `let use` disposal, but got status %d", resp.StatusCode)
		}
	})

	t.Run("ExplicitStopAndIdempotency", func(t *testing.T) {
		t.Parallel()
		src := `
let srv = Http.serve "127.0.0.1:0" (fn req -> $"echo:{req.Path}")
let a = Http.get $"{srv.url}/first"
let b = Http.get $"{srv.url}/second"
srv.stop ()
srv.stop ()
let afterRes = Http.getResult $"{srv.url}/third"
let afterFailed = Result.isError afterRes
$"{a}|{b}|{afterFailed}"
`
		res := runWithAllStdlib(t, src)
		want := "echo:/first|echo:/second|true"
		if sv, ok := res.(runtime.StringVal); !ok || sv.V != want {
			t.Fatalf("expected %q, got %v", want, res)
		}
	})

	t.Run("ContextCancellationShutsDownServer", func(t *testing.T) {
		t.Parallel()
		prog := ir.NewProgram(8, token.NewStringTable(256, 32))
		vm := runtime.NewVM(prog)
		ctx, cancel := context.WithCancel(context.Background())
		defer cancel()
		vm.SetContext(ctx)
		RegisterAll(vm)

		handler := &runtime.BuiltinVal{
			Name:  "testHandler",
			Arity: 1,
			Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
				return runtime.StringVal{V: "alive"}, nil
			},
		}
		serveFn := vm.Globals[prog.Strings.InternString("Http.serve")]
		cur, err := vm.Apply(serveFn, runtime.StringVal{V: "127.0.0.1:0"})
		if err != nil {
			t.Fatalf("Http.serve partial apply failed: %v", err)
		}
		srvVal, err := vm.Apply(cur, handler)
		if err != nil {
			t.Fatalf("Http.serve failed: %v", err)
		}
		rec := runtime.Deref(srvVal).(*runtime.RecordVal)
		urlVal, _ := rec.GetField(token.NoString, "url")
		srvURL := urlVal.(runtime.StringVal).V

		client := &http.Client{Timeout: 500 * time.Millisecond}
		resp, err := client.Get(srvURL + "/ping")
		if err != nil {
			t.Fatalf("expected server to respond before cancel: %v", err)
		}
		body, _ := io.ReadAll(resp.Body)
		_ = resp.Body.Close()
		if string(body) != "alive" {
			t.Fatalf("expected body \"alive\", got %q", string(body))
		}

		cancel()

		deadline := time.Now().Add(2 * time.Second)
		for {
			r2, err2 := client.Get(srvURL + "/after-cancel")
			if err2 != nil {
				break
			}
			_ = r2.Body.Close()
			if time.Now().After(deadline) {
				t.Fatalf("expected Http.serve to shut down after VM context cancellation")
			}
			time.Sleep(15 * time.Millisecond)
		}
	})

	t.Run("InvalidAddressReturnsError", func(t *testing.T) {
		t.Parallel()
		src := `Http.serve "invalid:addr:999999" (fn req -> "ok")`
		p, root, err := parser.ParseSource([]byte(src), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := types.NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err != nil {
			t.Fatalf("infer failed: %v", err)
		}
		prog := ir.Lower(p.Arena, chk.Types, root)
		vm := runtime.NewVM(prog)
		RegisterAll(vm)
		if _, err := vm.Run(); err == nil {
			t.Fatalf("expected listen error for invalid address")
		}
	})
}

func TestConcurrentStringTableJsonDecodeAndStringMatch(t *testing.T) {
	t.Parallel()
	src := `
let makeTask i =
    async {
        let key = $"k_{i}"
        let payload = "{\"" + key + "\": " + string i + ", \"tag\": \"v_" + string i + "\"}"
        let _decoded = Json.decode payload
        let matched =
            match key with
            | "" -> 0
            | "k_0" -> 1
            | _ -> 2
        let caught =
            try
                failwith $"err_{i}"
            with
            | Failure _ -> 1
        return (matched + caught)
    }
let tasks = List.init 24 makeTask
let results = Async.RunSynchronously (Async.Parallel tasks)
List.fold (fn acc x -> acc + x) 0 results
`
	// k_0 gives 1+1=2; k_1..k_23 (23 items) each give 2+1=3 -> 2 + 69 = 71
	res := runWithAllStdlib(t, src)
	if iv, ok := res.(runtime.IntVal); !ok || iv.V != 71 {
		t.Fatalf("expected 71, got %v", res)
	}
}

func TestM5F07HTTPWorkerPoolIsolationAndConcurrency(t *testing.T) {
	t.Parallel()

	newBaseVM := func() (*runtime.VM, token.StringID, token.StringID, token.StringID, token.StringID) {
		prog := ir.NewProgram(16, token.NewStringTable(256, 32))
		vm := runtime.NewVM(prog)
		RegisterAll(vm)
		return vm,
			prog.Strings.InternString("Method"),
			prog.Strings.InternString("Path"),
			prog.Strings.InternString("Body"),
			prog.Strings.InternString("Status")
	}

	t.Run("StepLimitResetsAcrossPooledRequests", func(t *testing.T) {
		base, mID, pID, bID, sID := newBaseVM()
		base.MaxSteps = 50
		pool := newHTTPWorkerPool(base)

		handler := &runtime.BuiltinVal{
			Name:  "stepHandler",
			Arity: 1,
			Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
				rec := args[0].(*runtime.RecordVal)
				pathVal, _ := rec.GetField(pID, "Path")
				steps := int64(30)
				if pathVal.String() == "/heavy" {
					steps = 80
				}
				if err := v.CheckLimitsBatch(steps); err != nil {
					return nil, err
				}
				resp := runtime.NewRecordVal(2, true)
				resp.Fields = append(resp.Fields,
					runtime.RecordField{ID: sID, Name: "Status", Val: runtime.IntVal{V: 201}},
					runtime.RecordField{ID: bID, Name: "Body", Val: runtime.StringVal{V: "ok"}},
				)
				return resp, nil
			},
		}

		// 10 sequential requests of 30 steps each (total 300 > MaxSteps=50) must all succeed.
		for i := 0; i < 10; i++ {
			rw := httptest.NewRecorder()
			req := httptest.NewRequest(http.MethodGet, "/light", nil)
			handleHTTPRequest(rw, req, base, pool, handler, mID, pID, bID, sID)
			if rw.Code != 201 || rw.Body.String() != "ok" {
				t.Fatalf("req %d: got status=%d body=%q, want 201/ok", i, rw.Code, rw.Body.String())
			}
		}

		// Exceeding MaxSteps fails with 500, and the subsequent request still gets a clean budget.
		rwFail := httptest.NewRecorder()
		handleHTTPRequest(rwFail, httptest.NewRequest(http.MethodGet, "/heavy", nil), base, pool, handler, mID, pID, bID, sID)
		if rwFail.Code != http.StatusInternalServerError {
			t.Fatalf("expected 500 on step limit exceeded, got %d", rwFail.Code)
		}
		rwAfter := httptest.NewRecorder()
		handleHTTPRequest(rwAfter, httptest.NewRequest(http.MethodGet, "/light", nil), base, pool, handler, mID, pID, bID, sID)
		if rwAfter.Code != 201 {
			t.Fatalf("expected clean step budget after error, got %d (%q)", rwAfter.Code, rwAfter.Body.String())
		}
	})

	t.Run("GlobalsMutationsDoNotLeakAcrossRequests", func(t *testing.T) {
		base, mID, pID, bID, sID := newBaseVM()
		existingID := base.Prog.Strings.InternString("sharedConst")
		leakedID := base.Prog.Strings.InternString("leakedKey")
		base.Globals[existingID] = runtime.IntVal{V: 100}
		// Include a non-comparable TupleVal global to prove sameRuntimeValueRef never panics.
		tupleID := base.Prog.Strings.InternString("cfgTuple")
		base.Globals[tupleID] = runtime.TupleVal{Elems: []runtime.Value{runtime.IntVal{V: 1}, runtime.StringVal{V: "a"}}}
		pool := newHTTPWorkerPool(base)

		var reqNum atomic.Int32
		handler := &runtime.BuiltinVal{
			Name:  "mutateGlobalsHandler",
			Arity: 1,
			Fn: func(v *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
				n := reqNum.Add(1)
				if _, leaked := v.Globals[leakedID]; leaked {
					return nil, fmt.Errorf("leaked global observed on request %d", n)
				}
				if got, ok := v.Globals[existingID]; !ok || !runtime.ValuesEqual(got, runtime.IntVal{V: 100}) {
					return nil, fmt.Errorf("mutated existing global observed on request %d: %v", n, got)
				}
				if n == 1 {
					v.Globals[leakedID] = runtime.IntVal{V: 999}
				} else if n == 2 {
					v.Globals[existingID] = runtime.IntVal{V: 777}
				}
				return runtime.StringVal{V: "clean"}, nil
			},
		}

		for i := 0; i < 4; i++ {
			rw := httptest.NewRecorder()
			handleHTTPRequest(rw, httptest.NewRequest(http.MethodGet, "/", nil), base, pool, handler, mID, pID, bID, sID)
			if rw.Code != http.StatusOK || rw.Body.String() != "clean" {
				t.Fatalf("req %d failed: status=%d body=%q", i+1, rw.Code, rw.Body.String())
			}
		}
	})

	t.Run("PanicDoesNotReturnDirtyWorkerToPool", func(t *testing.T) {
		base, mID, pID, bID, sID := newBaseVM()
		leakedID := base.Prog.Strings.InternString("panicLeak")
		pool := newHTTPWorkerPool(base)

		var first atomic.Bool
		handler := &runtime.BuiltinVal{
			Name:  "panicHandler",
			Arity: 1,
			Fn: func(v *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
				if first.CompareAndSwap(false, true) {
					v.Globals[leakedID] = runtime.IntVal{V: 1}
					panic("boom")
				}
				if _, ok := v.Globals[leakedID]; ok {
					return nil, fmt.Errorf("dirty panicked worker was reused")
				}
				return runtime.StringVal{V: "ok"}, nil
			},
		}

		func() {
			defer func() { _ = recover() }()
			handleHTTPRequest(httptest.NewRecorder(), httptest.NewRequest(http.MethodGet, "/", nil), base, pool, handler, mID, pID, bID, sID)
		}()

		rw := httptest.NewRecorder()
		handleHTTPRequest(rw, httptest.NewRequest(http.MethodGet, "/", nil), base, pool, handler, mID, pID, bID, sID)
		if rw.Code != http.StatusOK || rw.Body.String() != "ok" {
			t.Fatalf("post-panic request failed: status=%d body=%q", rw.Code, rw.Body.String())
		}
	})

	t.Run("ConcurrentRequestsRaceFree", func(t *testing.T) {
		base, mID, pID, bID, sID := newBaseVM()
		pool := newHTTPWorkerPool(base)

		handler := &runtime.BuiltinVal{
			Name:  "echoHandler",
			Arity: 1,
			Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
				rec := args[0].(*runtime.RecordVal)
				pathVal, _ := rec.GetField(pID, "Path")
				resp := runtime.NewRecordVal(2, true)
				resp.Fields = append(resp.Fields,
					runtime.RecordField{ID: sID, Name: "Status", Val: runtime.IntVal{V: 202}},
					runtime.RecordField{ID: bID, Name: "Body", Val: pathVal},
				)
				return resp, nil
			},
		}

		var wg sync.WaitGroup
		for g := 0; g < 16; g++ {
			wg.Add(1)
			go func(id int) {
				defer wg.Done()
				for i := 0; i < 40; i++ {
					path := fmt.Sprintf("/g%d/r%d", id, i)
					rw := httptest.NewRecorder()
					handleHTTPRequest(rw, httptest.NewRequest(http.MethodGet, path, nil), base, pool, handler, mID, pID, bID, sID)
					if rw.Code != 202 || rw.Body.String() != path {
						t.Errorf("unexpected response for %s: %d %q", path, rw.Code, rw.Body.String())
						return
					}
				}
			}(g)
		}
		wg.Wait()
	})

	t.Run("SameRuntimeValueRefAllTypes", func(t *testing.T) {
		nan := runtime.FloatVal{V: math.NaN()}
		if !sameRuntimeValueRef(nan, nan) {
			t.Fatalf("expected NaN FloatVal to match itself by bits")
		}
		if !sameRuntimeValueRef(nil, nil) || sameRuntimeValueRef(nil, runtime.Unit) {
			t.Fatalf("nil identity mismatch")
		}
		tup1 := runtime.TupleVal{Elems: []runtime.Value{runtime.IntVal{V: 1}}}
		tup2 := runtime.TupleVal{Elems: []runtime.Value{runtime.IntVal{V: 2}}}
		if !sameRuntimeValueRef(tup1, tup1) || sameRuntimeValueRef(tup1, tup2) {
			t.Fatalf("tuple identity mismatch")
		}
	})
}

func BenchmarkM5F07HandleHTTPRequestPooled(b *testing.B) {
	prog := ir.NewProgram(16, token.NewStringTable(256, 32))
	base := runtime.NewVM(prog)
	RegisterAll(base)
	mID := prog.Strings.InternString("Method")
	pID := prog.Strings.InternString("Path")
	bID := prog.Strings.InternString("Body")
	sID := prog.Strings.InternString("Status")
	pool := newHTTPWorkerPool(base)

	handler := &runtime.BuiltinVal{
		Name:  "benchHandler",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			resp := runtime.NewRecordVal(2, true)
			resp.Fields = append(resp.Fields,
				runtime.RecordField{ID: sID, Name: "Status", Val: runtime.IntVal{V: 200}},
				runtime.RecordField{ID: bID, Name: "Body", Val: runtime.StringVal{V: "ok"}},
			)
			return resp, nil
		},
	}

	req := httptest.NewRequest(http.MethodGet, "/health", nil)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		rw := httptest.NewRecorder()
		req.Body = http.NoBody
		handleHTTPRequest(rw, req, base, pool, handler, mID, pID, bID, sID)
	}
}

func BenchmarkM5F07CloneVMPerRequest(b *testing.B) {
	prog := ir.NewProgram(16, token.NewStringTable(256, 32))
	base := runtime.NewVM(prog)
	RegisterAll(base)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = cloneVMForAsync(base)
	}
}

func makeM5F08SampleFMLPayload(st *token.StringTable) runtime.Value {
	items := make([]runtime.Value, 12)
	for i := 0; i < 12; i++ {
		rec := runtime.NewRecordVal(5, true)
		rec.Fields = append(rec.Fields,
			runtime.RecordField{ID: st.InternString("id"), Name: "id", Val: runtime.IntVal{V: int64(i + 1)}},
			runtime.RecordField{ID: st.InternString("name"), Name: "name", Val: runtime.StringVal{V: fmt.Sprintf("item-%d", i)}},
			runtime.RecordField{ID: st.InternString("score"), Name: "score", Val: runtime.FloatVal{V: float64(i)*1.25 + 0.5}},
			runtime.RecordField{ID: st.InternString("active"), Name: "active", Val: runtime.BoolVal{V: i%2 == 0}},
			runtime.RecordField{ID: st.InternString("tags"), Name: "tags", Val: runtime.SliceToList([]runtime.Value{
				runtime.StringVal{V: "alpha"},
				runtime.StringVal{V: "beta"},
				runtime.IntVal{V: int64(i * 10)},
			})},
		)
		items[i] = rec
	}
	root := runtime.NewRecordVal(4, true)
	root.Fields = append(root.Fields,
		runtime.RecordField{ID: st.InternString("version"), Name: "version", Val: runtime.IntVal{V: 2}},
		runtime.RecordField{ID: st.InternString("ok"), Name: "ok", Val: runtime.BoolVal{V: true}},
		runtime.RecordField{ID: st.InternString("service"), Name: "service", Val: runtime.StringVal{V: "fml-stdlib"}},
		runtime.RecordField{ID: st.InternString("items"), Name: "items", Val: runtime.SliceToList(items)},
	)
	return root
}

func TestM5F08DirectJSONEncodeDecodeParity(t *testing.T) {
	t.Parallel()

	t.Run("EncodeByteParityWithLegacyMarshal", func(t *testing.T) {
		st := token.NewStringTable(64, 32)
		mutRec := runtime.NewRecordVal(2, false)
		mutRec.PutFieldInit(st.InternString("z"), "z", runtime.IntVal{V: 1})
		mutRec.PutFieldInit(st.InternString("a"), "a", runtime.StringVal{V: "mut"})

		bigRec := runtime.NewRecordVal(20, true)
		for i := 19; i >= 0; i-- {
			name := fmt.Sprintf("k%02d", i)
			bigRec.Fields = append(bigRec.Fields, runtime.RecordField{
				ID:   st.InternString(name),
				Name: name,
				Val:  runtime.IntVal{V: int64(i)},
			})
		}

		dict := runtime.NewDictVal(4)
		dict.Set(runtime.StringVal{V: "b"}, runtime.IntVal{V: 2})
		dict.Set(runtime.StringVal{V: "a"}, runtime.StringVal{V: "one"})

		sharedArr := &runtime.ArrayVal{Elems: []runtime.Value{runtime.IntVal{V: 7}}}

		cases := []struct {
			name string
			val  runtime.Value
		}{
			{"unit", runtime.Unit},
			{"bool_true", runtime.BoolVal{V: true}},
			{"bool_false", runtime.BoolVal{V: false}},
			{"int_zero", runtime.IntVal{V: 0}},
			{"int_min", runtime.IntVal{V: math.MinInt64}},
			{"int_max", runtime.IntVal{V: math.MaxInt64}},
			{"float_std", runtime.FloatVal{V: 3.25}},
			{"float_small_exp", runtime.FloatVal{V: 1e-7}},
			{"float_big_exp", runtime.FloatVal{V: 1e22}},
			{"string_ascii", runtime.StringVal{V: "hello world"}},
			{"string_escapes_html_utf8", runtime.StringVal{V: "a\"b\\c\nd\re\tf<g>&h\x00\x08\x1f\u2028\u2029🌍\xff"}},
			{"empty_list", runtime.EmptyList},
			{"empty_array", &runtime.ArrayVal{}},
			{"empty_record", runtime.NewRecordVal(0, true)},
			{"empty_dict", runtime.NewDictVal(0)},
			{"tuple", runtime.TupleVal{Elems: []runtime.Value{runtime.IntVal{V: 1}, runtime.StringVal{V: "x"}, runtime.Unit}}},
			{"shared_dag", runtime.TupleVal{Elems: []runtime.Value{sharedArr, sharedArr}}},
			{"mutable_record", mutRec},
			{"large_record_20", bigRec},
			{"dict", dict},
			{"nested_payload", makeM5F08SampleFMLPayload(st)},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				got, err := encodeFMLJSON(tc.val)
				if err != nil {
					t.Fatalf("encodeFMLJSON failed: %v", err)
				}
				legacyGo, err := fmlValueToGoJSON(tc.val)
				if err != nil {
					t.Fatalf("legacy fmlValueToGoJSON failed: %v", err)
				}
				wantBytes, err := json.Marshal(legacyGo)
				if err != nil {
					t.Fatalf("legacy json.Marshal failed: %v", err)
				}
				if got != string(wantBytes) {
					t.Fatalf("mismatch:\n got: %s\nwant: %s", got, string(wantBytes))
				}
			})
		}
	})

	t.Run("EncodeErrorsAndCycleDetection", func(t *testing.T) {
		st := token.NewStringTable(32, 16)
		// Non-finite floats
		for _, f := range []float64{math.NaN(), math.Inf(1), math.Inf(-1)} {
			if _, err := encodeFMLJSON(runtime.FloatVal{V: f}); err == nil {
				t.Fatalf("expected error encoding float %v", f)
			}
		}
		// Cyclic list (tail cycle)
		n1 := &runtime.ListVal{Head: runtime.IntVal{V: 1}}
		n2 := &runtime.ListVal{Head: runtime.IntVal{V: 2}, Tail: n1}
		n1.Tail = n2
		if _, err := encodeFMLJSON(n1); err == nil || !strings.Contains(strings.ToLower(err.Error()), "cycl") {
			t.Fatalf("expected cyclic List error, got %v", err)
		}
		// Cyclic list via Head
		nHead := &runtime.ListVal{Tail: runtime.EmptyList}
		nHead.Head = nHead
		if _, err := encodeFMLJSON(nHead); err == nil || !strings.Contains(strings.ToLower(err.Error()), "cycl") {
			t.Fatalf("expected cyclic List Head error, got %v", err)
		}
		// Cyclic record
		rec := runtime.NewRecordVal(1, false)
		rec.PutFieldInit(st.InternString("self"), "self", rec)
		if _, err := encodeFMLJSON(rec); err == nil || !strings.Contains(strings.ToLower(err.Error()), "cycl") {
			t.Fatalf("expected cyclic Record error, got %v", err)
		}
		// Unsupported types
		if _, err := encodeFMLJSON(runtime.ADTVal{TagName: "Foo"}); err == nil {
			t.Fatalf("expected error encoding ADT")
		}
		if _, err := encodeFMLJSON(&runtime.NativeVal{Kind: "Map"}); err == nil {
			t.Fatalf("expected error encoding NativeVal")
		}
		if _, err := encodeFMLJSON(&runtime.BuiltinVal{Name: "id"}); err == nil {
			t.Fatalf("expected error encoding BuiltinVal")
		}
	})

	t.Run("DecodeParityWithLegacyDecoder", func(t *testing.T) {
		validInputs := []string{
			`null`,
			`true`,
			`false`,
			`0`,
			`-0`,
			`42`,
			`-123456789012345678`,
			`9223372036854775807`,
			`-9223372036854775808`,
			`9223372036854775808`,
			`999999999999999999999999999999`,
			`1.5`,
			`-0.001`,
			`1e5`,
			`1E-3`,
			`1e309`,
			`""`,
			`"simple"`,
			`"escaped \" \\ \/ \b \f \n \r \t \u0041 \uD83D\uDE00 \uD800 \uD800\u0041"`,
			"\"bad-utf8-\xff-end\"",
			`[]`,
			`[1, 2.5, "three", true, false, null, [10, 20]]`,
			`{}`,
			`{"a": 1, "b": "two", "a": 3}`,
			`{"k0":0,"k1":1,"k2":2,"k3":3,"k4":4,"k5":5,"k6":6,"k7":7,"k8":8,"k9":9,"k10":10,"k11":11,"k12":12,"k13":13,"k14":14,"k15":15,"k16":16,"k17":17,"k0":99}`,
			" \n\t\r {\"nested\": [{\"x\": 1}, {\"y\": true}]} \r\n ",
		}

		for i, input := range validInputs {
			st1 := token.NewStringTable(64, 32)
			st2 := token.NewStringTable(64, 32)
			got, err := decodeFMLJSONStrict(st1, input)
			if err != nil {
				t.Fatalf("valid[%d] %q: decodeFMLJSONStrict failed: %v", i, input, err)
			}
			legacyRaw, err := decodeJSONStrict(input)
			if err != nil {
				t.Fatalf("valid[%d] %q: legacy decodeJSONStrict failed: %v", i, input, err)
			}
			want := goJSONToFMLValue(st2, legacyRaw)
			if !runtime.ValuesEqual(got, want) {
				t.Fatalf("valid[%d] %q mismatch:\n got: %#v\nwant: %#v", i, input, got, want)
			}
		}

		invalidInputs := []string{
			``,
			`   `,
			`true false`,
			`123 trailing`,
			`{"a":1}{"b":2}`,
			`01`,
			`-01`,
			`-`,
			`.5`,
			`1.`,
			`1.e5`,
			`1e`,
			`1e+`,
			`[1,]`,
			`{"a":1,}`,
			`{1:2}`,
			`{"a" 1}`,
			`{"a":}`,
			`[1 2]`,
			`"unterminated`,
			"\"ctrl\x01char\"",
			`"\x41"`,
			`"\u123"`,
			`"\u123g"`,
			`tru`,
			`fals`,
			`nul`,
			`+1`,
		}
		st := token.NewStringTable(32, 16)
		for _, bad := range invalidInputs {
			if _, err := decodeFMLJSONStrict(st, bad); err == nil {
				t.Fatalf("expected error for malformed JSON %q", bad)
			}
		}
	})
}

func BenchmarkM5F08JSONEncodeDirect(b *testing.B) {
	st := token.NewStringTable(64, 32)
	val := makeM5F08SampleFMLPayload(st)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := encodeFMLJSON(val); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F08JSONEncodeLegacyGoAny(b *testing.B) {
	st := token.NewStringTable(64, 32)
	val := makeM5F08SampleFMLPayload(st)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		gv, err := fmlValueToGoJSON(val)
		if err != nil {
			b.Fatal(err)
		}
		if _, err := json.Marshal(gv); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F08JSONDecodeDirect(b *testing.B) {
	st := token.NewStringTable(64, 32)
	raw, err := encodeFMLJSON(makeM5F08SampleFMLPayload(st))
	if err != nil {
		b.Fatal(err)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := decodeFMLJSONStrict(st, raw); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F08JSONDecodeLegacyGoAny(b *testing.B) {
	st := token.NewStringTable(64, 32)
	raw, err := encodeFMLJSON(makeM5F08SampleFMLPayload(st))
	if err != nil {
		b.Fatal(err)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		goVal, err := decodeJSONStrict(raw)
		if err != nil {
			b.Fatal(err)
		}
		_ = goJSONToFMLValue(st, goVal)
	}
}

func TestM5F12CsvDecodeHeaderInterningAndEdgeCases(t *testing.T) {
	t.Parallel()
	prog := ir.NewProgram(8, token.NewStringTable(64, 32))
	vm := runtime.NewVM(prog)
	RegisterIONetJSON(vm)
	csvDecode := vm.Globals[prog.Strings.InternString("Csv.decode")].(*runtime.BuiltinVal)
	fileReadLines := vm.Globals[prog.Strings.InternString("File.readLines")].(*runtime.BuiltinVal)

	// 1. Empty and header-only CSV return EmptyList.
	for _, emptyCSV := range []string{"", "   \n", "a,b,c\n"} {
		res, err := csvDecode.Fn(vm, []runtime.Value{runtime.StringVal{V: emptyCSV}})
		if err != nil {
			t.Fatalf("Csv.decode(%q) failed: %v", emptyCSV, err)
		}
		if lv, ok := res.(*runtime.ListVal); !ok || !lv.Empty {
			t.Fatalf("Csv.decode(%q) expected EmptyList, got %v", emptyCSV, res)
		}
	}

	// 2. Whitespace-padded headers & multiple rows.
	res, err := csvDecode.Fn(vm, []runtime.Value{runtime.StringVal{V: "  id , name , active \n 1 , alpha , true \n 2 , beta , false \n"}})
	if err != nil {
		t.Fatalf("Csv.decode failed: %v", err)
	}
	rows := runtime.ListToSlice(res)
	if len(rows) != 2 {
		t.Fatalf("expected 2 rows, got %d", len(rows))
	}
	r0 := rows[0].(*runtime.RecordVal)
	idVal, ok := r0.GetField(prog.Strings.InternString("id"), "id")
	if !ok || !runtime.ValuesEqual(idVal, runtime.IntVal{V: 1}) {
		t.Fatalf("row0.id = (%v, %v), want 1", idVal, ok)
	}

	// 3. Duplicate headers: last column wins (matching PutFieldInit semantics).
	dupRes, err := csvDecode.Fn(vm, []runtime.Value{runtime.StringVal{V: "h,x,h\n1,2,3\n"}})
	if err != nil {
		t.Fatalf("Csv.decode duplicate headers failed: %v", err)
	}
	dupRows := runtime.ListToSlice(dupRes)
	if len(dupRows) != 1 {
		t.Fatalf("expected 1 row, got %d", len(dupRows))
	}
	hVal, ok := dupRows[0].(*runtime.RecordVal).GetField(prog.Strings.InternString("h"), "h")
	if !ok || !runtime.ValuesEqual(hVal, runtime.IntVal{V: 3}) {
		t.Fatalf("duplicate header h = (%v, %v), want 3", hVal, ok)
	}

	// 4. File.readLines end-to-end with CRLF and trailing newline.
	tmpPath := filepath.Join(t.TempDir(), "lines.txt")
	if err := os.WriteFile(tmpPath, []byte("first\r\nsecond\nthird\r\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	linesVal, err := fileReadLines.Fn(vm, []runtime.Value{runtime.StringVal{V: tmpPath}})
	if err != nil {
		t.Fatalf("File.readLines failed: %v", err)
	}
	linesSlice := runtime.ListToSlice(linesVal)
	if len(linesSlice) != 3 || linesSlice[0].String() != "first" || linesSlice[1].String() != "second" || linesSlice[2].String() != "third" {
		t.Fatalf("File.readLines = %v, want [first second third]", linesSlice)
	}
}

func BenchmarkM5F12CsvDecode(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(64, 32))
	vm := runtime.NewVM(prog)
	RegisterIONetJSON(vm)
	csvDecode := vm.Globals[prog.Strings.InternString("Csv.decode")].(*runtime.BuiltinVal)

	var sb strings.Builder
	sb.WriteString("id,name,score,active,region,tag\n")
	for i := 0; i < 500; i++ {
		sb.WriteString(fmt.Sprintf("%d,item-%d,%.2f,%t,us-east,v1\n", i, i, float64(i)*0.5, i%2 == 0))
	}
	args := []runtime.Value{runtime.StringVal{V: sb.String()}}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := csvDecode.Fn(vm, args); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkM5F14FileReadLines(b *testing.B) {
	prog := ir.NewProgram(8, token.NewStringTable(64, 32))
	vm := runtime.NewVM(prog)
	RegisterIONetJSON(vm)
	fileReadLines := vm.Globals[prog.Strings.InternString("File.readLines")].(*runtime.BuiltinVal)

	var sb strings.Builder
	for i := 0; i < 500; i++ {
		sb.WriteString("sample-file-line-payload\r\n")
	}
	path := filepath.Join(b.TempDir(), "bench_lines.txt")
	if err := os.WriteFile(path, []byte(sb.String()), 0o600); err != nil {
		b.Fatal(err)
	}
	args := []runtime.Value{runtime.StringVal{V: path}}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := fileReadLines.Fn(vm, args); err != nil {
			b.Fatal(err)
		}
	}
}

func TestW3F05JSONNestedDuplicateKeysAndListCollectSlabs(t *testing.T) {
	st := token.NewStringTable(256, 64)
	// Nested object with >16 keys, duplicate keys (both <=16 and >16), and nested arrays.
	var sb strings.Builder
	sb.WriteString(`{"outer": [1, {"k0": 1, "k0": 2`)
	for i := 1; i < 20; i++ {
		fmt.Fprintf(&sb, `, "k%d": %d`, i, i)
	}
	sb.WriteString(`, "k19": 999}, [10, 20, 30]], "outer": [{"a": 1, "b": 2}, {"a": 3, "b": 4}]}`)
	v, err := decodeFMLJSONStrict(st, sb.String())
	if err != nil {
		t.Fatalf("decodeFMLJSONStrict failed: %v", err)
	}
	rec, ok := v.(*runtime.RecordVal)
	if !ok || len(rec.Fields) != 1 {
		t.Fatalf("expected outer 1-field record after duplicate overwrite, got %v", v)
	}
	items := runtime.ListToSlice(rec.Fields[0].Val)
	if len(items) != 2 {
		t.Fatalf("expected 2 elements in overwritten outer array, got %d", len(items))
	}

	// Verify wide object duplicate override preserved without losing outer stack.
	wideJSON := `{"wrap": {` + func() string {
		var w strings.Builder
		for i := 0; i < 20; i++ {
			if i > 0 {
				w.WriteByte(',')
			}
			fmt.Fprintf(&w, `"f%d": %d`, i, i)
		}
		w.WriteString(`,"f0": 100,"f18": 1800`)
		return w.String()
	}() + `}, "tail": [1, 2, 3]}`
	wv, err := decodeFMLJSONStrict(st, wideJSON)
	if err != nil {
		t.Fatalf("wide JSON decode failed: %v", err)
	}
	wRec := wv.(*runtime.RecordVal)
	inner := wRec.Fields[0].Val.(*runtime.RecordVal)
	if len(inner.Fields) != 20 {
		t.Fatalf("expected 20 fields in wide object, got %d", len(inner.Fields))
	}
	f0, _ := inner.GetFieldByID(st.InternString("f0"))
	f18, _ := inner.GetFieldByID(st.InternString("f18"))
	if f0.(runtime.IntVal).V != 100 || f18.(runtime.IntVal).V != 1800 {
		t.Fatalf("wide duplicate override mismatch: f0=%v f18=%v", f0, f18)
	}

	// Verify List.collect across multiple 32-node slabs preserves exact ordering & immutability.
	prog := ir.NewProgram(8, st)
	vm := runtime.NewVM(prog)
	RegisterAll(vm)
	collectFn := vm.Globals[st.InternString("List.collect")].(*runtime.BuiltinVal)
	srcElems := make([]runtime.Value, 40)
	for i := range srcElems {
		srcElems[i] = runtime.IntVal{V: int64(i)}
	}
	mapper := &runtime.BuiltinVal{
		Name:  "dup3",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			n := args[0].(runtime.IntVal).V
			return runtime.SliceToList([]runtime.Value{
				runtime.IntVal{V: n * 10},
				runtime.IntVal{V: n*10 + 1},
				runtime.IntVal{V: n*10 + 2},
			}), nil
		},
	}
	res, err := collectFn.Fn(vm, []runtime.Value{mapper, runtime.SliceToList(srcElems)})
	if err != nil {
		t.Fatalf("List.collect failed: %v", err)
	}
	got := runtime.ListToSlice(res)
	if len(got) != 120 {
		t.Fatalf("expected 120 collected elements, got %d", len(got))
	}
	for i := 0; i < 40; i++ {
		for k := 0; k < 3; k++ {
			want := int64(i*10 + k)
			if got[i*3+k].(runtime.IntVal).V != want {
				t.Fatalf("got[%d]=%v, want %d", i*3+k, got[i*3+k], want)
			}
		}
	}
}
