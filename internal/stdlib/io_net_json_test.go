package stdlib

import (
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"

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
		rec := &runtime.RecordVal{
			Fields: map[token.StringID]runtime.Value{st.InternString("a"): runtime.BoolVal{V: true}},
			ByName: map[string]runtime.Value{"a": runtime.BoolVal{V: true}},
		}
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
			runtime.ADTVal{TagName: "Custom", Payload: runtime.IntVal{V: 5}},
		}}
		raw := fmlValueToGoJSON(tup)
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

