package stdlib

import (
	"bytes"
	"encoding/csv"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"strconv"
	"strings"
	"sync"

	"fml/internal/runtime"
	"fml/internal/token"
)

// RegisterAll binds the complete "batteries-included" standard library
// (Map, Set, Dict, StringBuilder, Seq, Format, Mailbox, Chan, File, Json, Http, Async) into vm.
//
// Jaime says: One call wires the entire runtime library before evaluation starts.
// No dynamic plugin loaders, no package managers, no external dependencies.
func RegisterAll(vm *runtime.VM) {
	RegisterCollections(vm)
	RegisterCombinators(vm)
	RegisterSeq(vm)
	RegisterFormat(vm)
	RegisterMailbox(vm)
	RegisterChannels(vm)
	RegisterIONetJSON(vm)
	RegisterCompAndQuotes(vm)
	RegisterAsync(vm)
}

// RegisterIONetJSON binds Go's os/io, encoding/json, and net/http primitives
// into the FML runtime under the `File`, `Json`, and `Http` modules.
func RegisterIONetJSON(vm *runtime.VM) {
	fileReadText := &runtime.BuiltinVal{
		Name:  "File.readText",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path := runtime.Deref(args[0]).(runtime.StringVal).V
			data, err := os.ReadFile(path)
			if err != nil {
				return nil, fmt.Errorf("File.readText: %w", err)
			}
			return runtime.StringVal{V: string(data)}, nil
		},
	}

	fileWriteText := &runtime.BuiltinVal{
		Name:  "File.writeText",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path := runtime.Deref(args[0]).(runtime.StringVal).V
			content := runtime.Deref(args[1]).String()
			if err := os.WriteFile(path, []byte(content), 0600); err != nil {
				return nil, fmt.Errorf("File.writeText: %w", err)
			}
			return runtime.Unit, nil
		},
	}

	fileExists := &runtime.BuiltinVal{
		Name:  "File.exists",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path := runtime.Deref(args[0]).(runtime.StringVal).V
			_, err := os.Stat(path)
			return runtime.BoolVal{V: err == nil}, nil
		},
	}

	fileOpenReader := &runtime.BuiltinVal{
		Name:  "File.openReader",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path := runtime.Deref(args[0]).(runtime.StringVal).V
			f, err := os.Open(path)
			if err != nil {
				return nil, fmt.Errorf("File.openReader: %w", err)
			}
			data, readErr := io.ReadAll(f)
			if readErr != nil {
				_ = f.Close()
				return nil, readErr
			}
			return &runtime.DisposableVal{
				Inner: runtime.StringVal{V: string(data)},
				OnDispose: func() {
					_ = f.Close()
				},
			}, nil
		},
	}

	defineModuleRecord(vm, "File", map[string]runtime.Value{
		"readText":   fileReadText,
		"writeText":  fileWriteText,
		"exists":     fileExists,
		"openReader": fileOpenReader,
	})

	jsonEncode := &runtime.BuiltinVal{
		Name:  "Json.encode",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			goVal := fmlValueToGoJSON(runtime.Deref(args[0]))
			raw, err := json.Marshal(goVal)
			if err != nil {
				return nil, fmt.Errorf("Json.encode: %w", err)
			}
			return runtime.StringVal{V: string(raw)}, nil
		},
	}

	okTag := vm.Prog.Strings.InternString("Ok")
	errTag := vm.Prog.Strings.InternString("Error")

	jsonDecode := &runtime.BuiltinVal{
		Name:  "Json.decode",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			str := runtime.Deref(args[0]).(runtime.StringVal).V
			dec := json.NewDecoder(strings.NewReader(str))
			dec.UseNumber()
			var raw any
			if err := dec.Decode(&raw); err != nil {
				return nil, fmt.Errorf("Json.decode: %w", err)
			}
			return goJSONToFMLValue(v.Prog.Strings, raw), nil
		},
	}

	jsonTryDecode := &runtime.BuiltinVal{
		Name:  "Json.tryDecode",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			sv, ok := runtime.Deref(args[0]).(runtime.StringVal)
			if !ok {
				return nil, fmt.Errorf("Json.tryDecode expects string")
			}
			dec := json.NewDecoder(strings.NewReader(sv.V))
			dec.UseNumber()
			var raw any
			if err := dec.Decode(&raw); err != nil {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: err.Error()},
				}, nil
			}
			return runtime.ADTVal{
				Tag:     okTag,
				TagName: "Ok",
				Payload: goJSONToFMLValue(v.Prog.Strings, raw),
			}, nil
		},
	}

	defineModuleRecord(vm, "Json", map[string]runtime.Value{
		"encode":    jsonEncode,
		"decode":    jsonDecode,
		"tryDecode": jsonTryDecode,
	})

	httpGet := &runtime.BuiltinVal{
		Name:  "Http.get",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			url := runtime.Deref(args[0]).(runtime.StringVal).V
			resp, err := http.Get(url)
			if err != nil {
				return nil, fmt.Errorf("Http.get: %w", err)
			}
			defer resp.Body.Close()
			body, err := io.ReadAll(resp.Body)
			if err != nil {
				return nil, fmt.Errorf("Http.get read: %w", err)
			}
			return runtime.StringVal{V: string(body)}, nil
		},
	}

	httpGetResult := &runtime.BuiltinVal{
		Name:  "Http.getResult",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			url := runtime.Deref(args[0]).(runtime.StringVal).V
			resp, err := http.Get(url)
			if err != nil {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: err.Error()},
				}, nil
			}
			defer resp.Body.Close()
			body, err := io.ReadAll(resp.Body)
			if err != nil {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: err.Error()},
				}, nil
			}
			if resp.StatusCode >= 400 {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: fmt.Sprintf("HTTP %d: %s", resp.StatusCode, string(body))},
				}, nil
			}
			return runtime.ADTVal{
				Tag:     okTag,
				TagName: "Ok",
				Payload: runtime.StringVal{V: string(body)},
			}, nil
		},
	}

	httpPost := &runtime.BuiltinVal{
		Name:  "Http.post",
		Arity: 3,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			url := runtime.Deref(args[0]).(runtime.StringVal).V
			contentType := runtime.Deref(args[1]).(runtime.StringVal).V
			payload := runtime.Deref(args[2]).String()
			resp, err := http.Post(url, contentType, bytes.NewReader([]byte(payload)))
			if err != nil {
				return nil, fmt.Errorf("Http.post: %w", err)
			}
			defer resp.Body.Close()
			body, err := io.ReadAll(resp.Body)
			if err != nil {
				return nil, fmt.Errorf("Http.post read: %w", err)
			}
			return runtime.StringVal{V: string(body)}, nil
		},
	}

	methodFieldID := vm.Prog.Strings.InternString("Method")
	pathFieldID := vm.Prog.Strings.InternString("Path")
	bodyFieldID := vm.Prog.Strings.InternString("Body")

	httpServeOnce := &runtime.BuiltinVal{
		Name:  "Http.serveOnce",
		Arity: 2,
		Fn: func(parentVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			addr := runtime.Deref(args[0]).(runtime.StringVal).V
			handlerFn := runtime.Deref(args[1])

			ln, err := net.Listen("tcp", addr)
			if err != nil {
				return nil, fmt.Errorf("Http.serveOnce listen: %w", err)
			}

			var closeOnce sync.Once
			var srv *http.Server
			srv = &http.Server{
				Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					defer closeOnce.Do(func() {
						go func() { _ = srv.Close() }()
					})
					reqBody, _ := io.ReadAll(r.Body)
					_ = r.Body.Close()

					reqRec := &runtime.RecordVal{
						Fields: map[token.StringID]runtime.Value{
							methodFieldID: runtime.StringVal{V: r.Method},
							pathFieldID:   runtime.StringVal{V: r.URL.Path},
							bodyFieldID:   runtime.StringVal{V: string(reqBody)},
						},
						ByName: map[string]runtime.Value{
							"Method": runtime.StringVal{V: r.Method},
							"Path":   runtime.StringVal{V: r.URL.Path},
							"Body":   runtime.StringVal{V: string(reqBody)},
						},
					}

					workerVM := cloneVMForAsync(parentVM)
					res, applyErr := workerVM.Apply(handlerFn, reqRec)
					if applyErr != nil {
						w.WriteHeader(http.StatusInternalServerError)
						_, _ = w.Write([]byte(applyErr.Error()))
						return
					}

					status := http.StatusOK
					respBody := ""
					if rec, ok := runtime.Deref(res).(*runtime.RecordVal); ok {
						if stVal, hasSt := rec.GetField(token.NoString, "Status"); hasSt {
							if iv, okInt := runtime.Deref(stVal).(runtime.IntVal); okInt {
								status = int(iv.V)
							}
						}
						if bdVal, hasBd := rec.GetField(token.NoString, "Body"); hasBd {
							if sv, okStr := runtime.Deref(bdVal).(runtime.StringVal); okStr {
								respBody = sv.V
							} else {
								respBody = bdVal.String()
							}
						}
					} else if sv, okStr := runtime.Deref(res).(runtime.StringVal); okStr {
						respBody = sv.V
					} else if res != nil {
						respBody = res.String()
					}

					w.WriteHeader(status)
					_, _ = w.Write([]byte(respBody))
				}),
			}

			go func() {
				_ = srv.Serve(ln)
			}()

			return runtime.StringVal{V: "http://" + ln.Addr().String()}, nil
		},
	}

	defineModuleRecord(vm, "Http", map[string]runtime.Value{
		"get":       httpGet,
		"getResult": httpGetResult,
		"post":      httpPost,
		"serveOnce": httpServeOnce,
	})

	csvDecode := &runtime.BuiltinVal{
		Name:  "Csv.decode",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			raw := runtime.Deref(args[0]).(runtime.StringVal).V
			r := csv.NewReader(strings.NewReader(strings.TrimSpace(raw)))
			records, err := r.ReadAll()
			if err != nil {
				return nil, fmt.Errorf("Csv.decode: %w", err)
			}
			if len(records) == 0 {
				return runtime.EmptyList, nil
			}
			headers := records[0]
			var rows []runtime.Value
			for _, row := range records[1:] {
				fields := make(map[token.StringID]runtime.Value, len(headers))
				byName := make(map[string]runtime.Value, len(headers))
				for i, h := range headers {
					colName := strings.TrimSpace(h)
					var cellStr string
					if i < len(row) {
						cellStr = strings.TrimSpace(row[i])
					}
					val := parseScalarCell(cellStr)
					fid := v.Prog.Strings.InternString(colName)
					fields[fid] = val
					byName[colName] = val
				}
				rows = append(rows, &runtime.RecordVal{Fields: fields, ByName: byName})
			}
			return runtime.SliceToList(rows), nil
		},
	}
	defineModuleRecord(vm, "Csv", map[string]runtime.Value{
		"decode": csvDecode,
	})

	envDecode := &runtime.BuiltinVal{
		Name:  "Env.decode",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			raw := runtime.Deref(args[0]).(runtime.StringVal).V
			fields := make(map[token.StringID]runtime.Value)
			byName := make(map[string]runtime.Value)
			for _, line := range strings.Split(raw, "\n") {
				trimmed := strings.TrimSpace(line)
				if trimmed == "" || strings.HasPrefix(trimmed, "#") {
					continue
				}
				idx := strings.IndexByte(trimmed, '=')
				if idx <= 0 {
					continue
				}
				key := strings.TrimSpace(trimmed[:idx])
				valStr := strings.Trim(strings.TrimSpace(trimmed[idx+1:]), `"'`)
				val := parseScalarCell(valStr)
				fid := v.Prog.Strings.InternString(key)
				fields[fid] = val
				byName[key] = val
			}
			return &runtime.RecordVal{Fields: fields, ByName: byName}, nil
		},
	}
	defineModuleRecord(vm, "Env", map[string]runtime.Value{
		"decode": envDecode,
	})
}

func parseScalarCell(s string) runtime.Value {
	if s == "true" {
		return runtime.BoolVal{V: true}
	}
	if s == "false" {
		return runtime.BoolVal{V: false}
	}
	if iv, err := strconv.ParseInt(s, 10, 64); err == nil {
		return runtime.IntVal{V: iv}
	}
	if strings.Contains(s, ".") {
		if fv, err := strconv.ParseFloat(s, 64); err == nil {
			return runtime.FloatVal{V: fv}
		}
	}
	return runtime.StringVal{V: s}
}

func fmlValueToGoJSON(v runtime.Value) any {
	v = runtime.Deref(v)
	switch tv := v.(type) {
	case runtime.UnitVal:
		return nil
	case runtime.BoolVal:
		return tv.V
	case runtime.IntVal:
		return tv.V
	case runtime.FloatVal:
		return tv.V
	case runtime.StringVal:
		return tv.V
	case runtime.TupleVal:
		out := make([]any, len(tv.Elems))
		for i, e := range tv.Elems {
			out[i] = fmlValueToGoJSON(e)
		}
		return out
	case *runtime.ArrayVal:
		elems := tv.Snapshot()
		out := make([]any, len(elems))
		for i, e := range elems {
			out[i] = fmlValueToGoJSON(e)
		}
		return out
	case *runtime.ListVal:
		out := make([]any, 0)
		curr := tv
		for curr != nil && !curr.Empty {
			out = append(out, fmlValueToGoJSON(curr.Head))
			curr = curr.Tail
		}
		return out
	case *runtime.RecordVal:
		snap := tv.SnapshotByName()
		m := make(map[string]any, len(snap))
		for k, fv := range snap {
			m[k] = fmlValueToGoJSON(fv)
		}
		return m
	case *runtime.DictVal:
		entries := tv.Entries()
		m := make(map[string]any, len(entries))
		for _, e := range entries {
			m[e.Key.String()] = fmlValueToGoJSON(e.Val)
		}
		return m
	default:
		return tv.String()
	}
}

func goJSONToFMLValue(strings *token.StringTable, raw any) runtime.Value {
	switch v := raw.(type) {
	case nil:
		return runtime.Unit
	case bool:
		return runtime.BoolVal{V: v}
	case json.Number:
		if iv, err := v.Int64(); err == nil {
			return runtime.IntVal{V: iv}
		}
		if fv, err := v.Float64(); err == nil {
			return runtime.FloatVal{V: fv}
		}
		return runtime.StringVal{V: v.String()}
	case float64:
		return runtime.FloatVal{V: v}
	case string:
		return runtime.StringVal{V: v}
	case []any:
		items := make([]runtime.Value, len(v))
		for i, elem := range v {
			items[i] = goJSONToFMLValue(strings, elem)
		}
		return runtime.SliceToList(items)
	case map[string]any:
		fields := make(map[token.StringID]runtime.Value, len(v))
		byName := make(map[string]runtime.Value, len(v))
		for k, elem := range v {
			fv := goJSONToFMLValue(strings, elem)
			fid := strings.InternString(k)
			fields[fid] = fv
			byName[k] = fv
		}
		return &runtime.RecordVal{Fields: fields, ByName: byName}
	default:
		return runtime.StringVal{V: fmt.Sprintf("%v", v)}
	}
}
