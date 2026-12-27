package stdlib

import (
	"bytes"
	"context"
	"encoding/csv"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"net"
	"net/http"
	"os"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"fml/internal/runtime"
	"fml/internal/token"
)

const maxHTTPBodyBytes int64 = 64 << 20

var defaultHTTPClient = &http.Client{
	Timeout: 30 * time.Second,
}

func httpContext(vm *runtime.VM) context.Context {
	if vm != nil && vm.Ctx != nil {
		return vm.Ctx
	}
	return context.Background()
}

func expectString(fnName string, v runtime.Value) (string, error) {
	dv := runtime.Deref(v)
	sv, ok := dv.(runtime.StringVal)
	if !ok {
		return "", fmt.Errorf("%s: expected string, got %v", fnName, dv)
	}
	return sv.V, nil
}

func expectInt(fnName string, v runtime.Value) (int64, error) {
	dv := runtime.Deref(v)
	iv, ok := dv.(runtime.IntVal)
	if !ok {
		return 0, fmt.Errorf("%s: expected int, got %v", fnName, dv)
	}
	return iv.V, nil
}

func expectFloat(fnName string, v runtime.Value) (float64, error) {
	dv := runtime.Deref(v)
	fv, ok := dv.(runtime.FloatVal)
	if !ok {
		return 0, fmt.Errorf("%s: expected float, got %v", fnName, dv)
	}
	return fv.V, nil
}

func expectCallable(fnName string, v runtime.Value) (runtime.Value, error) {
	dv := runtime.Deref(v)
	switch dv.(type) {
	case *runtime.ClosureVal, *runtime.BuiltinVal:
		return dv, nil
	default:
		return nil, fmt.Errorf("%s: expected function, got %v", fnName, dv)
	}
}

func readLimitedHTTPBody(r io.Reader, limit int64) ([]byte, error) {
	body, err := io.ReadAll(io.LimitReader(r, limit+1))
	if err != nil {
		return nil, err
	}
	if int64(len(body)) > limit {
		return nil, fmt.Errorf("HTTP body exceeds maximum allowed size (%d bytes)", limit)
	}
	return body, nil
}

func decodeJSONStrict(str string) (any, error) {
	dec := json.NewDecoder(strings.NewReader(str))
	dec.UseNumber()
	var raw any
	if err := dec.Decode(&raw); err != nil {
		return nil, err
	}
	var extra any
	if err := dec.Decode(&extra); err != io.EOF {
		if err == nil {
			return nil, fmt.Errorf("unexpected trailing JSON token")
		}
		return nil, fmt.Errorf("trailing garbage after JSON value: %w", err)
	}
	return raw, nil
}

type httpGlobalEntry struct {
	id  token.StringID
	val runtime.Value
}

// httpWorkerPool recycles cloned worker VMs across HTTP requests while
// guaranteeing per-request isolation of Steps, Allocs, Ctx, and Globals.
type httpWorkerPool struct {
	base        *runtime.VM
	baseGlobals []httpGlobalEntry
	pool        sync.Pool
}

func newHTTPWorkerPool(base *runtime.VM) *httpWorkerPool {
	entries := make([]httpGlobalEntry, 0, len(base.Globals))
	for k, v := range base.Globals {
		entries = append(entries, httpGlobalEntry{id: k, val: v})
	}
	p := &httpWorkerPool{
		base:        base,
		baseGlobals: entries,
	}
	p.pool.New = func() any {
		return cloneVMForAsync(base)
	}
	return p
}

func (p *httpWorkerPool) acquire(reqCtx context.Context) *runtime.VM {
	w := p.pool.Get().(*runtime.VM)
	atomic.StoreInt64(&w.Steps, 0)
	atomic.StoreInt64(&w.Allocs, 0)
	w.Ctx = reqCtx
	return w
}

func (p *httpWorkerPool) release(w *runtime.VM, completed bool) {
	w.Ctx = nil
	if !completed {
		return
	}
	if !p.globalsUnchanged(w.Globals) {
		return
	}
	atomic.StoreInt64(&w.Steps, 0)
	atomic.StoreInt64(&w.Allocs, 0)
	p.pool.Put(w)
}

func (p *httpWorkerPool) globalsUnchanged(g map[token.StringID]runtime.Value) bool {
	if len(g) != len(p.baseGlobals) {
		return false
	}
	for _, e := range p.baseGlobals {
		cur, ok := g[e.id]
		if !ok || !sameRuntimeValueRef(cur, e.val) {
			return false
		}
	}
	return true
}

func sameRuntimeValueRef(a, b runtime.Value) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	switch va := a.(type) {
	case *runtime.BuiltinVal:
		vb, ok := b.(*runtime.BuiltinVal)
		return ok && va == vb
	case *runtime.ClosureVal:
		vb, ok := b.(*runtime.ClosureVal)
		return ok && va == vb
	case *runtime.RecordVal:
		vb, ok := b.(*runtime.RecordVal)
		return ok && va == vb
	case *runtime.NativeVal:
		vb, ok := b.(*runtime.NativeVal)
		return ok && va == vb
	case *runtime.RefCell:
		vb, ok := b.(*runtime.RefCell)
		return ok && va == vb
	case *runtime.ArrayVal:
		vb, ok := b.(*runtime.ArrayVal)
		return ok && va == vb
	case *runtime.ListVal:
		vb, ok := b.(*runtime.ListVal)
		return ok && va == vb
	case *runtime.DictVal:
		vb, ok := b.(*runtime.DictVal)
		return ok && va == vb
	case *runtime.StringBuilderVal:
		vb, ok := b.(*runtime.StringBuilderVal)
		return ok && va == vb
	case *runtime.ChanVal:
		vb, ok := b.(*runtime.ChanVal)
		return ok && va == vb
	case *runtime.DisposableVal:
		vb, ok := b.(*runtime.DisposableVal)
		return ok && va == vb
	case runtime.IntVal:
		vb, ok := b.(runtime.IntVal)
		return ok && va.V == vb.V
	case runtime.BoolVal:
		vb, ok := b.(runtime.BoolVal)
		return ok && va.V == vb.V
	case runtime.StringVal:
		vb, ok := b.(runtime.StringVal)
		return ok && va.V == vb.V
	case runtime.FloatVal:
		vb, ok := b.(runtime.FloatVal)
		return ok && math.Float64bits(va.V) == math.Float64bits(vb.V)
	case runtime.UnitVal:
		_, ok := b.(runtime.UnitVal)
		return ok
	default:
		return runtime.ValuesEqual(a, b)
	}
}

func handleHTTPRequest(
	w http.ResponseWriter,
	r *http.Request,
	baseWorkerVM *runtime.VM,
	workerPool *httpWorkerPool,
	handlerFn runtime.Value,
	methodFieldID, pathFieldID, bodyFieldID, statusFieldID token.StringID,
) {
	var reqBodyStr string
	if r.Body != nil {
		if r.Body != http.NoBody {
			reqBody, readErr := readLimitedHTTPBody(r.Body, maxHTTPBodyBytes)
			_ = r.Body.Close()
			if readErr != nil {
				w.WriteHeader(http.StatusRequestEntityTooLarge)
				_, _ = io.WriteString(w, readErr.Error())
				return
			}
			if len(reqBody) > 0 {
				reqBodyStr = string(reqBody)
			}
		} else {
			_ = r.Body.Close()
		}
	}

	reqRec := runtime.NewRecordVal(3, true)
	reqRec.Fields = append(reqRec.Fields,
		runtime.RecordField{ID: methodFieldID, Name: "Method", Val: runtime.StringVal{V: r.Method}},
		runtime.RecordField{ID: pathFieldID, Name: "Path", Val: runtime.StringVal{V: r.URL.Path}},
		runtime.RecordField{ID: bodyFieldID, Name: "Body", Val: runtime.StringVal{V: reqBodyStr}},
	)

	reqCtx := r.Context()
	if baseWorkerVM.Ctx != nil {
		var cancel context.CancelFunc
		reqCtx, cancel = context.WithCancel(reqCtx)
		stop := context.AfterFunc(baseWorkerVM.Ctx, cancel)
		defer func() {
			stop()
			cancel()
		}()
	}

	var res runtime.Value
	var applyErr error
	if workerPool != nil {
		workerVM := workerPool.acquire(reqCtx)
		completed := false
		defer func() {
			workerPool.release(workerVM, completed)
		}()
		res, applyErr = workerVM.Apply(handlerFn, reqRec)
		completed = true
	} else {
		workerVM := baseWorkerVM
		atomic.StoreInt64(&workerVM.Steps, 0)
		atomic.StoreInt64(&workerVM.Allocs, 0)
		workerVM.Ctx = reqCtx
		defer func() {
			workerVM.Ctx = nil
		}()
		res, applyErr = workerVM.Apply(handlerFn, reqRec)
	}
	if applyErr != nil {
		w.WriteHeader(http.StatusInternalServerError)
		_, _ = io.WriteString(w, applyErr.Error())
		return
	}

	status := http.StatusOK
	respBody := ""
	if rec, ok := runtime.Deref(res).(*runtime.RecordVal); ok {
		if stVal, hasSt := rec.GetField(statusFieldID, "Status"); hasSt {
			if iv, okInt := runtime.Deref(stVal).(runtime.IntVal); okInt {
				if iv.V < 100 || iv.V > 999 {
					w.WriteHeader(http.StatusInternalServerError)
					_, _ = io.WriteString(w, fmt.Sprintf("invalid HTTP status code %d: must be in [100, 999]", iv.V))
					return
				}
				status = int(iv.V)
			}
		}
		if bdVal, hasBd := rec.GetField(bodyFieldID, "Body"); hasBd {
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
	_, _ = io.WriteString(w, respBody)
}

// RegisterAll binds the complete standard library (Map, Set, Dict, StringBuilder,
// Seq, Format, Mailbox, Chan, File, Json, Http, Async) into vm before evaluation starts.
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
			path, err := expectString("File.readText", args[0])
			if err != nil {
				return nil, err
			}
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
			path, err := expectString("File.writeText", args[0])
			if err != nil {
				return nil, err
			}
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
			path, err := expectString("File.exists", args[0])
			if err != nil {
				return nil, err
			}
			_, err = os.Stat(path)
			return runtime.BoolVal{V: err == nil}, nil
		},
	}

	fileOpenReader := &runtime.BuiltinVal{
		Name:  "File.openReader",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path, err := expectString("File.openReader", args[0])
			if err != nil {
				return nil, err
			}
			f, err := os.Open(path)
			if err != nil {
				return nil, fmt.Errorf("File.openReader: %w", err)
			}
			data, readErr := io.ReadAll(f)
			closeErr := f.Close()
			if readErr != nil {
				return nil, fmt.Errorf("File.openReader: %w", readErr)
			}
			if closeErr != nil {
				return nil, fmt.Errorf("File.openReader: %w", closeErr)
			}
			var disposeOnce sync.Once
			return &runtime.DisposableVal{
				Inner: runtime.StringVal{V: string(data)},
				OnDispose: func() {
					disposeOnce.Do(func() {})
				},
			}, nil
		},
	}

	fileAppendText := &runtime.BuiltinVal{
		Name:  "File.appendText",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path, err := expectString("File.appendText", args[0])
			if err != nil {
				return nil, err
			}
			content := runtime.Deref(args[1]).String()
			f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0600)
			if err != nil {
				return nil, fmt.Errorf("File.appendText: %w", err)
			}
			_, werr := f.WriteString(content)
			cerr := f.Close()
			if werr != nil {
				return nil, fmt.Errorf("File.appendText: %w", werr)
			}
			if cerr != nil {
				return nil, fmt.Errorf("File.appendText: %w", cerr)
			}
			return runtime.Unit, nil
		},
	}

	fileDelete := &runtime.BuiltinVal{
		Name:  "File.delete",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path, err := expectString("File.delete", args[0])
			if err != nil {
				return nil, err
			}
			if err := os.Remove(path); err != nil {
				return nil, fmt.Errorf("File.delete: %w", err)
			}
			return runtime.Unit, nil
		},
	}

	fileReadDir := &runtime.BuiltinVal{
		Name:  "File.readDir",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path, err := expectString("File.readDir", args[0])
			if err != nil {
				return nil, err
			}
			entries, err := os.ReadDir(path)
			if err != nil {
				return nil, fmt.Errorf("File.readDir: %w", err)
			}
			elems := make([]runtime.Value, len(entries))
			for i, e := range entries {
				elems[i] = runtime.StringVal{V: e.Name()}
			}
			return runtime.SliceToList(elems), nil
		},
	}

	fileReadLines := &runtime.BuiltinVal{
		Name:  "File.readLines",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			path, err := expectString("File.readLines", args[0])
			if err != nil {
				return nil, err
			}
			data, err := os.ReadFile(path)
			if err != nil {
				return nil, fmt.Errorf("File.readLines: %w", err)
			}
			text := strings.ReplaceAll(string(data), "\r\n", "\n")
			text = strings.TrimSuffix(text, "\n")
			if text == "" {
				return runtime.EmptyList, nil
			}
			parts := strings.Split(text, "\n")
			elems := make([]runtime.Value, len(parts))
			for i, line := range parts {
				elems[i] = runtime.StringVal{V: line}
			}
			return runtime.SliceToList(elems), nil
		},
	}

	defineModuleRecord(vm, "File", map[string]runtime.Value{
		"readText":   fileReadText,
		"writeText":  fileWriteText,
		"appendText": fileAppendText,
		"delete":     fileDelete,
		"readDir":    fileReadDir,
		"readLines":  fileReadLines,
		"exists":     fileExists,
		"openReader": fileOpenReader,
	})

	jsonEncode := &runtime.BuiltinVal{
		Name:  "Json.encode",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			goVal, err := fmlValueToGoJSON(runtime.Deref(args[0]))
			if err != nil {
				return nil, fmt.Errorf("Json.encode: %w", err)
			}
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
			str, err := expectString("Json.decode", args[0])
			if err != nil {
				return nil, err
			}
			raw, err := decodeJSONStrict(str)
			if err != nil {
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
			raw, err := decodeJSONStrict(sv.V)
			if err != nil {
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
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			url, err := expectString("Http.get", args[0])
			if err != nil {
				return nil, err
			}
			req, err := http.NewRequestWithContext(httpContext(v), http.MethodGet, url, nil)
			if err != nil {
				return nil, fmt.Errorf("Http.get: %w", err)
			}
			resp, err := defaultHTTPClient.Do(req)
			if err != nil {
				return nil, fmt.Errorf("Http.get: %w", err)
			}
			defer resp.Body.Close()
			body, err := readLimitedHTTPBody(resp.Body, maxHTTPBodyBytes)
			if err != nil {
				return nil, fmt.Errorf("Http.get read: %w", err)
			}
			return runtime.StringVal{V: string(body)}, nil
		},
	}

	httpGetResult := &runtime.BuiltinVal{
		Name:  "Http.getResult",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			url, err := expectString("Http.getResult", args[0])
			if err != nil {
				return nil, err
			}
			req, err := http.NewRequestWithContext(httpContext(v), http.MethodGet, url, nil)
			if err != nil {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: err.Error()},
				}, nil
			}
			resp, err := defaultHTTPClient.Do(req)
			if err != nil {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: err.Error()},
				}, nil
			}
			defer resp.Body.Close()
			body, err := readLimitedHTTPBody(resp.Body, maxHTTPBodyBytes)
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
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			url, err := expectString("Http.post", args[0])
			if err != nil {
				return nil, err
			}
			contentType, err := expectString("Http.post", args[1])
			if err != nil {
				return nil, err
			}
			payload := runtime.Deref(args[2]).String()
			req, err := http.NewRequestWithContext(httpContext(v), http.MethodPost, url, bytes.NewReader([]byte(payload)))
			if err != nil {
				return nil, fmt.Errorf("Http.post: %w", err)
			}
			req.Header.Set("Content-Type", contentType)
			resp, err := defaultHTTPClient.Do(req)
			if err != nil {
				return nil, fmt.Errorf("Http.post: %w", err)
			}
			defer resp.Body.Close()
			body, err := readLimitedHTTPBody(resp.Body, maxHTTPBodyBytes)
			if err != nil {
				return nil, fmt.Errorf("Http.post read: %w", err)
			}
			return runtime.StringVal{V: string(body)}, nil
		},
	}

	methodFieldID := vm.Prog.Strings.InternString("Method")
	pathFieldID := vm.Prog.Strings.InternString("Path")
	bodyFieldID := vm.Prog.Strings.InternString("Body")
	statusFieldID := vm.Prog.Strings.InternString("Status")
	urlFieldID := vm.Prog.Strings.InternString("url")
	stopFieldID := vm.Prog.Strings.InternString("stop")

	httpServeOnce := &runtime.BuiltinVal{
		Name:  "Http.serveOnce",
		Arity: 2,
		Fn: func(parentVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			addr, err := expectString("Http.serveOnce", args[0])
			if err != nil {
				return nil, err
			}
			handlerFn, err := expectCallable("Http.serveOnce", args[1])
			if err != nil {
				return nil, err
			}

			// Snapshot parentVM globals synchronously before spawning the server goroutine
			// so concurrent execution in parentVM cannot race with HTTP request handling.
			baseWorkerVM := cloneVMForAsync(parentVM)

			ln, err := net.Listen("tcp", addr)
			if err != nil {
				return nil, fmt.Errorf("Http.serveOnce listen: %w", err)
			}

			doneCh := make(chan struct{})
			var served atomic.Bool
			var stopOnce sync.Once
			var srv *http.Server
			stopFn := func() {
				stopOnce.Do(func() {
					shutCtx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
					defer cancel()
					if err := srv.Shutdown(shutCtx); err != nil {
						_ = srv.Close()
					}
					_ = ln.Close()
					<-doneCh
				})
			}

			srv = &http.Server{
				ReadHeaderTimeout: 10 * time.Second,
				ReadTimeout:       30 * time.Second,
				WriteTimeout:      30 * time.Second,
				Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					if !served.CompareAndSwap(false, true) {
						w.WriteHeader(http.StatusServiceUnavailable)
						_, _ = w.Write([]byte("server is shutting down"))
						return
					}
					defer func() {
						go stopFn()
					}()
					handleHTTPRequest(w, r, baseWorkerVM, nil, handlerFn, methodFieldID, pathFieldID, bodyFieldID, statusFieldID)
				}),
			}

			go func() {
				defer close(doneCh)
				_ = srv.Serve(ln)
			}()

			if parentVM.Ctx != nil {
				ctx := parentVM.Ctx
				go func() {
					select {
					case <-ctx.Done():
						stopFn()
					case <-doneCh:
					}
				}()
			}

			return &runtime.DisposableVal{
				Inner:     runtime.StringVal{V: "http://" + ln.Addr().String()},
				OnDispose: stopFn,
			}, nil
		},
	}

	httpServe := &runtime.BuiltinVal{
		Name:  "Http.serve",
		Arity: 2,
		Fn: func(parentVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			addr, err := expectString("Http.serve", args[0])
			if err != nil {
				return nil, err
			}
			handlerFn, err := expectCallable("Http.serve", args[1])
			if err != nil {
				return nil, err
			}

			// Snapshot parentVM globals synchronously before starting the server goroutine
			// so concurrent execution in parentVM cannot race with HTTP request handling.
			baseWorkerVM := cloneVMForAsync(parentVM)
			workerPool := newHTTPWorkerPool(baseWorkerVM)

			ln, err := net.Listen("tcp", addr)
			if err != nil {
				return nil, fmt.Errorf("Http.serve listen: %w", err)
			}

			srv := &http.Server{
				ReadHeaderTimeout: 10 * time.Second,
				ReadTimeout:       30 * time.Second,
				WriteTimeout:      30 * time.Second,
				Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					handleHTTPRequest(w, r, baseWorkerVM, workerPool, handlerFn, methodFieldID, pathFieldID, bodyFieldID, statusFieldID)
				}),
			}

			doneCh := make(chan struct{})
			var stopOnce sync.Once
			stopFn := func() {
				stopOnce.Do(func() {
					shutCtx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
					defer cancel()
					if err := srv.Shutdown(shutCtx); err != nil {
						_ = srv.Close()
					}
					_ = ln.Close()
					<-doneCh
				})
			}

			go func() {
				defer close(doneCh)
				_ = srv.Serve(ln)
			}()

			if parentVM.Ctx != nil {
				ctx := parentVM.Ctx
				go func() {
					select {
					case <-ctx.Done():
						stopFn()
					case <-doneCh:
					}
				}()
			}

			serverRec := runtime.NewRecordVal(2, true)
			serverRec.Fields = append(serverRec.Fields,
				runtime.RecordField{ID: urlFieldID, Name: "url", Val: runtime.StringVal{V: "http://" + ln.Addr().String()}},
				runtime.RecordField{
					ID:   stopFieldID,
					Name: "stop",
					Val: &runtime.BuiltinVal{
						Name:  "Http.Server.stop",
						Arity: 1,
						Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
							stopFn()
							return runtime.Unit, nil
						},
					},
				},
			)

			return &runtime.DisposableVal{
				Inner:     serverRec,
				OnDispose: stopFn,
			}, nil
		},
	}

	httpRequest := &runtime.BuiltinVal{
		Name:  "Http.request",
		Arity: 4,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			method, err := expectString("Http.request", args[0])
			if err != nil {
				return nil, err
			}
			url, err := expectString("Http.request", args[1])
			if err != nil {
				return nil, err
			}
			contentType, err := expectString("Http.request", args[2])
			if err != nil {
				return nil, err
			}
			payload := runtime.Deref(args[3]).String()
			var bodyReader io.Reader
			if payload != "" {
				bodyReader = bytes.NewReader([]byte(payload))
			}
			req, err := http.NewRequestWithContext(httpContext(v), method, url, bodyReader)
			if err != nil {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: err.Error()},
				}, nil
			}
			if contentType != "" {
				req.Header.Set("Content-Type", contentType)
			}
			resp, err := defaultHTTPClient.Do(req)
			if err != nil {
				return runtime.ADTVal{
					Tag:     errTag,
					TagName: "Error",
					Payload: runtime.StringVal{V: err.Error()},
				}, nil
			}
			defer resp.Body.Close()
			body, err := readLimitedHTTPBody(resp.Body, maxHTTPBodyBytes)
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

	defineModuleRecord(vm, "Http", map[string]runtime.Value{
		"get":       httpGet,
		"getResult": httpGetResult,
		"post":      httpPost,
		"request":   httpRequest,
		"serve":     httpServe,
		"serveOnce": httpServeOnce,
	})

	csvDecode := &runtime.BuiltinVal{
		Name:  "Csv.decode",
		Arity: 1,
		Fn: func(v *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			raw, err := expectString("Csv.decode", args[0])
			if err != nil {
				return nil, err
			}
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
				rec := runtime.NewRecordVal(len(headers), true)
				for i, h := range headers {
					colName := strings.TrimSpace(h)
					var cellStr string
					if i < len(row) {
						cellStr = strings.TrimSpace(row[i])
					}
					val := parseScalarCell(cellStr)
					fid := v.Prog.Strings.InternString(colName)
					rec.PutFieldInit(fid, colName, val)
				}
				rows = append(rows, rec)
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
			raw, err := expectString("Env.decode", args[0])
			if err != nil {
				return nil, err
			}
			normalized := strings.ReplaceAll(raw, "\r\n", "\n")
			normalized = strings.ReplaceAll(normalized, "\r", "\n")
			rec := runtime.NewRecordVal(4, true)
			for _, line := range strings.Split(normalized, "\n") {
				trimmed := strings.TrimSpace(line)
				if trimmed == "" || strings.HasPrefix(trimmed, "#") {
					continue
				}
				if strings.HasPrefix(trimmed, "export ") || strings.HasPrefix(trimmed, "export\t") {
					trimmed = strings.TrimSpace(trimmed[len("export"):])
				}
				idx := strings.IndexByte(trimmed, '=')
				if idx <= 0 {
					continue
				}
				key := strings.TrimSpace(trimmed[:idx])
				valStr := strings.TrimSpace(trimmed[idx+1:])
				if len(valStr) >= 2 && ((valStr[0] == '"' && valStr[len(valStr)-1] == '"') || (valStr[0] == '\'' && valStr[len(valStr)-1] == '\'')) {
					valStr = valStr[1 : len(valStr)-1]
				}
				val := parseScalarCell(valStr)
				fid := v.Prog.Strings.InternString(key)
				rec.PutFieldInit(fid, key, val)
			}
			return rec, nil
		},
	}
	defineModuleRecord(vm, "Env", map[string]runtime.Value{
		"decode": envDecode,
	})
}

func hasLeadingZeroInt(s string) bool {
	body := s
	if len(body) > 0 && (body[0] == '-' || body[0] == '+') {
		body = body[1:]
	}
	return len(body) > 1 && body[0] == '0'
}

func parseScalarCell(s string) runtime.Value {
	if s == "true" {
		return runtime.BoolVal{V: true}
	}
	if s == "false" {
		return runtime.BoolVal{V: false}
	}
	if !hasLeadingZeroInt(s) {
		if iv, err := strconv.ParseInt(s, 10, 64); err == nil {
			return runtime.IntVal{V: iv}
		}
	}
	if strings.ContainsAny(s, ".eE") {
		if fv, err := strconv.ParseFloat(s, 64); err == nil {
			return runtime.FloatVal{V: fv}
		}
	}
	return runtime.StringVal{V: s}
}

func fmlValueToGoJSON(v runtime.Value) (any, error) {
	return fmlValueToGoJSONVisited(v, make(map[any]bool))
}

func fmlValueToGoJSONVisited(v runtime.Value, visited map[any]bool) (any, error) {
	v = runtime.Deref(v)
	switch tv := v.(type) {
	case runtime.UnitVal:
		return nil, nil
	case runtime.BoolVal:
		return tv.V, nil
	case runtime.IntVal:
		return tv.V, nil
	case runtime.FloatVal:
		return tv.V, nil
	case runtime.StringVal:
		return tv.V, nil
	case runtime.TupleVal:
		out := make([]any, len(tv.Elems))
		for i, e := range tv.Elems {
			gv, err := fmlValueToGoJSONVisited(e, visited)
			if err != nil {
				return nil, err
			}
			out[i] = gv
		}
		return out, nil
	case *runtime.ArrayVal:
		if visited[tv] {
			return nil, fmt.Errorf("cyclic reference detected in Array")
		}
		visited[tv] = true
		defer delete(visited, tv)
		elems := tv.Snapshot()
		out := make([]any, len(elems))
		for i, e := range elems {
			gv, err := fmlValueToGoJSONVisited(e, visited)
			if err != nil {
				return nil, err
			}
			out[i] = gv
		}
		return out, nil
	case *runtime.ListVal:
		out := make([]any, 0)
		var listNodes []*runtime.ListVal
		defer func() {
			for _, n := range listNodes {
				delete(visited, n)
			}
		}()
		curr := tv
		for curr != nil && !curr.Empty {
			if visited[curr] {
				return nil, fmt.Errorf("cyclic reference detected in List")
			}
			visited[curr] = true
			listNodes = append(listNodes, curr)
			gv, err := fmlValueToGoJSONVisited(curr.Head, visited)
			if err != nil {
				return nil, err
			}
			out = append(out, gv)
			curr = curr.Tail
		}
		return out, nil
	case *runtime.RecordVal:
		if visited[tv] {
			return nil, fmt.Errorf("cyclic reference detected in Record")
		}
		visited[tv] = true
		defer delete(visited, tv)
		snap := tv.SnapshotByName()
		m := make(map[string]any, len(snap))
		for k, fv := range snap {
			gv, err := fmlValueToGoJSONVisited(fv, visited)
			if err != nil {
				return nil, err
			}
			m[k] = gv
		}
		return m, nil
	case *runtime.DictVal:
		if visited[tv] {
			return nil, fmt.Errorf("cyclic reference detected in Dict")
		}
		visited[tv] = true
		defer delete(visited, tv)
		entries := tv.Entries()
		m := make(map[string]any, len(entries))
		for _, e := range entries {
			gv, err := fmlValueToGoJSONVisited(e.Val, visited)
			if err != nil {
				return nil, err
			}
			m[e.Key.String()] = gv
		}
		return m, nil
	case runtime.ADTVal:
		return nil, fmt.Errorf("unsupported type ADT (%s) for JSON encoding", tv.TagName)
	case *runtime.NativeVal:
		return nil, fmt.Errorf("unsupported type %s for JSON encoding", tv.Kind)
	case *runtime.ClosureVal, *runtime.BuiltinVal:
		return nil, fmt.Errorf("unsupported type function for JSON encoding")
	default:
		return nil, fmt.Errorf("unsupported type %T for JSON encoding", tv)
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
		rec := runtime.NewRecordVal(len(v), true)
		for k, elem := range v {
			fv := goJSONToFMLValue(strings, elem)
			fid := strings.InternString(k)
			rec.Fields = append(rec.Fields, runtime.RecordField{ID: fid, Name: k, Val: fv})
		}
		return rec
	default:
		return runtime.StringVal{V: fmt.Sprintf("%v", v)}
	}
}
