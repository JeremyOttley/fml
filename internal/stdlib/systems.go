package stdlib

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"sort"

	"fml/internal/runtime"
	"fml/internal/token"
)

// RegisterSystems binds the `Path`, `Process`, `Url`, and `Rand` modules
// using only the Go standard library.
func RegisterSystems(vm *runtime.VM) {
	registerPathModule(vm)
	registerProcessModule(vm)
	registerUrlModule(vm)
	registerRandModule(vm)
}

func makeOk(okTag, _ token.StringID, v runtime.Value) runtime.Value {
	return runtime.ADTVal{Tag: okTag, TagName: "Ok", Payload: v}
}

func makeErr(_, errTag token.StringID, msg string) runtime.Value {
	return runtime.ADTVal{Tag: errTag, TagName: "Error", Payload: runtime.StringVal{V: msg}}
}

func expectStringList(fnName string, v runtime.Value) ([]string, error) {
	lv, ok := runtime.Deref(v).(*runtime.ListVal)
	if !ok {
		return nil, fmt.Errorf("%s: expected string list, got %v", fnName, v)
	}
	var out []string
	for cur := lv; cur != nil && !cur.Empty; cur = cur.Tail {
		s, err := expectString(fnName, cur.Head)
		if err != nil {
			return nil, err
		}
		out = append(out, s)
	}
	return out, nil
}

func registerPathModule(vm *runtime.VM) {
	okTag := vm.Prog.Strings.InternString("Ok")
	errTag := vm.Prog.Strings.InternString("Error")

	pathJoin := &runtime.BuiltinVal{
		Name:  "Path.join",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			a, err := expectString("Path.join", args[0])
			if err != nil {
				return nil, err
			}
			b, err := expectString("Path.join", args[1])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: filepath.Join(a, b)}, nil
		},
	}

	pathJoinList := &runtime.BuiltinVal{
		Name:  "Path.joinList",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			parts, err := expectStringList("Path.joinList", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: filepath.Join(parts...)}, nil
		},
	}

	pathDir := &runtime.BuiltinVal{
		Name:  "Path.dir",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			p, err := expectString("Path.dir", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: filepath.Dir(p)}, nil
		},
	}

	pathBase := &runtime.BuiltinVal{
		Name:  "Path.base",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			p, err := expectString("Path.base", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: filepath.Base(p)}, nil
		},
	}

	pathExt := &runtime.BuiltinVal{
		Name:  "Path.ext",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			p, err := expectString("Path.ext", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: filepath.Ext(p)}, nil
		},
	}

	pathClean := &runtime.BuiltinVal{
		Name:  "Path.clean",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			p, err := expectString("Path.clean", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: filepath.Clean(p)}, nil
		},
	}

	pathAbs := &runtime.BuiltinVal{
		Name:  "Path.abs",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			p, err := expectString("Path.abs", args[0])
			if err != nil {
				return nil, err
			}
			abs, err := filepath.Abs(p)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			return makeOk(okTag, errTag, runtime.StringVal{V: abs}), nil
		},
	}

	pathIsAbs := &runtime.BuiltinVal{
		Name:  "Path.isAbs",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			p, err := expectString("Path.isAbs", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.BoolVal{V: filepath.IsAbs(p)}, nil
		},
	}

	pathRel := &runtime.BuiltinVal{
		Name:  "Path.rel",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			base, err := expectString("Path.rel", args[0])
			if err != nil {
				return nil, err
			}
			target, err := expectString("Path.rel", args[1])
			if err != nil {
				return nil, err
			}
			rel, err := filepath.Rel(base, target)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			return makeOk(okTag, errTag, runtime.StringVal{V: rel}), nil
		},
	}

	pathSplitExt := &runtime.BuiltinVal{
		Name:  "Path.splitExt",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			p, err := expectString("Path.splitExt", args[0])
			if err != nil {
				return nil, err
			}
			ext := filepath.Ext(p)
			stem := p[:len(p)-len(ext)]
			return runtime.TupleVal{Elems: []runtime.Value{
				runtime.StringVal{V: stem},
				runtime.StringVal{V: ext},
			}}, nil
		},
	}

	pathIsMatch := &runtime.BuiltinVal{
		Name:  "Path.isMatch",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			pat, err := expectString("Path.isMatch", args[0])
			if err != nil {
				return nil, err
			}
			name, err := expectString("Path.isMatch", args[1])
			if err != nil {
				return nil, err
			}
			matched, err := filepath.Match(pat, name)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			return makeOk(okTag, errTag, runtime.BoolVal{V: matched}), nil
		},
	}

	defineModuleRecord(vm, "Path", map[string]runtime.Value{
		"join":     pathJoin,
		"joinList": pathJoinList,
		"dir":      pathDir,
		"base":     pathBase,
		"ext":      pathExt,
		"clean":    pathClean,
		"abs":      pathAbs,
		"isAbs":    pathIsAbs,
		"rel":      pathRel,
		"splitExt": pathSplitExt,
		"isMatch":  pathIsMatch,
	})
}

func registerProcessModule(vm *runtime.VM) {
	okTag := vm.Prog.Strings.InternString("Ok")
	errTag := vm.Prog.Strings.InternString("Error")
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")
	exitCodeID := vm.Prog.Strings.InternString("exitCode")
	stdoutID := vm.Prog.Strings.InternString("stdout")
	stderrID := vm.Prog.Strings.InternString("stderr")

	runExec := func(curVM *runtime.VM, timeoutMs int64, cwd, name string, cmdArgs []string) runtime.Value {
		baseCtx := context.Background()
		if curVM != nil && curVM.Ctx != nil {
			baseCtx = curVM.Ctx
		}
		ctx := baseCtx
		var cancel context.CancelFunc
		if timeoutMs > 0 {
			ctx, cancel = context.WithTimeout(baseCtx, clampMillisToDuration(timeoutMs))
			defer cancel()
		}
		cmd := exec.CommandContext(ctx, name, cmdArgs...)
		if cwd != "" {
			cmd.Dir = cwd
		}
		var outBuf, errBuf bytes.Buffer
		cmd.Stdout = &outBuf
		cmd.Stderr = &errBuf
		err := cmd.Run()
		exitCode := 0
		if err != nil {
			if ctx.Err() != nil {
				return makeErr(okTag, errTag, ctx.Err().Error())
			}
			var exitErr *exec.ExitError
			if errors.As(err, &exitErr) {
				exitCode = exitErr.ExitCode()
			} else {
				return makeErr(okTag, errTag, err.Error())
			}
		}
		rec := runtime.NewRecordVal(3, true)
		rec.Fields = append(rec.Fields,
			runtime.RecordField{ID: exitCodeID, Name: "exitCode", Val: runtime.IntVal{V: int64(exitCode)}},
			runtime.RecordField{ID: stdoutID, Name: "stdout", Val: runtime.StringVal{V: outBuf.String()}},
			runtime.RecordField{ID: stderrID, Name: "stderr", Val: runtime.StringVal{V: errBuf.String()}},
		)
		return makeOk(okTag, errTag, rec)
	}

	procRun := &runtime.BuiltinVal{
		Name:  "Process.run",
		Arity: 2,
		Fn: func(curVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			name, err := expectString("Process.run", args[0])
			if err != nil {
				return nil, err
			}
			cmdArgs, err := expectStringList("Process.run", args[1])
			if err != nil {
				return nil, err
			}
			return runExec(curVM, 0, "", name, cmdArgs), nil
		},
	}

	procRunWithTimeout := &runtime.BuiltinVal{
		Name:  "Process.runWithTimeout",
		Arity: 3,
		Fn: func(curVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			ms, err := expectInt("Process.runWithTimeout", args[0])
			if err != nil {
				return nil, err
			}
			if ms <= 0 {
				return makeErr(okTag, errTag, "Process.runWithTimeout: timeout must be > 0"), nil
			}
			name, err := expectString("Process.runWithTimeout", args[1])
			if err != nil {
				return nil, err
			}
			cmdArgs, err := expectStringList("Process.runWithTimeout", args[2])
			if err != nil {
				return nil, err
			}
			return runExec(curVM, ms, "", name, cmdArgs), nil
		},
	}

	procRunWithCwd := &runtime.BuiltinVal{
		Name:  "Process.runWithCwd",
		Arity: 3,
		Fn: func(curVM *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			cwd, err := expectString("Process.runWithCwd", args[0])
			if err != nil {
				return nil, err
			}
			name, err := expectString("Process.runWithCwd", args[1])
			if err != nil {
				return nil, err
			}
			cmdArgs, err := expectStringList("Process.runWithCwd", args[2])
			if err != nil {
				return nil, err
			}
			return runExec(curVM, 0, cwd, name, cmdArgs), nil
		},
	}

	procLookPath := &runtime.BuiltinVal{
		Name:  "Process.lookPath",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			name, err := expectString("Process.lookPath", args[0])
			if err != nil {
				return nil, err
			}
			p, err := exec.LookPath(name)
			if err != nil {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: runtime.StringVal{V: p}}, nil
		},
	}

	procPid := &runtime.BuiltinVal{
		Name:  "Process.pid",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.IntVal{V: int64(os.Getpid())}, nil
		},
	}

	defineModuleRecord(vm, "Process", map[string]runtime.Value{
		"run":            procRun,
		"runWithTimeout": procRunWithTimeout,
		"runWithCwd":     procRunWithCwd,
		"lookPath":       procLookPath,
		"pid":            procPid,
	})
}

func registerUrlModule(vm *runtime.VM) {
	okTag := vm.Prog.Strings.InternString("Ok")
	errTag := vm.Prog.Strings.InternString("Error")
	schemeID := vm.Prog.Strings.InternString("scheme")
	hostID := vm.Prog.Strings.InternString("host")
	pathID := vm.Prog.Strings.InternString("path")
	rawQueryID := vm.Prog.Strings.InternString("rawQuery")
	fragmentID := vm.Prog.Strings.InternString("fragment")

	urlParse := &runtime.BuiltinVal{
		Name:  "Url.parse",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			raw, err := expectString("Url.parse", args[0])
			if err != nil {
				return nil, err
			}
			u, err := url.Parse(raw)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			rec := runtime.NewRecordVal(5, true)
			rec.Fields = append(rec.Fields,
				runtime.RecordField{ID: schemeID, Name: "scheme", Val: runtime.StringVal{V: u.Scheme}},
				runtime.RecordField{ID: hostID, Name: "host", Val: runtime.StringVal{V: u.Host}},
				runtime.RecordField{ID: pathID, Name: "path", Val: runtime.StringVal{V: u.Path}},
				runtime.RecordField{ID: rawQueryID, Name: "rawQuery", Val: runtime.StringVal{V: u.RawQuery}},
				runtime.RecordField{ID: fragmentID, Name: "fragment", Val: runtime.StringVal{V: u.Fragment}},
			)
			return makeOk(okTag, errTag, rec), nil
		},
	}

	urlEncode := &runtime.BuiltinVal{
		Name:  "Url.encode",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("Url.encode", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: url.QueryEscape(s)}, nil
		},
	}

	urlDecode := &runtime.BuiltinVal{
		Name:  "Url.decode",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("Url.decode", args[0])
			if err != nil {
				return nil, err
			}
			dec, err := url.QueryUnescape(s)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			return makeOk(okTag, errTag, runtime.StringVal{V: dec}), nil
		},
	}

	urlPathEscape := &runtime.BuiltinVal{
		Name:  "Url.pathEscape",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("Url.pathEscape", args[0])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: url.PathEscape(s)}, nil
		},
	}

	urlPathUnescape := &runtime.BuiltinVal{
		Name:  "Url.pathUnescape",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s, err := expectString("Url.pathUnescape", args[0])
			if err != nil {
				return nil, err
			}
			dec, err := url.PathUnescape(s)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			return makeOk(okTag, errTag, runtime.StringVal{V: dec}), nil
		},
	}

	urlParseQuery := &runtime.BuiltinVal{
		Name:  "Url.parseQuery",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			q, err := expectString("Url.parseQuery", args[0])
			if err != nil {
				return nil, err
			}
			vals, err := url.ParseQuery(q)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			keys := make([]string, 0, len(vals))
			for k := range vals {
				keys = append(keys, k)
			}
			sort.Strings(keys)
			var elems []runtime.Value
			for _, k := range keys {
				for _, v := range vals[k] {
					elems = append(elems, runtime.TupleVal{Elems: []runtime.Value{
						runtime.StringVal{V: k},
						runtime.StringVal{V: v},
					}})
				}
			}
			return makeOk(okTag, errTag, runtime.SliceToList(elems)), nil
		},
	}

	urlBuildQuery := &runtime.BuiltinVal{
		Name:  "Url.buildQuery",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lv, ok := runtime.Deref(args[0]).(*runtime.ListVal)
			if !ok {
				return nil, fmt.Errorf("Url.buildQuery: expected (string * string) list, got %v", args[0])
			}
			vals := url.Values{}
			for cur := lv; cur != nil && !cur.Empty; cur = cur.Tail {
				tv, ok := runtime.Deref(cur.Head).(runtime.TupleVal)
				if !ok || len(tv.Elems) != 2 {
					return nil, fmt.Errorf("Url.buildQuery: expected (string * string) tuple, got %v", cur.Head)
				}
				k, err := expectString("Url.buildQuery", tv.Elems[0])
				if err != nil {
					return nil, err
				}
				v, err := expectString("Url.buildQuery", tv.Elems[1])
				if err != nil {
					return nil, err
				}
				vals.Add(k, v)
			}
			return runtime.StringVal{V: vals.Encode()}, nil
		},
	}

	urlJoinPath := &runtime.BuiltinVal{
		Name:  "Url.joinPath",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			base, err := expectString("Url.joinPath", args[0])
			if err != nil {
				return nil, err
			}
			parts, err := expectStringList("Url.joinPath", args[1])
			if err != nil {
				return nil, err
			}
			joined, err := url.JoinPath(base, parts...)
			if err != nil {
				return makeErr(okTag, errTag, err.Error()), nil
			}
			return makeOk(okTag, errTag, runtime.StringVal{V: joined}), nil
		},
	}

	defineModuleRecord(vm, "Url", map[string]runtime.Value{
		"parse":        urlParse,
		"encode":       urlEncode,
		"decode":       urlDecode,
		"pathEscape":   urlPathEscape,
		"pathUnescape": urlPathUnescape,
		"parseQuery":   urlParseQuery,
		"buildQuery":   urlBuildQuery,
		"joinPath":     urlJoinPath,
	})
}

func newSeededRand(seed int64) *rand.Rand {
	u := uint64(seed)
	return rand.New(rand.NewPCG(u, u^0x9e3779b97f4a7c15))
}

func registerRandModule(vm *runtime.VM) {
	someTag := vm.Prog.Strings.InternString("Some")
	noneTag := vm.Prog.Strings.InternString("None")

	randInt := &runtime.BuiltinVal{
		Name:  "Rand.int",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			n, err := expectInt("Rand.int", args[0])
			if err != nil {
				return nil, err
			}
			if n <= 0 {
				return nil, fmt.Errorf("Rand.int: upper bound must be > 0, got %d", n)
			}
			return runtime.IntVal{V: rand.Int64N(n)}, nil
		},
	}

	randIntRange := &runtime.BuiltinVal{
		Name:  "Rand.intRange",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			lo, err := expectInt("Rand.intRange", args[0])
			if err != nil {
				return nil, err
			}
			hi, err := expectInt("Rand.intRange", args[1])
			if err != nil {
				return nil, err
			}
			if lo >= hi {
				return nil, fmt.Errorf("Rand.intRange: lower bound %d must be < upper bound %d", lo, hi)
			}
			span := uint64(hi) - uint64(lo)
			return runtime.IntVal{V: int64(uint64(lo) + rand.Uint64N(span))}, nil
		},
	}

	randFloat := &runtime.BuiltinVal{
		Name:  "Rand.float",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.FloatVal{V: rand.Float64()}, nil
		},
	}

	randBool := &runtime.BuiltinVal{
		Name:  "Rand.bool",
		Arity: 1,
		Fn: func(_ *runtime.VM, _ []runtime.Value) (runtime.Value, error) {
			return runtime.BoolVal{V: rand.IntN(2) == 1}, nil
		},
	}

	randChoice := &runtime.BuiltinVal{
		Name:  "Rand.choice",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			elems, err := listToSlice(args[0])
			if err != nil {
				return nil, fmt.Errorf("Rand.choice: %w", err)
			}
			if len(elems) == 0 {
				return runtime.ADTVal{Tag: noneTag, TagName: "None"}, nil
			}
			return runtime.ADTVal{Tag: someTag, TagName: "Some", Payload: elems[rand.IntN(len(elems))]}, nil
		},
	}

	randShuffle := &runtime.BuiltinVal{
		Name:  "Rand.shuffle",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			elems, err := listToSlice(args[0])
			if err != nil {
				return nil, fmt.Errorf("Rand.shuffle: %w", err)
			}
			rand.Shuffle(len(elems), func(i, j int) {
				elems[i], elems[j] = elems[j], elems[i]
			})
			return runtime.SliceToList(elems), nil
		},
	}

	randSeededIntList := &runtime.BuiltinVal{
		Name:  "Rand.seededIntList",
		Arity: 4,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			seed, err := expectInt("Rand.seededIntList", args[0])
			if err != nil {
				return nil, err
			}
			count, err := expectInt("Rand.seededIntList", args[1])
			if err != nil {
				return nil, err
			}
			lo, err := expectInt("Rand.seededIntList", args[2])
			if err != nil {
				return nil, err
			}
			hi, err := expectInt("Rand.seededIntList", args[3])
			if err != nil {
				return nil, err
			}
			if count <= 0 {
				return runtime.EmptyList, nil
			}
			if lo >= hi {
				return nil, fmt.Errorf("Rand.seededIntList: lower bound %d must be < upper bound %d", lo, hi)
			}
			rng := newSeededRand(seed)
			span := uint64(hi) - uint64(lo)
			n := int(count)
			slab := make([]runtime.ListVal, n)
			for i := 0; i < n; i++ {
				slab[i].Head = runtime.IntVal{V: int64(uint64(lo) + rng.Uint64N(span))}
				if i+1 < n {
					slab[i].Tail = &slab[i+1]
				} else {
					slab[i].Tail = runtime.EmptyList
				}
			}
			return &slab[0], nil
		},
	}

	randSeededFloatList := &runtime.BuiltinVal{
		Name:  "Rand.seededFloatList",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			seed, err := expectInt("Rand.seededFloatList", args[0])
			if err != nil {
				return nil, err
			}
			count, err := expectInt("Rand.seededFloatList", args[1])
			if err != nil {
				return nil, err
			}
			if count <= 0 {
				return runtime.EmptyList, nil
			}
			rng := newSeededRand(seed)
			n := int(count)
			slab := make([]runtime.ListVal, n)
			for i := 0; i < n; i++ {
				slab[i].Head = runtime.FloatVal{V: rng.Float64()}
				if i+1 < n {
					slab[i].Tail = &slab[i+1]
				} else {
					slab[i].Tail = runtime.EmptyList
				}
			}
			return &slab[0], nil
		},
	}

	randSeededShuffle := &runtime.BuiltinVal{
		Name:  "Rand.seededShuffle",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			seed, err := expectInt("Rand.seededShuffle", args[0])
			if err != nil {
				return nil, err
			}
			elems, err := listToSlice(args[1])
			if err != nil {
				return nil, fmt.Errorf("Rand.seededShuffle: %w", err)
			}
			rng := newSeededRand(seed)
			rng.Shuffle(len(elems), func(i, j int) {
				elems[i], elems[j] = elems[j], elems[i]
			})
			return runtime.SliceToList(elems), nil
		},
	}

	defineModuleRecord(vm, "Rand", map[string]runtime.Value{
		"int":             randInt,
		"intRange":        randIntRange,
		"float":           randFloat,
		"bool":            randBool,
		"choice":          randChoice,
		"shuffle":         randShuffle,
		"seededIntList":   randSeededIntList,
		"seededFloatList": randSeededFloatList,
		"seededShuffle":   randSeededShuffle,
	})
}
