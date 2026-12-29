// Package codegen implements the Ahead-of-Time (AOT) Go backend for FML.
// It translates a lowered 10-opcode ir.Program into standalone Go source with
// a direct per-instruction jump table and runs `go build` to produce a binary.
// Each instruction ID compiles to a native Go switch case for constants,
// variable loads, arithmetic, comparisons, and calls.
package codegen

import (
	"bytes"
	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/token"
	"fml/internal/types"
	"fmt"
	"go/format"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"time"
)

// WarningWriter receives compiler warnings emitted by BuildBinary.
var WarningWriter io.Writer = os.Stderr

// AOTOptions configures default execution guard bounds compiled into AOT
// executables (which may also be overridden at runtime via --max-steps and
// --timeout flags).
type AOTOptions struct {
	MaxSteps        int64
	Timeout         time.Duration
	WarningWriter   io.Writer
	SkipDisassembly bool // Omit IR disassembly comments in generated Go source
	SkipFormat      bool // Skip go/format.Source formatting pass
}

var irKindNames = [...]string{
	ir.IRConst:  "IRConst",
	ir.IRVar:    "IRVar",
	ir.IRLet:    "IRLet",
	ir.IRFn:     "IRFn",
	ir.IRApp:    "IRApp",
	ir.IRSwitch: "IRSwitch",
	ir.IRPrim:   "IRPrim",
	ir.IRAlloc:  "IRAlloc",
	ir.IRLoad:   "IRLoad",
	ir.IRStore:  "IRStore",
}

const hexLowerDigits = "0123456789abcdef"

func appendQuotedBytes(dst, src []byte) []byte {
	for i := 0; i < len(src); i++ {
		c := src[i]
		if c < 0x20 || c >= 0x7f || c == '"' || c == '\\' {
			return strconv.AppendQuote(dst, string(src))
		}
	}
	dst = append(dst, '"')
	dst = append(dst, src...)
	dst = append(dst, '"')
	return dst
}

func disassembleTo(buf *bytes.Buffer, prog *ir.Program, linePrefix string) {
	if prog == nil || len(prog.Instrs) == 0 {
		return
	}
	buf.Grow(len(prog.Instrs) * (72 + len(linePrefix)))
	var lineBuf [256]byte
	for i, ins := range prog.Instrs {
		b := lineBuf[:0]
		if linePrefix != "" {
			b = append(b, linePrefix...)
		}
		if ir.InstrID(i) == prog.Root {
			b = append(b, '*')
		} else {
			b = append(b, ' ')
		}
		b = append(b, '[')
		if i < 10 {
			b = append(b, '0', '0')
		} else if i < 100 {
			b = append(b, '0')
		}
		b = strconv.AppendInt(b, int64(i), 10)
		b = append(b, "] "...)
		kindStr := "UNKNOWN"
		if int(ins.Kind) < len(irKindNames) {
			kindStr = irKindNames[ins.Kind]
		}
		b = append(b, kindStr...)
		for pad := len(kindStr); pad < 8; pad++ {
			b = append(b, ' ')
		}
		b = append(b, " sub="...)
		b = strconv.AppendUint(b, uint64(ins.SubOp), 10)
		b = append(b, " flags=0x"...)
		b = append(b, hexLowerDigits[ins.Flags>>4], hexLowerDigits[ins.Flags&0x0f])
		b = append(b, " arg0="...)
		b = strconv.AppendUint(b, uint64(ins.Arg0), 10)
		b = append(b, " arg1="...)
		b = strconv.AppendUint(b, uint64(ins.Arg1), 10)
		b = append(b, " aux="...)
		b = strconv.AppendUint(b, uint64(ins.Aux), 10)
		b = append(b, " data="...)
		b = strconv.AppendUint(b, ins.Data, 10)
		b = append(b, ' ')
		if (ins.Kind == ir.IRLet || ins.Kind == ir.IRVar || ins.Kind == ir.IRFn ||
			(ins.Kind == ir.IRAlloc && ins.SubOp == ir.AllocADT) ||
			(ins.Kind == ir.IRLoad && ins.SubOp == ir.LoadRecordField) ||
			(ins.Kind == ir.IRStore && ins.SubOp != ir.StoreArrayElem)) && ins.Data != 0 {
			b = append(b, prog.Strings.Bytes(token.StringID(ins.Data))...)
		} else if ins.Kind == ir.IRConst && ins.SubOp == ir.ConstString {
			b = appendQuotedBytes(b, prog.Strings.Bytes(token.StringID(ins.Data)))
		} else if ins.Kind == ir.IRConst && ins.SubOp == ir.ConstInt {
			b = strconv.AppendInt(b, int64(ins.Data), 10)
		}
		b = append(b, '\n')
		buf.Write(b)
	}
}

// Disassemble renders a human-readable disassembly of a lowered 10-opcode ir.Program.
func Disassemble(prog *ir.Program) string {
	var buf bytes.Buffer
	disassembleTo(&buf, prog, "")
	return buf.String()
}

// CompileFile runs the compiler pipeline on srcPath from lexing through IR
// lowering and closure conversion. It queries DefaultCache to skip
// recompilation when the source and local dependencies are unchanged.
func CompileFile(srcPath string) (*ir.Program, error) {
	absPath, err := filepath.Abs(srcPath)
	if err != nil {
		absPath = srcPath
	}

	// Fast path: stat-validate cached entry under RLock (releasing lock before
	// os.Stat checks and cloneProgram so concurrent readers never serialize).
	DefaultCache.mu.RLock()
	existing := DefaultCache.entries[absPath]
	DefaultCache.mu.RUnlock()
	if existing != nil && validateCacheEntryStamps(existing) {
		existing.hits.Add(1)
		existing.lastUsed.Store(DefaultCache.seq.Add(1))
		return cloneProgram(existing.prog), nil
	}

	digest, snap, dErr := computeCompilationDigestWithStamps(absPath)
	hasDigest := dErr == nil
	if hasDigest {
		DefaultCache.mu.RLock()
		entry := DefaultCache.entries[absPath]
		DefaultCache.mu.RUnlock()
		if entry != nil && entry.digest == digest {
			entry.hits.Add(1)
			entry.lastUsed.Store(DefaultCache.seq.Add(1))
			if curSnap := entry.stamps.Load(); (curSnap == nil || curSnap.hasRacy) && snap != nil && !snap.hasRacy {
				entry.stamps.Store(snap)
			}
			return cloneProgram(entry.prog), nil
		}
	}

	p, root, err := parser.ParseFile(srcPath, nil)
	if err != nil {
		return nil, err
	}
	baseDir := filepath.Dir(srcPath)
	chk := types.NewChecker(p.Arena, nil)
	chk.BaseDir = baseDir
	chk.AttachSource(p.Source(), p.Tokens())
	if _, err := chk.Infer(root); err != nil {
		return nil, err
	}
	prog := ir.LowerInDir(p.Arena, chk.Types, root, baseDir)
	if len(chk.Warnings) > 0 {
		prog.Warnings = append([]string(nil), chk.Warnings...)
	}
	ir.Optimize(prog)

	if hasDigest {
		newEntry := &cacheEntry{
			digest: digest,
			prog:   cloneProgram(prog),
		}
		newEntry.stamps.Store(snap)
		newEntry.lastUsed.Store(DefaultCache.seq.Add(1))
		DefaultCache.mu.Lock()
		if _, exists := DefaultCache.entries[absPath]; !exists && len(DefaultCache.entries) >= maxCompileCacheEntries {
			var evictKey string
			var oldest uint64 = ^uint64(0)
			for k, e := range DefaultCache.entries {
				if lu := e.lastUsed.Load(); lu < oldest {
					oldest = lu
					evictKey = k
				}
			}
			if evictKey != "" {
				delete(DefaultCache.entries, evictKey)
			}
		}
		DefaultCache.entries[absPath] = newEntry
		DefaultCache.mu.Unlock()
	}
	return prog, nil
}

// EmitGoSource emits a self-contained Go `package main` source file for prog.
// It compiles all 10 IR opcodes into a native Go `evalAOT` jump table without
// using `runtime.VM.Eval`.
func EmitGoSource(prog *ir.Program) ([]byte, error) {
	return EmitGoSourceWithOptions(prog, AOTOptions{})
}

// EmitGoSourceWithOptions emits a self-contained Go `package main` source file
// for prog with optional default step-limit and timeout guards compiled into
// main(). Compiled binaries also accept --max-steps and --timeout at runtime.
func EmitGoSourceWithOptions(prog *ir.Program, opts AOTOptions) ([]byte, error) {
	var buf bytes.Buffer
	growHint := 24 * 1024
	if prog != nil {
		growHint += len(prog.Instrs) * 256
	}
	buf.Grow(growHint)
	buf.WriteString("// Code generated by fml AOT compiler. DO NOT EDIT.\n")
	buf.WriteString("package main\n\n")
	buf.WriteString("import (\n")
	buf.WriteString("\t\"context\"\n")
	buf.WriteString("\t\"fmt\"\n")
	buf.WriteString("\t\"math\"\n")
	buf.WriteString("\t\"os\"\n")
	buf.WriteString("\t\"strconv\"\n")
	buf.WriteString("\t\"strings\"\n")
	buf.WriteString("\t\"sync/atomic\"\n")
	buf.WriteString("\t\"time\"\n")
	buf.WriteString("\t\"unicode/utf8\"\n\n")
	buf.WriteString("\t\"fml/internal/ir\"\n")
	buf.WriteString("\t\"fml/internal/runtime\"\n")
	buf.WriteString("\t\"fml/internal/stdlib\"\n")
	buf.WriteString("\t\"fml/internal/token\"\n")
	buf.WriteString(")\n\n")
	buf.WriteString("var _ = math.Pi\n")
	buf.WriteString("var _ = strings.TrimSpace\n")
	buf.WriteString("var _ = utf8.RuneCountInString\n\n")

	// Emit human-readable disassembly comments unless skipped (e.g., temp go build).
	if !opts.SkipDisassembly {
		buf.WriteString("// Lowered 10-Opcode IR Disassembly:\n")
		disassembleTo(&buf, prog, "// ")
		buf.WriteByte('\n')
	}

	// Emit direct compiled Go instruction evaluator `evalAOT` with TCO jump loop
	// and unboxed scalar specialization (`int64`, `float64`, `bool`).
	scalars := analyzeAOTScalars(prog)
	selfTailCalls := analyzeSelfTailCalls(prog, scalars.refCount)
	emitAOTScalarHelpers(&buf)
	emitAOTNativeFunctions(&buf, prog, scalars)
	buf.WriteString("func evalAOT(vm *runtime.VM, id ir.InstrID, env *runtime.Env) (aotRes runtime.Value, aotErr error) {\n")
	buf.WriteString("\tdefer func() {\n")
	buf.WriteString("\t\tif r := recover(); r != nil {\n")
	buf.WriteString("\t\t\tif abort, ok := r.(aotGuardAbort); ok {\n")
	buf.WriteString("\t\t\t\taotRes = nil\n")
	buf.WriteString("\t\t\t\taotErr = abort.err\n")
	buf.WriteString("\t\t\t\treturn\n")
	buf.WriteString("\t\t\t}\n")
	buf.WriteString("\t\t\tpanic(r)\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}()\n")
	buf.WriteString("\treturn evalAOTInner(vm, id, env)\n")
	buf.WriteString("}\n\n")
	buf.WriteString("func evalAOTInner(vm *runtime.VM, id ir.InstrID, env *runtime.Env) (runtime.Value, error) {\n")
	var switchBuf bytes.Buffer
	emitCompiledCasesDemandDriven(&switchBuf, prog, selfTailCalls, scalars)
	hasTCOLoop := bytes.Contains(switchBuf.Bytes(), []byte("continue tcoLoop"))
	if hasTCOLoop {
		buf.WriteString("\tvar aotTick int64\n")
		buf.WriteString("tcoLoop:\n")
	}
	buf.WriteString("\tfor {\n")
	if hasTCOLoop {
		buf.WriteString("\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\tif aotTick == 0 {\n")
		buf.WriteString("\t\t\t\tif err := vm.CheckLimits(); err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n")
		buf.WriteString("\t\t\t} else if aotTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\taotTick++\n")
		buf.WriteString("\t\t}\n")
	} else {
		buf.WriteString("\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\tif err := vm.CheckLimits(); err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t}\n")
	}
	buf.WriteString("\t\tswitch id {\n")
	buf.Write(switchBuf.Bytes())
	buf.WriteString("\t\tdefault:\n")
	buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func buildProgram() *ir.Program {\n")
	buf.WriteString("\tstrings := token.NewStringTable(4096, 512)\n")
	var internLineBuf [160]byte
	for id := 1; id <= prog.Strings.Len(); id++ {
		b := append(internLineBuf[:0], "\tstrings.InternString("...)
		b = appendQuotedBytes(b, prog.Strings.Bytes(token.StringID(id)))
		b = append(b, ")\n"...)
		buf.Write(b)
	}
	buf.WriteString("\treturn &ir.Program{\n")
	buf.WriteString("\t\tStrings: strings,\n")
	fmt.Fprintf(&buf, "\t\tRoot:    ir.InstrID(%d),\n", prog.Root)
	buf.WriteString("\t}\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func parseAOTGuardFlags(args []string, defaultMaxSteps int64, defaultTimeout time.Duration) (int64, time.Duration, []string, error) {\n")
	buf.WriteString("\tmaxSteps := defaultMaxSteps\n")
	buf.WriteString("\ttimeout := defaultTimeout\n")
	buf.WriteString("\tuserArgs := []string{}\n")
	buf.WriteString("\tfor i := 0; i < len(args); i++ {\n")
	buf.WriteString("\t\targ := args[i]\n")
	buf.WriteString("\t\tif arg == \"--\" {\n\t\t\tuserArgs = append(userArgs, args[i+1:]...)\n\t\t\tbreak\n\t\t}\n")
	buf.WriteString("\t\tswitch {\n")
	buf.WriteString("\t\tcase arg == \"--max-steps\":\n")
	buf.WriteString("\t\t\tif i+1 >= len(args) {\n\t\t\t\treturn 0, 0, nil, fmt.Errorf(\"missing value for --max-steps\")\n\t\t\t}\n")
	buf.WriteString("\t\t\tn, err := strconv.ParseInt(args[i+1], 10, 64)\n")
	buf.WriteString("\t\t\tif err != nil || n < 0 {\n\t\t\t\treturn 0, 0, nil, fmt.Errorf(\"invalid --max-steps value %q\", args[i+1])\n\t\t\t}\n")
	buf.WriteString("\t\t\tmaxSteps = n\n\t\t\ti++\n")
	buf.WriteString("\t\tcase strings.HasPrefix(arg, \"--max-steps=\"):\n")
	buf.WriteString("\t\t\traw := strings.TrimPrefix(arg, \"--max-steps=\")\n")
	buf.WriteString("\t\t\tn, err := strconv.ParseInt(raw, 10, 64)\n")
	buf.WriteString("\t\t\tif err != nil || n < 0 {\n\t\t\t\treturn 0, 0, nil, fmt.Errorf(\"invalid --max-steps value %q\", raw)\n\t\t\t}\n")
	buf.WriteString("\t\t\tmaxSteps = n\n")
	buf.WriteString("\t\tcase arg == \"--timeout\":\n")
	buf.WriteString("\t\t\tif i+1 >= len(args) {\n\t\t\t\treturn 0, 0, nil, fmt.Errorf(\"missing value for --timeout\")\n\t\t\t}\n")
	buf.WriteString("\t\t\td, err := time.ParseDuration(args[i+1])\n")
	buf.WriteString("\t\t\tif err != nil || d < 0 {\n\t\t\t\treturn 0, 0, nil, fmt.Errorf(\"invalid --timeout value %q\", args[i+1])\n\t\t\t}\n")
	buf.WriteString("\t\t\ttimeout = d\n\t\t\ti++\n")
	buf.WriteString("\t\tcase strings.HasPrefix(arg, \"--timeout=\"):\n")
	buf.WriteString("\t\t\traw := strings.TrimPrefix(arg, \"--timeout=\")\n")
	buf.WriteString("\t\t\td, err := time.ParseDuration(raw)\n")
	buf.WriteString("\t\t\tif err != nil || d < 0 {\n\t\t\t\treturn 0, 0, nil, fmt.Errorf(\"invalid --timeout value %q\", raw)\n\t\t\t}\n")
	buf.WriteString("\t\t\ttimeout = d\n")
	buf.WriteString("\t\tdefault:\n")
	buf.WriteString("\t\t\tuserArgs = append(userArgs, arg)\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn maxSteps, timeout, userArgs, nil\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func main() {\n")
	fmt.Fprintf(&buf, "\tmaxSteps, timeout, userArgs, err := parseAOTGuardFlags(os.Args[1:], %d, time.Duration(%d))\n", opts.MaxSteps, int64(opts.Timeout))
	buf.WriteString("\tif err != nil {\n")
	buf.WriteString("\t\tfmt.Fprintf(os.Stderr, \"argument error: %v\\n\", err)\n")
	buf.WriteString("\t\tos.Exit(1)\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tprog := buildProgram()\n")
	buf.WriteString("\tvm := runtime.NewVM(prog)\n")
	buf.WriteString("\taotVM = vm\n")
	buf.WriteString("\tvm.Args = userArgs\n")
	buf.WriteString("\tvm.CustomEval = evalAOT\n")
	buf.WriteString("\tif maxSteps > 0 {\n\t\tvm.SetStepLimit(maxSteps)\n\t\taotMaxSteps = maxSteps\n\t\tif maxSteps < 64 {\n\t\t\taotBatchMask = 0\n\t\t}\n\t}\n")
	buf.WriteString("\tif timeout > 0 {\n\t\tcancel := vm.SetTimeout(timeout)\n\t\tdefer cancel()\n\t\taotCtx = vm.Ctx\n\t\tstop := context.AfterFunc(vm.Ctx, func() { aotTimedOut.Store(true) })\n\t\tdefer stop()\n\t}\n")
	buf.WriteString("\tstdlib.RegisterAll(vm)\n")
	buf.WriteString("\tenv := &runtime.Env{}\n")
	fmt.Fprintf(&buf, "\tval, err := evalAOT(vm, ir.InstrID(%d), env)\n", prog.Root)
	buf.WriteString("\tif err != nil {\n")
	buf.WriteString("\t\tfmt.Fprintf(os.Stderr, \"runtime error: %v\\n\", err)\n")
	buf.WriteString("\t\tos.Exit(1)\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif val != nil && val != runtime.Unit {\n")
	buf.WriteString("\t\tfmt.Fprintln(os.Stdout, val.String())\n")
	buf.WriteString("\t}\n")
	buf.WriteString("}\n")

	if opts.SkipFormat {
		return buf.Bytes(), nil
	}
	formatted, err := format.Source(buf.Bytes())
	if err != nil {
		return buf.Bytes(), nil
	}
	return formatted, nil
}
