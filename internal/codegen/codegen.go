// Package codegen implements the Ahead-of-Time (AOT) Go backend for FML.
// It translates a lowered 10-opcode ir.Program into standalone Go source with
// a direct per-instruction jump table and runs `go build` to produce a binary.
// Each instruction ID compiles to a native Go switch case for constants,
// variable loads, arithmetic, comparisons, and calls.
package codegen

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"go/format"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"fml/internal/ir"
	"fml/internal/parser"
	"fml/internal/project"
	"fml/internal/token"
	"fml/internal/types"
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

const (
	maxCompileCacheEntries = 128
	racyMtimeWindow        = 20 * time.Millisecond
)

type fileStatStamp struct {
	path    string
	size    int64
	modTime time.Time
	racy    bool
	hash    [32]byte
}

type dirStatStamp struct {
	path    string
	modTime time.Time
	racy    bool
}

type cacheStampSnapshot struct {
	fileStamps       []fileStatStamp
	dirStamps        []dirStatStamp
	missingManifests []string
	hasRacy          bool
}

type cacheEntry struct {
	digest   [32]byte
	prog     *ir.Program
	hits     atomic.Uint64
	lastUsed atomic.Uint64
	stamps   atomic.Pointer[cacheStampSnapshot]
}

// CompileCache provides a thread-safe incremental query cache for compiled FML units.
// It hashes the source bytes and local schema directory to return a copy of the
// lowered 10-opcode IR in O(1) when inputs are unchanged.
type CompileCache struct {
	mu      sync.RWMutex
	entries map[string]*cacheEntry
	seq     atomic.Uint64
}

// DefaultCache is the process-wide incremental compilation query cache.
var DefaultCache = &CompileCache{
	entries: make(map[string]*cacheEntry),
}

// InvalidateCache clears all entries in DefaultCache.
func InvalidateCache() {
	DefaultCache.mu.Lock()
	DefaultCache.entries = make(map[string]*cacheEntry)
	DefaultCache.mu.Unlock()
}

// CacheHits returns the number of incremental cache hits recorded for srcPath.
func CacheHits(srcPath string) uint64 {
	abs, err := filepath.Abs(srcPath)
	if err != nil {
		abs = srcPath
	}
	DefaultCache.mu.RLock()
	e := DefaultCache.entries[abs]
	DefaultCache.mu.RUnlock()
	if e != nil {
		return e.hits.Load()
	}
	return 0
}

const (
	maxDigestWalkDepth = 8
	maxDigestFiles     = 512
)

func isDigestTrackedFile(name string) bool {
	if name == project.ManifestFilename {
		return true
	}
	ext := filepath.Ext(name)
	return ext == ".fml" || ext == ".json" || ext == ".csv" || ext == ".env" || name == ".env" || strings.HasPrefix(name, ".env.")
}

func computeCompilationDigest(srcPath string) ([32]byte, error) {
	sum, _, err := computeCompilationDigestWithStamps(srcPath)
	return sum, err
}

func computeCompilationDigestWithStamps(srcPath string) ([32]byte, *cacheStampSnapshot, error) {
	cachedAt := time.Now()
	h := sha256.New()
	srcInfo, err := os.Stat(srcPath)
	if err != nil {
		return [32]byte{}, nil, err
	}
	src, err := os.ReadFile(srcPath)
	if err != nil {
		return [32]byte{}, nil, err
	}
	h.Write(src)
	h.Write([]byte{0})

	hasRacy := false
	seenDirStamps := make(map[string]bool, 16)
	var dirStamps []dirStatStamp
	addDirStamp := func(dirPath string, modTime time.Time) {
		clean := filepath.Clean(dirPath)
		if seenDirStamps[clean] {
			return
		}
		seenDirStamps[clean] = true
		racy := cachedAt.Sub(modTime) < racyMtimeWindow
		if racy {
			hasRacy = true
		}
		dirStamps = append(dirStamps, dirStatStamp{
			path:    clean,
			modTime: modTime,
			racy:    racy,
		})
	}

	seenFileStamps := make(map[string]bool, 32)
	var fileStamps []fileStatStamp
	addFileStamp := func(fp string, size int64, modTime time.Time, content []byte) {
		clean := filepath.Clean(fp)
		if seenFileStamps[clean] {
			return
		}
		seenFileStamps[clean] = true
		racy := cachedAt.Sub(modTime) < racyMtimeWindow
		if racy {
			hasRacy = true
		}
		st := fileStatStamp{
			path:    clean,
			size:    size,
			modTime: modTime,
			racy:    racy,
		}
		if st.racy {
			st.hash = sha256.Sum256(content)
		}
		fileStamps = append(fileStamps, st)
	}
	addFileStamp(srcPath, srcInfo.Size(), srcInfo.ModTime(), src)

	baseDir := filepath.Dir(srcPath)
	// Track absent ancestor fml.toml paths probed by project.Discover so creating a
	// new fml.toml in any parent directory invalidates the stat fast path without
	// being perturbed by unrelated mtime churn in shared ancestors like /tmp.
	var missingManifests []string
	curDir := baseDir
	for {
		manifestPath := filepath.Join(curDir, project.ManifestFilename)
		if _, sErr := os.Stat(manifestPath); sErr == nil {
			break
		} else if os.IsNotExist(sErr) {
			missingManifests = append(missingManifests, manifestPath)
		}
		parent := filepath.Dir(curDir)
		if parent == curDir {
			break
		}
		curDir = parent
	}

	roots := []string{baseDir}
	if manifest, mErr := project.Discover(srcPath); mErr == nil && manifest != nil {
		if paths, pErr := manifest.ResolvePaths(); pErr == nil && paths != nil {
			for _, mPath := range paths.Manifests {
				if fi, sErr := os.Stat(mPath); sErr == nil {
					if b, rErr := os.ReadFile(mPath); rErr == nil {
						h.Write([]byte(mPath))
						h.Write([]byte{0})
						h.Write(b)
						h.Write([]byte{0})
						addFileStamp(mPath, fi.Size(), fi.ModTime(), b)
					}
				}
			}
			for _, td := range paths.TrackedDirs {
				clean := filepath.Clean(td)
				dup := false
				for _, r := range roots {
					if filepath.Clean(r) == clean {
						dup = true
						break
					}
				}
				if !dup {
					roots = append(roots, clean)
				}
			}
		}
	}
	seenFiles := make(map[string]bool)
	var absFiles []string
	for _, rootDir := range roots {
		_ = filepath.WalkDir(rootDir, func(path string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				if d != nil && d.IsDir() {
					return filepath.SkipDir
				}
				return nil
			}
			rel, err := filepath.Rel(rootDir, path)
			if err != nil {
				return nil
			}
			if rel == "." {
				if fi, iErr := d.Info(); iErr == nil {
					addDirStamp(path, fi.ModTime())
				}
				return nil
			}
			if d.Type()&os.ModeSymlink != 0 {
				return nil
			}
			relSlash := filepath.ToSlash(rel)
			if d.IsDir() {
				name := d.Name()
				if strings.HasPrefix(name, ".") || name == "node_modules" {
					return filepath.SkipDir
				}
				if strings.Count(relSlash, "/")+1 > maxDigestWalkDepth {
					return filepath.SkipDir
				}
				if fi, iErr := d.Info(); iErr == nil {
					addDirStamp(path, fi.ModTime())
				}
				return nil
			}
			if isDigestTrackedFile(d.Name()) {
				clean := filepath.Clean(path)
				if !seenFiles[clean] {
					seenFiles[clean] = true
					absFiles = append(absFiles, clean)
					if len(absFiles) >= maxDigestFiles {
						return fs.SkipAll
					}
				}
			}
			return nil
		})
		if len(absFiles) >= maxDigestFiles {
			break
		}
	}
	sort.Strings(absFiles)
	for _, fp := range absFiles {
		h.Write([]byte(fp))
		h.Write([]byte{0})
		fi, sErr := os.Stat(fp)
		if b, err := os.ReadFile(fp); err == nil {
			h.Write(b)
			if sErr == nil {
				addFileStamp(fp, fi.Size(), fi.ModTime(), b)
			}
		}
		h.Write([]byte{0})
	}
	var sum [32]byte
	copy(sum[:], h.Sum(nil))
	snap := &cacheStampSnapshot{
		fileStamps:       fileStamps,
		dirStamps:        dirStamps,
		missingManifests: missingManifests,
		hasRacy:          hasRacy,
	}
	return sum, snap, nil
}

func validateCacheEntryStamps(entry *cacheEntry) bool {
	if entry == nil {
		return false
	}
	snap := entry.stamps.Load()
	if snap == nil || len(snap.fileStamps) == 0 {
		return false
	}
	for _, mp := range snap.missingManifests {
		if _, err := os.Stat(mp); !os.IsNotExist(err) {
			return false
		}
	}
	for i := range snap.dirStamps {
		ds := &snap.dirStamps[i]
		if ds.racy {
			return false
		}
		fi, err := os.Stat(ds.path)
		if err != nil || !fi.IsDir() || !fi.ModTime().Equal(ds.modTime) {
			return false
		}
	}
	for i := range snap.fileStamps {
		fs := &snap.fileStamps[i]
		fi, err := os.Stat(fs.path)
		if err != nil || fi.IsDir() || fi.Size() != fs.size || !fi.ModTime().Equal(fs.modTime) {
			return false
		}
		if fs.racy {
			b, rErr := os.ReadFile(fs.path)
			if rErr != nil || sha256.Sum256(b) != fs.hash {
				return false
			}
		}
	}
	return true
}

func cloneProgram(src *ir.Program) *ir.Program {
	nSyms := src.Strings.Len()
	byteCap := nSyms * 12
	if byteCap < 4096 {
		byteCap = 4096
	}
	stringsCopy := token.NewStringTable(byteCap, nSyms+64)
	for id := 1; id <= nSyms; id++ {
		stringsCopy.Intern(src.Strings.Bytes(token.StringID(id)))
	}
	instrs := make([]ir.IRInstr, len(src.Instrs))
	copy(instrs, src.Instrs)
	extra := make([]uint32, len(src.Extra))
	copy(extra, src.Extra)
	var warnings []string
	if len(src.Warnings) > 0 {
		warnings = make([]string, len(src.Warnings))
		copy(warnings, src.Warnings)
	}
	return &ir.Program{
		Instrs:   instrs,
		Extra:    extra,
		Root:     src.Root,
		Strings:  stringsCopy,
		Warnings: warnings,
	}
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

type selfTailCallInfo struct {
	fnSym      token.StringID
	params     []token.StringID
	argIDs     []ir.InstrID
	targetBody ir.InstrID
	inPlaceEnv bool
}

// analyzeSelfTailCalls finds direct self-recursive IRApp instructions marked
// with IRFlagTailCall inside recursive functions (`let rec f p0 ... pn = body`).
// AOT codegen converts these tail calls into in-place parameter updates and
// `continue tcoLoop` jumps.
func analyzeSelfTailCalls(prog *ir.Program, refCount []uint32) map[ir.InstrID]*selfTailCallInfo {
	out := make(map[ir.InstrID]*selfTailCallInfo)
	for i, ins := range prog.Instrs {
		if refCount != nil && i < len(refCount) && refCount[i] == 0 {
			continue
		}
		if ins.Kind != ir.IRLet || ins.Flags&ir.IRFlagRec == 0 || ins.Data == 0 {
			continue
		}
		fnSym := token.StringID(ins.Data)
		var params []token.StringID
		curr := ir.InstrID(ins.Arg0)
		for curr != ir.NoInstr && int(curr) < len(prog.Instrs) && prog.Instrs[curr].Kind == ir.IRFn {
			params = append(params, token.StringID(prog.Instrs[curr].Data))
			curr = ir.InstrID(prog.Instrs[curr].Arg0)
		}
		bodyID := curr
		if len(params) == 0 || bodyID == ir.NoInstr || int(bodyID) >= len(prog.Instrs) {
			continue
		}

		bodyInstrs := make(map[ir.InstrID]bool)
		definedSyms := make(map[token.StringID]bool)
		hasInnerFn := false
		collectFunctionBodyInstrs(prog, bodyID, bodyInstrs, definedSyms, &hasInnerFn)

		// Make sure no local let in bodyID shadows fnSym or any parameter.
		if definedSyms[fnSym] {
			continue
		}
		shadowed := false
		for _, p := range params {
			if p != token.NoString && definedSyms[p] {
				shadowed = true
				break
			}
		}
		if shadowed {
			continue
		}

		for candID := range bodyInstrs {
			cand := prog.Instrs[candID]
			if cand.Kind != ir.IRApp || cand.Flags&ir.IRFlagTailCall == 0 {
				continue
			}
			var revArgs []ir.InstrID
			spine := candID
			for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
				revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
				spine = ir.InstrID(prog.Instrs[spine].Arg0)
			}
			if spine == ir.NoInstr || int(spine) >= len(prog.Instrs) {
				continue
			}
			head := prog.Instrs[spine]
			if head.Kind != ir.IRVar || token.StringID(head.Data) != fnSym || len(revArgs) != len(params) {
				continue
			}
			argIDs := make([]ir.InstrID, len(revArgs))
			for j := range revArgs {
				argIDs[j] = revArgs[len(revArgs)-1-j]
			}
			out[candID] = &selfTailCallInfo{
				fnSym:      fnSym,
				params:     params,
				argIDs:     argIDs,
				targetBody: bodyID,
				inPlaceEnv: !hasInnerFn,
			}
		}
	}
	return out
}

func collectFunctionBodyInstrs(prog *ir.Program, id ir.InstrID, visited map[ir.InstrID]bool, definedSyms map[token.StringID]bool, hasInnerFn *bool) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) || visited[id] {
		return
	}
	visited[id] = true
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst, ir.IRVar:
		return
	case ir.IRLet:
		if sym := token.StringID(ins.Data); sym != token.NoString {
			definedSyms[sym] = true
		}
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		if ir.InstrID(ins.Arg1) != ir.NoInstr {
			collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg1), visited, definedSyms, hasInnerFn)
		}
	case ir.IRFn:
		*hasInnerFn = true
	case ir.IRApp:
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg1), visited, definedSyms, hasInnerFn)
	case ir.IRSwitch:
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
			collectFunctionBodyInstrs(prog, target, visited, definedSyms, hasInnerFn)
		}
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Aux), visited, definedSyms, hasInnerFn)
	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock {
			for i := uint32(0); i < ins.Arg1; i++ {
				ch := ir.InstrID(prog.Extra[ins.Arg0+i])
				collectFunctionBodyInstrs(prog, ch, visited, definedSyms, hasInnerFn)
			}
			return
		}
		if ins.SubOp == ir.PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				ch := ir.InstrID(prog.Extra[ins.Arg0+i])
				collectFunctionBodyInstrs(prog, ch, visited, definedSyms, hasInnerFn)
			}
			return
		}
		if ins.SubOp == ir.PrimForIn || ins.SubOp == ir.PrimForTo || ins.SubOp == ir.PrimTryWith {
			if sym := token.StringID(ins.Data); sym != token.NoString {
				definedSyms[sym] = true
			}
		}
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg1), visited, definedSyms, hasInnerFn)
	case ir.IRAlloc:
		if ins.SubOp == ir.AllocADT {
			collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
			return
		}
		if ins.SubOp == ir.AllocRecord {
			if ins.Flags != 0 {
				collectFunctionBodyInstrs(prog, ir.InstrID(ins.Aux), visited, definedSyms, hasInnerFn)
			}
			for i := uint32(0); i < ins.Arg1; i += 2 {
				valID := ir.InstrID(prog.Extra[ins.Arg0+i+1])
				collectFunctionBodyInstrs(prog, valID, visited, definedSyms, hasInnerFn)
			}
			return
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(prog.Extra[ins.Arg0+i])
			collectFunctionBodyInstrs(prog, ch, visited, definedSyms, hasInnerFn)
		}
	case ir.IRLoad:
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
	case ir.IRStore:
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg1), visited, definedSyms, hasInnerFn)
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Aux), visited, definedSyms, hasInnerFn)
	}
}

type scalarKind uint8

const (
	scalarUnknown scalarKind = iota
	scalarInt
	scalarFloat
	scalarBool
	scalarString
	scalarConflict
)

func joinScalar(a, b scalarKind) scalarKind {
	if a == scalarUnknown {
		return b
	}
	if b == scalarUnknown {
		return a
	}
	if a == b {
		return a
	}
	return scalarConflict
}

type compKind uint8

const (
	compNone compKind = iota
	compTuple
	compRecord
	compADT
	compList
	compArray
)

var canonicalPayloadScalars = [...]scalarKind{scalarInt, scalarFloat, scalarBool, scalarString}

type aotCompositeShape struct {
	kind       compKind
	components []scalarKind                  // Flattened unboxed Go scalar types
	fieldIDs   []token.StringID              // For compRecord: sorted field StringIDs
	adtTags    map[token.StringID]scalarKind // For compADT: constructor StringID -> payload scalarKind (scalarUnknown if no payload)
}

func newADTCompositeShape(tags map[token.StringID]scalarKind) *aotCompositeShape {
	copied := make(map[token.StringID]scalarKind, len(tags))
	presentKinds := make(map[scalarKind]bool, 4)
	for tag, pk := range tags {
		copied[tag] = pk
		if isNativeScalarKind(pk) {
			presentKinds[pk] = true
		}
	}
	comps := []scalarKind{scalarInt}
	for _, pk := range canonicalPayloadScalars {
		if presentKinds[pk] {
			comps = append(comps, pk)
		}
	}
	return &aotCompositeShape{
		kind:       compADT,
		components: comps,
		adtTags:    copied,
	}
}

func (s *aotCompositeShape) adtPayloadSlot(pk scalarKind) int {
	if s == nil || s.kind != compADT || !isNativeScalarKind(pk) {
		return -1
	}
	for i := 1; i < len(s.components); i++ {
		if s.components[i] == pk {
			return i
		}
	}
	return -1
}

func (s *aotCompositeShape) singleADTPayloadKind() scalarKind {
	if s == nil || s.kind != compADT || len(s.components) != 2 {
		return scalarUnknown
	}
	return s.components[1]
}

func sameCompositeShape(a, b *aotCompositeShape) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.kind != b.kind || len(a.components) != len(b.components) || len(a.fieldIDs) != len(b.fieldIDs) || len(a.adtTags) != len(b.adtTags) {
		return false
	}
	for i := range a.components {
		if a.components[i] != b.components[i] {
			return false
		}
	}
	for i := range a.fieldIDs {
		if a.fieldIDs[i] != b.fieldIDs[i] {
			return false
		}
	}
	for k, v := range a.adtTags {
		if bv, ok := b.adtTags[k]; !ok || bv != v {
			return false
		}
	}
	return true
}

func mergeCompositeShapes(a, b *aotCompositeShape) (*aotCompositeShape, bool) {
	if a == nil {
		return b, true
	}
	if b == nil {
		return a, true
	}
	if a.kind != b.kind {
		return nil, false
	}
	if a.kind >= compTuple && a.kind <= compArray && sameCompositeShape(a, b) {
		valid := true
		if a.kind == compTuple || a.kind == compRecord {
			for _, c := range a.components {
				if !isNativeScalarKind(c) {
					valid = false
					break
				}
			}
		}
		if valid {
			return a, true
		}
	}
	switch a.kind {
	case compTuple:
		if len(a.components) != len(b.components) {
			return nil, false
		}
		comps := make([]scalarKind, len(a.components))
		for i := range a.components {
			m := joinScalar(a.components[i], b.components[i])
			if !isNativeScalarKind(m) {
				return nil, false
			}
			comps[i] = m
		}
		return &aotCompositeShape{kind: compTuple, components: comps}, true

	case compRecord:
		if len(a.fieldIDs) != len(b.fieldIDs) {
			return nil, false
		}
		comps := make([]scalarKind, len(a.components))
		for i := range a.fieldIDs {
			if a.fieldIDs[i] != b.fieldIDs[i] {
				return nil, false
			}
			m := joinScalar(a.components[i], b.components[i])
			if !isNativeScalarKind(m) {
				return nil, false
			}
			comps[i] = m
		}
		return &aotCompositeShape{kind: compRecord, components: comps, fieldIDs: a.fieldIDs}, true

	case compADT:
		mergedTags := make(map[token.StringID]scalarKind, len(a.adtTags)+len(b.adtTags))
		for tag, pk := range a.adtTags {
			mergedTags[tag] = pk
		}
		for tag, pk := range b.adtTags {
			if existing, exists := mergedTags[tag]; exists {
				m := joinScalar(existing, pk)
				if m == scalarConflict {
					return nil, false
				}
				mergedTags[tag] = m
			} else {
				mergedTags[tag] = pk
			}
		}
		return newADTCompositeShape(mergedTags), true

	case compList, compArray:
		if len(a.components) != 1 || len(b.components) != 1 {
			return nil, false
		}
		m := joinScalar(a.components[0], b.components[0])
		if m == scalarConflict {
			return nil, false
		}
		return &aotCompositeShape{kind: a.kind, components: []scalarKind{m}}, true
	}
	return nil, false
}

func isNativeSliceShape(sh *aotCompositeShape) bool {
	return sh != nil && (sh.kind == compList || sh.kind == compArray) && len(sh.components) == 1 && isNativeScalarKind(sh.components[0])
}

func goTypeForCompositeComponent(sh *aotCompositeShape, idx int) string {
	if sh != nil && (sh.kind == compList || sh.kind == compArray) {
		return "[]" + goTypeForScalar(sh.components[0])
	}
	return goTypeForScalar(sh.components[idx])
}

func zeroLiteralForCompositeComponent(sh *aotCompositeShape, idx int) string {
	if sh != nil && (sh.kind == compList || sh.kind == compArray) {
		return fmt.Sprintf("[]%s(nil)", goTypeForScalar(sh.components[0]))
	}
	return zeroLiteralForScalar(sh.components[idx])
}

func resolveLambdaChain(prog *ir.Program, id ir.InstrID, info *aotScalarInfo) ([]ir.InstrID, ir.InstrID, bool) {
	if prog == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return nil, ir.NoInstr, false
	}
	curr := id
	if prog.Instrs[curr].Kind == ir.IRVar && info != nil {
		if defID, ok := info.varDef[curr]; ok && defID != ir.NoInstr && int(defID) < len(prog.Instrs) && prog.Instrs[defID].Kind == ir.IRLet {
			curr = ir.InstrID(prog.Instrs[defID].Arg0)
		}
	}
	var paramDefs []ir.InstrID
	for curr != ir.NoInstr && int(curr) < len(prog.Instrs) && prog.Instrs[curr].Kind == ir.IRFn {
		paramDefs = append(paramDefs, curr)
		curr = ir.InstrID(prog.Instrs[curr].Arg0)
	}
	if len(paramDefs) == 0 || curr == ir.NoInstr || int(curr) >= len(prog.Instrs) {
		return nil, ir.NoInstr, false
	}
	return paramDefs, curr, true
}

type aotNativeFn struct {
	letID       ir.InstrID
	name        string
	paramDefs   []ir.InstrID
	paramKinds  []scalarKind
	bodyID      ir.InstrID
	retKind     scalarKind
	retComp     *aotCompositeShape
	bodyCode    string
	hasTailLoop bool
}

type aotScalarInfo struct {
	instr         []scalarKind
	def           map[ir.InstrID]scalarKind
	compInstr     []*aotCompositeShape
	compDef       map[ir.InstrID]*aotCompositeShape
	adtCaseTag    map[ir.InstrID]token.StringID
	varDef        map[ir.InstrID]ir.InstrID
	storeDef      map[ir.InstrID]ir.InstrID
	capturedDefs  map[ir.InstrID]bool
	nativeFns     map[ir.InstrID]*aotNativeFn
	mutatedFields map[token.StringID]bool
	refCount      []uint32
	nextFBLabelID int
}

type nativeFallbackLabel struct {
	label string
	flag  string
	used  bool
}

type nativeFallbackCtx struct {
	active map[ir.InstrID]*nativeFallbackLabel
}

func (c *nativeFallbackCtx) register(scalars *aotScalarInfo, id ir.InstrID, withFlag bool) *nativeFallbackLabel {
	scalars.nextFBLabelID++
	n := scalars.nextFBLabelID
	entry := &nativeFallbackLabel{
		label: fmt.Sprintf("aotSW_%d", n),
	}
	if withFlag {
		entry.flag = fmt.Sprintf("aotFB_%d", n)
	}
	if c.active == nil {
		c.active = make(map[ir.InstrID]*nativeFallbackLabel, 4)
	}
	c.active[id] = entry
	return entry
}

func isSharedFallbackTarget(prog *ir.Program, scalars *aotScalarInfo, id ir.InstrID) bool {
	if scalars == nil || id == ir.NoInstr || int(id) >= len(scalars.refCount) || int(id) >= len(prog.Instrs) {
		return false
	}
	if scalars.refCount[id] <= 1 {
		return false
	}
	k := prog.Instrs[id].Kind
	return k != ir.IRConst && k != ir.IRVar
}

func computeInstrRefCounts(prog *ir.Program) []uint32 {
	counts := make([]uint32, len(prog.Instrs))
	if prog == nil || prog.Root == ir.NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return counts
	}
	visited := make([]bool, len(prog.Instrs))
	var walk func(id ir.InstrID)
	walk = func(id ir.InstrID) {
		if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
			return
		}
		counts[id]++
		if visited[id] {
			return
		}
		visited[id] = true
		prog.VisitChildren(id, walk)
	}
	walk(prog.Root)
	return counts
}

func emitAOTScalarHelpers(buf *bytes.Buffer) {
	buf.WriteString("type aotGuardAbort struct {\n\terr error\n}\n\n")
	buf.WriteString("var (\n\taotVM        *runtime.VM\n\taotMaxSteps  int64\n\taotCtx       context.Context\n\taotTimedOut  atomic.Bool\n\taotBatchMask int64 = 63\n)\n\n")
	buf.WriteString("func aotCheckLimitsBatch(delta int64) {\n")
	buf.WriteString("\tif aotVM != nil {\n")
	buf.WriteString("\t\tif err := aotVM.CheckLimitsBatch(delta); err != nil {\n")
	buf.WriteString("\t\t\tpanic(aotGuardAbort{err: err})\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif aotTimedOut.Load() {\n")
	buf.WriteString("\t\terr := context.DeadlineExceeded\n")
	buf.WriteString("\t\tif aotCtx != nil && aotCtx.Err() != nil {\n")
	buf.WriteString("\t\t\terr = aotCtx.Err()\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"%w: %v\", runtime.ErrExecutionCancelled, err)})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("}\n\n")
	buf.WriteString("func aotCheckLimits() {\n")
	buf.WriteString("\tif aotMaxSteps <= 0 && aotCtx == nil {\n")
	buf.WriteString("\t\treturn\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\taotCheckLimitsBatch(1)\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotDivInt(a, b int64) int64 {\n")
	buf.WriteString("\tif b == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"division by zero\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn a / b\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotModInt(a, b int64) int64 {\n")
	buf.WriteString("\tif b == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"modulo by zero\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn a % b\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotDivFloat(a, b float64) float64 {\n")
	buf.WriteString("\treturn a / b\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotListHead[T any](s []T) T {\n")
	buf.WriteString("\tif len(s) == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"List.head: empty list\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[0]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadListHead[T any](s []T) T {\n")
	buf.WriteString("\tif len(s) == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"head of empty list\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[0]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotListTail[T any](s []T) []T {\n")
	buf.WriteString("\tif len(s) == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"List.tail: empty list\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[1:]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadListTail[T any](s []T) []T {\n")
	buf.WriteString("\tif len(s) == 0 {\n")
	buf.WriteString("\t\treturn nil\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[1:]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotArrayGet[T any](s []T, idx int64) T {\n")
	buf.WriteString("\tif idx < 0 || int(idx) >= len(s) {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"Array.get: index %d out of bounds [0, %d)\", idx, len(s))})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[idx]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadValue(vm *runtime.VM, env *runtime.Env, sym token.StringID) runtime.Value {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\treturn runtime.Deref(v)\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\treturn runtime.Deref(v)\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn runtime.Unit\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadADTTag(vm *runtime.VM, env *runtime.Env, sym token.StringID) int64 {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif adt, ok := runtime.Deref(v).(runtime.ADTVal); ok {\n")
	buf.WriteString("\t\t\treturn int64(adt.Tag)\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif adt, ok := runtime.Deref(v).(runtime.ADTVal); ok {\n")
	buf.WriteString("\t\t\treturn int64(adt.Tag)\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn 0\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadInt(vm *runtime.VM, env *runtime.Env, sym token.StringID) int64 {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif iv, ok := runtime.Deref(v).(runtime.IntVal); ok {\n")
	buf.WriteString("\t\t\treturn iv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif iv, ok := runtime.Deref(v).(runtime.IntVal); ok {\n")
	buf.WriteString("\t\t\treturn iv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn 0\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadFloat(vm *runtime.VM, env *runtime.Env, sym token.StringID) float64 {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif fv, ok := runtime.Deref(v).(runtime.FloatVal); ok {\n")
	buf.WriteString("\t\t\treturn fv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif fv, ok := runtime.Deref(v).(runtime.FloatVal); ok {\n")
	buf.WriteString("\t\t\treturn fv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn 0\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadBool(vm *runtime.VM, env *runtime.Env, sym token.StringID) bool {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif bv, ok := runtime.Deref(v).(runtime.BoolVal); ok {\n")
	buf.WriteString("\t\t\treturn bv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif bv, ok := runtime.Deref(v).(runtime.BoolVal); ok {\n")
	buf.WriteString("\t\t\treturn bv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn false\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadString(vm *runtime.VM, env *runtime.Env, sym token.StringID) string {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif sv, ok := runtime.Deref(v).(runtime.StringVal); ok {\n")
	buf.WriteString("\t\t\treturn sv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif sv, ok := runtime.Deref(v).(runtime.StringVal); ok {\n")
	buf.WriteString("\t\t\treturn sv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn \"\"\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotSubstring(start, length int64, s string) string {\n")
	buf.WriteString("\tif start < 0 {\n\t\tstart = 0\n\t}\n")
	buf.WriteString("\tif length <= 0 {\n\t\treturn \"\"\n\t}\n")
	buf.WriteString("\trunes := []rune(s)\n")
	buf.WriteString("\tn := int64(len(runes))\n")
	buf.WriteString("\tif start >= n {\n\t\treturn \"\"\n\t}\n")
	buf.WriteString("\tif length > n-start {\n\t\tlength = n - start\n\t}\n")
	buf.WriteString("\treturn string(runes[int(start):int(start+length)])\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotIndexOf(s, sub string) int64 {\n")
	buf.WriteString("\tidx := strings.Index(s, sub)\n")
	buf.WriteString("\tif idx < 0 {\n\t\treturn -1\n\t}\n")
	buf.WriteString("\treturn int64(utf8.RuneCountInString(s[:idx]))\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotAbsInt(x int64) int64 {\n\tif x < 0 {\n\t\treturn -x\n\t}\n\treturn x\n}\n\n")
	buf.WriteString("func aotMinInt(a, b int64) int64 {\n\tif a < b {\n\t\treturn a\n\t}\n\treturn b\n}\n\n")
	buf.WriteString("func aotMaxInt(a, b int64) int64 {\n\tif a > b {\n\t\treturn a\n\t}\n\treturn b\n}\n\n")
	buf.WriteString("func aotRangeInt(start, end int64, flags uint8) []int64 {\n")
	buf.WriteString("\tif flags != 0 && start >= end {\n")
	buf.WriteString("\t\tn := int(start - end + 1)\n")
	buf.WriteString("\t\tout := make([]int64, n)\n")
	buf.WriteString("\t\tfor i := 0; i < n; i++ {\n\t\t\tout[i] = start - int64(i)\n\t\t}\n")
	buf.WriteString("\t\treturn out\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif end < start {\n\t\treturn nil\n\t}\n")
	buf.WriteString("\tn := int(end - start + 1)\n")
	buf.WriteString("\tout := make([]int64, n)\n")
	buf.WriteString("\tfor i := 0; i < n; i++ {\n\t\tout[i] = start + int64(i)\n\t}\n")
	buf.WriteString("\treturn out\n")
	buf.WriteString("}\n\n")
}

func computeReachableInstrs(prog *ir.Program) []bool {
	reachable := make([]bool, len(prog.Instrs))
	if prog == nil || prog.Root == ir.NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return reachable
	}
	var walk func(id ir.InstrID)
	walk = func(id ir.InstrID) {
		if id == ir.NoInstr || int(id) >= len(prog.Instrs) || reachable[id] {
			return
		}
		reachable[id] = true
		prog.VisitChildren(id, walk)
	}
	walk(prog.Root)
	return reachable
}

func resolveMathSymbol(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) string {
	if prog == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return ""
	}
	ins := prog.Instrs[id]
	if ins.Kind == ir.IRLoad && ins.SubOp == ir.LoadRecordField && ins.Aux != 0 {
		if scalars != nil {
			if _, shadowed := scalars.varDef[ir.InstrID(ins.Arg0)]; shadowed {
				return ""
			}
		}
		return prog.Strings.String(token.StringID(ins.Aux))
	}
	if ins.Kind == ir.IRVar && ins.Data != 0 {
		if scalars != nil {
			if _, shadowed := scalars.varDef[id]; shadowed {
				return ""
			}
		}
		return prog.Strings.String(token.StringID(ins.Data))
	}
	return ""
}

// analyzeAOTScalars resolves lexical variable bindings and propagates scalar
// and composite types across prog. Pure int64, float64, bool, string, Tuple,
// Record, Option, and Result expressions then compile to unboxed Go code.
func analyzeAOTScalars(prog *ir.Program) *aotScalarInfo {
	info := &aotScalarInfo{
		instr:        make([]scalarKind, len(prog.Instrs)),
		def:          make(map[ir.InstrID]scalarKind),
		compInstr:    make([]*aotCompositeShape, len(prog.Instrs)),
		compDef:      make(map[ir.InstrID]*aotCompositeShape),
		adtCaseTag:   make(map[ir.InstrID]token.StringID),
		varDef:       make(map[ir.InstrID]ir.InstrID),
		storeDef:     make(map[ir.InstrID]ir.InstrID),
		capturedDefs: make(map[ir.InstrID]bool),
		refCount:     computeInstrRefCounts(prog),
	}
	if prog == nil || len(prog.Instrs) == 0 || prog.Root == ir.NoInstr {
		return info
	}

	resolveLexicalDefs(prog, info)
	markADTSwitchCasePayloads(prog, info)

	reachableIDs := make([]ir.InstrID, 0, len(prog.Instrs))
	for i := range prog.Instrs {
		if info.refCount[i] > 0 {
			reachableIDs = append(reachableIDs, ir.InstrID(i))
			ins := prog.Instrs[i]
			if ins.Kind == ir.IRStore && ins.SubOp == ir.StoreRecordField && ins.Data != 0 {
				if info.mutatedFields == nil {
					info.mutatedFields = make(map[token.StringID]bool, 4)
				}
				info.mutatedFields[token.StringID(ins.Data)] = true
			}
		}
	}

	type fnSig struct {
		paramDefs []ir.InstrID
		bodyID    ir.InstrID
	}
	fnSigs := make(map[ir.InstrID]fnSig)
	for _, id := range reachableIDs {
		ins := prog.Instrs[id]
		if ins.Kind != ir.IRLet {
			continue
		}
		var paramDefs []ir.InstrID
		curr := ir.InstrID(ins.Arg0)
		for curr != ir.NoInstr && int(curr) < len(prog.Instrs) && prog.Instrs[curr].Kind == ir.IRFn {
			paramDefs = append(paramDefs, curr)
			curr = ir.InstrID(prog.Instrs[curr].Arg0)
		}
		if len(paramDefs) > 0 && curr != ir.NoInstr && int(curr) < len(prog.Instrs) {
			fnSigs[id] = fnSig{
				paramDefs: paramDefs,
				bodyID:    curr,
			}
		}
	}

	setInstr := func(id ir.InstrID, k scalarKind) bool {
		if id == ir.NoInstr || int(id) >= len(info.instr) || k == scalarUnknown {
			return false
		}
		merged := joinScalar(info.instr[id], k)
		if merged != info.instr[id] {
			info.instr[id] = merged
			return true
		}
		return false
	}

	setDef := func(id ir.InstrID, k scalarKind) bool {
		if id == ir.NoInstr || k == scalarUnknown {
			return false
		}
		merged := joinScalar(info.def[id], k)
		if merged != info.def[id] {
			info.def[id] = merged
			return true
		}
		return false
	}

	setCompInstr := func(id ir.InstrID, sh *aotCompositeShape) bool {
		if id == ir.NoInstr || int(id) >= len(info.compInstr) || sh == nil {
			return false
		}
		cur := info.compInstr[id]
		if cur == sh || sameCompositeShape(cur, sh) {
			return false
		}
		merged, ok := mergeCompositeShapes(cur, sh)
		if !ok {
			if cur != nil {
				info.compInstr[id] = nil
				return true
			}
			return false
		}
		if !sameCompositeShape(cur, merged) {
			info.compInstr[id] = merged
			return true
		}
		return false
	}

	setCompDef := func(id ir.InstrID, sh *aotCompositeShape) bool {
		if id == ir.NoInstr || sh == nil {
			return false
		}
		cur := info.compDef[id]
		if cur == sh || sameCompositeShape(cur, sh) {
			return false
		}
		merged, ok := mergeCompositeShapes(cur, sh)
		if !ok {
			if cur != nil {
				delete(info.compDef, id)
				return true
			}
			return false
		}
		if !sameCompositeShape(cur, merged) {
			info.compDef[id] = merged
			return true
		}
		return false
	}

	mutatedRecordFields := info.mutatedFields

	type adtSingleKey struct {
		tag token.StringID
		pk  scalarKind
	}
	var adtSingleCache map[adtSingleKey]*aotCompositeShape
	getSingleADTShape := func(tag token.StringID, pk scalarKind) *aotCompositeShape {
		key := adtSingleKey{tag: tag, pk: pk}
		if adtSingleCache != nil {
			if sh := adtSingleCache[key]; sh != nil {
				return sh
			}
		} else {
			adtSingleCache = make(map[adtSingleKey]*aotCompositeShape, 8)
		}
		var comps []scalarKind
		if isNativeScalarKind(pk) {
			comps = []scalarKind{scalarInt, pk}
		} else {
			comps = []scalarKind{scalarInt}
		}
		sh := &aotCompositeShape{
			kind:       compADT,
			components: comps,
			adtTags:    map[token.StringID]scalarKind{tag: pk},
		}
		adtSingleCache[key] = sh
		return sh
	}

	var listShapes [6]*aotCompositeShape
	var arrayShapes [6]*aotCompositeShape
	getSliceShape := func(cKind compKind, elemK scalarKind) *aotCompositeShape {
		if cKind == compList {
			if sh := listShapes[elemK]; sh != nil {
				return sh
			}
			sh := &aotCompositeShape{kind: compList, components: []scalarKind{elemK}}
			listShapes[elemK] = sh
			return sh
		}
		if sh := arrayShapes[elemK]; sh != nil {
			return sh
		}
		sh := &aotCompositeShape{kind: compArray, components: []scalarKind{elemK}}
		arrayShapes[elemK] = sh
		return sh
	}

	var recFieldMap map[token.StringID]scalarKind

	for pass := 0; pass < 10; pass++ {
		changed := false
		for _, id := range reachableIDs {
			ins := prog.Instrs[id]
			switch ins.Kind {
			case ir.IRConst:
				switch ins.SubOp {
				case ir.ConstInt:
					changed = setInstr(id, scalarInt) || changed
				case ir.ConstFloat:
					changed = setInstr(id, scalarFloat) || changed
				case ir.ConstBool:
					changed = setInstr(id, scalarBool) || changed
				case ir.ConstString:
					changed = setInstr(id, scalarString) || changed
				}

			case ir.IRFn:
				changed = setInstr(id, scalarConflict) || changed

			case ir.IRAlloc:
				changed = setInstr(id, scalarConflict) || changed
				switch ins.SubOp {
				case ir.AllocTuple:
					if ins.Arg1 > 0 && int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
						var compBuf [8]scalarKind
						var comps []scalarKind
						if int(ins.Arg1) <= len(compBuf) {
							comps = compBuf[:ins.Arg1]
						} else {
							comps = make([]scalarKind, ins.Arg1)
						}
						allOK := true
						for j := uint32(0); j < ins.Arg1; j++ {
							ch := ir.InstrID(prog.Extra[ins.Arg0+j])
							if int(ch) >= len(info.instr) || !isNativeScalarKind(info.instr[ch]) {
								allOK = false
								break
							}
							comps[j] = info.instr[ch]
						}
						if allOK {
							cur := info.compInstr[id]
							matchesCur := cur != nil && cur.kind == compTuple && len(cur.components) == len(comps)
							if matchesCur {
								for j := range comps {
									if cur.components[j] != comps[j] {
										matchesCur = false
										break
									}
								}
							}
							if !matchesCur {
								heapComps := append([]scalarKind(nil), comps...)
								changed = setCompInstr(id, &aotCompositeShape{kind: compTuple, components: heapComps}) || changed
							}
						}
					}

				case ir.AllocRecord:
					if int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
						if recFieldMap == nil {
							recFieldMap = make(map[token.StringID]scalarKind, ins.Arg1/2+4)
						} else {
							clear(recFieldMap)
						}
						allOK := true
						if ins.Flags != 0 {
							if int(ins.Aux) < len(info.compInstr) && info.compInstr[ins.Aux] != nil && info.compInstr[ins.Aux].kind == compRecord {
								baseSh := info.compInstr[ins.Aux]
								for idx, fID := range baseSh.fieldIDs {
									recFieldMap[fID] = baseSh.components[idx]
								}
							} else {
								allOK = false
							}
						}
						for j := uint32(0); allOK && j+1 < ins.Arg1; j += 2 {
							fID := token.StringID(prog.Extra[ins.Arg0+j])
							valID := ir.InstrID(prog.Extra[ins.Arg0+j+1])
							if int(valID) >= len(info.instr) || !isNativeScalarKind(info.instr[valID]) {
								allOK = false
								break
							}
							recFieldMap[fID] = info.instr[valID]
						}
						if allOK && len(recFieldMap) > 0 && len(mutatedRecordFields) > 0 {
							for fID := range recFieldMap {
								if mutatedRecordFields[fID] {
									allOK = false
									break
								}
							}
						}
						if allOK && len(recFieldMap) > 0 {
							cur := info.compInstr[id]
							matchesCur := cur != nil && cur.kind == compRecord && len(cur.fieldIDs) == len(recFieldMap)
							if matchesCur {
								for idx, fID := range cur.fieldIDs {
									if k, ok := recFieldMap[fID]; !ok || k != cur.components[idx] {
										matchesCur = false
										break
									}
								}
							}
							if !matchesCur {
								fIDs := make([]token.StringID, 0, len(recFieldMap))
								for fID := range recFieldMap {
									fIDs = append(fIDs, fID)
								}
								sort.Slice(fIDs, func(a, b int) bool { return fIDs[a] < fIDs[b] })
								comps := make([]scalarKind, len(fIDs))
								for idx, fID := range fIDs {
									comps[idx] = recFieldMap[fID]
								}
								changed = setCompInstr(id, &aotCompositeShape{kind: compRecord, components: comps, fieldIDs: fIDs}) || changed
							}
						}
					}

				case ir.AllocADT:
					tag := token.StringID(ins.Data)
					if ir.InstrID(ins.Arg0) == ir.NoInstr {
						changed = setCompInstr(id, getSingleADTShape(tag, scalarUnknown)) || changed
					} else if int(ins.Arg0) < len(info.instr) && isNativeScalarKind(info.instr[ins.Arg0]) {
						pk := info.instr[ins.Arg0]
						changed = setCompInstr(id, getSingleADTShape(tag, pk)) || changed
					}

				case ir.AllocList, ir.AllocArray:
					cKind := compList
					if ins.SubOp == ir.AllocArray {
						cKind = compArray
					}
					if ins.Arg1 == 0 {
						changed = setCompInstr(id, getSliceShape(cKind, scalarUnknown)) || changed
					} else if int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
						var elemK scalarKind
						allOK := true
						for j := uint32(0); j < ins.Arg1; j++ {
							ch := ir.InstrID(prog.Extra[ins.Arg0+j])
							if int(ch) >= len(info.instr) || !isNativeScalarKind(info.instr[ch]) {
								allOK = false
								break
							}
							elemK = joinScalar(elemK, info.instr[ch])
						}
						if allOK && isNativeScalarKind(elemK) {
							changed = setCompInstr(id, getSliceShape(cKind, elemK)) || changed
						}
					}
				}

			case ir.IRApp:
				var revBuf [8]ir.InstrID
				revArgs := revBuf[:0]
				spine := id
				for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
					revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
					spine = ir.InstrID(prog.Instrs[spine].Arg0)
				}
				switch resolveMathSymbol(prog, spine, info) {
				case "Math.sqrt", "Math.sin", "Math.cos", "Math.floor", "Math.ceil", "Math.round":
					if len(revArgs) == 1 {
						changed = setInstr(revArgs[0], scalarFloat) || changed
						changed = setInstr(id, scalarFloat) || changed
					}
				case "Math.abs":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.instr) {
						m := joinScalar(info.instr[id], info.instr[revArgs[0]])
						if m == scalarInt || m == scalarFloat || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(revArgs[0], m) || changed
						}
					}
				case "Math.pow":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[1], scalarFloat) || changed
						changed = setInstr(revArgs[0], scalarFloat) || changed
						changed = setInstr(id, scalarFloat) || changed
					}
				case "Math.min", "Math.max":
					if len(revArgs) == 2 && int(revArgs[1]) < len(info.instr) && int(revArgs[0]) < len(info.instr) {
						m := joinScalar(info.instr[id], joinScalar(info.instr[revArgs[1]], info.instr[revArgs[0]]))
						if m == scalarInt || m == scalarFloat || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(revArgs[1], m) || changed
							changed = setInstr(revArgs[0], m) || changed
						}
					}
				case "String.length":
					if len(revArgs) == 1 {
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarInt) || changed
					}
				case "String.trim", "String.toUpper", "String.toLower":
					if len(revArgs) == 1 {
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarString) || changed
					}
				case "String.contains", "String.startsWith", "String.endsWith":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[1], scalarString) || changed
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarBool) || changed
					}
				case "String.indexOf":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[1], scalarString) || changed
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarInt) || changed
					}
				case "String.replace":
					if len(revArgs) == 3 {
						changed = setInstr(revArgs[2], scalarString) || changed
						changed = setInstr(revArgs[1], scalarString) || changed
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarString) || changed
					}
				case "String.substring":
					if len(revArgs) == 3 {
						changed = setInstr(revArgs[2], scalarInt) || changed
						changed = setInstr(revArgs[1], scalarInt) || changed
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarString) || changed
					}
				case "Option.isSome", "Option.isNone", "Result.isOk", "Result.isError":
					if len(revArgs) == 1 {
						changed = setInstr(id, scalarBool) || changed
					}
				case "Option.defaultValue", "Result.defaultValue":
					if len(revArgs) == 2 && int(revArgs[1]) < len(info.instr) {
						defKind := info.instr[revArgs[1]]
						if isNativeScalarKind(defKind) {
							changed = setInstr(id, defKind) || changed
						}
					}
				case "List.length", "Array.length":
					if len(revArgs) == 1 {
						changed = setInstr(id, scalarInt) || changed
					}
				case "List.isEmpty":
					if len(revArgs) == 1 {
						changed = setInstr(id, scalarBool) || changed
					}
				case "List.head":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						changed = setInstr(id, info.compInstr[revArgs[0]].components[0]) || changed
					}
				case "List.tail", "List.rev", "Array.rev":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						changed = setInstr(id, scalarConflict) || changed
						changed = setCompInstr(id, info.compInstr[revArgs[0]]) || changed
					}
				case "Array.get":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[0], scalarInt) || changed
						if int(revArgs[1]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[1]]) {
							changed = setInstr(id, info.compInstr[revArgs[1]].components[0]) || changed
						}
					}
				case "Array.append":
					if len(revArgs) == 2 {
						changed = setInstr(id, scalarConflict) || changed
						if int(revArgs[1]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[1]]) {
							changed = setCompInstr(id, info.compInstr[revArgs[1]]) || changed
						}
						if int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
							changed = setCompInstr(id, info.compInstr[revArgs[0]]) || changed
						}
					}
				case "Array.ofList":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						changed = setInstr(id, scalarConflict) || changed
						changed = setCompInstr(id, &aotCompositeShape{kind: compArray, components: info.compInstr[revArgs[0]].components}) || changed
					}
				case "Array.toList":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						changed = setInstr(id, scalarConflict) || changed
						changed = setCompInstr(id, &aotCompositeShape{kind: compList, components: info.compInstr[revArgs[0]].components}) || changed
					}
				case "List.sum":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						ek := info.compInstr[revArgs[0]].components[0]
						if ek == scalarInt || ek == scalarFloat {
							changed = setInstr(id, ek) || changed
						}
					}
				case "List.init", "Array.init":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[1], scalarInt) || changed
						if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[0], info); okL && len(pDefs) == 1 {
							changed = setDef(pDefs[0], scalarInt) || changed
							if int(bodyID) < len(info.instr) && isNativeScalarKind(info.instr[bodyID]) {
								outKind := compList
								if resolveMathSymbol(prog, spine, info) == "Array.init" {
									outKind = compArray
								}
								changed = setInstr(id, scalarConflict) || changed
								changed = setCompInstr(id, &aotCompositeShape{kind: outKind, components: []scalarKind{info.instr[bodyID]}}) || changed
							}
						}
					}
				case "List.map", "Array.map":
					if len(revArgs) == 2 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						inSh := info.compInstr[revArgs[0]]
						if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], info); okL && len(pDefs) == 1 {
							changed = setDef(pDefs[0], inSh.components[0]) || changed
							if int(bodyID) < len(info.instr) && isNativeScalarKind(info.instr[bodyID]) {
								outKind := compList
								if resolveMathSymbol(prog, spine, info) == "Array.map" {
									outKind = compArray
								}
								changed = setInstr(id, scalarConflict) || changed
								changed = setCompInstr(id, &aotCompositeShape{kind: outKind, components: []scalarKind{info.instr[bodyID]}}) || changed
							}
						}
					}
				case "List.filter", "Array.filter":
					if len(revArgs) == 2 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						inSh := info.compInstr[revArgs[0]]
						if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], info); okL && len(pDefs) == 1 {
							changed = setDef(pDefs[0], inSh.components[0]) || changed
							changed = setInstr(bodyID, scalarBool) || changed
							changed = setInstr(id, scalarConflict) || changed
							changed = setCompInstr(id, inSh) || changed
						}
					}
				case "List.fold", "Array.fold":
					if len(revArgs) == 3 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) && int(revArgs[1]) < len(info.instr) {
						inSh := info.compInstr[revArgs[0]]
						accK := info.instr[revArgs[1]]
						if isNativeScalarKind(accK) {
							if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[2], info); okL && len(pDefs) == 2 {
								changed = setDef(pDefs[0], accK) || changed
								changed = setDef(pDefs[1], inSh.components[0]) || changed
								changed = setInstr(bodyID, accK) || changed
								changed = setInstr(id, accK) || changed
							}
						}
					}
				case "List.exists", "Array.exists", "List.forall", "Array.forall":
					if len(revArgs) == 2 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						inSh := info.compInstr[revArgs[0]]
						if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], info); okL && len(pDefs) == 1 {
							changed = setDef(pDefs[0], inSh.components[0]) || changed
							changed = setInstr(bodyID, scalarBool) || changed
							changed = setInstr(id, scalarBool) || changed
						}
					}
				}
				if defID, ok := info.varDef[spine]; ok {
					if sig, okSig := fnSigs[defID]; okSig && len(revArgs) <= len(sig.paramDefs) {
						for k := 0; k < len(revArgs); k++ {
							argID := revArgs[len(revArgs)-1-k]
							if int(argID) < len(info.instr) {
								changed = setDef(sig.paramDefs[k], info.instr[argID]) || changed
							}
						}
						if len(revArgs) == len(sig.paramDefs) && int(sig.bodyID) < len(info.instr) {
							changed = setInstr(id, info.instr[sig.bodyID]) || changed
							if info.compInstr[sig.bodyID] != nil {
								changed = setCompInstr(id, info.compInstr[sig.bodyID]) || changed
							}
						}
					}
				}

			case ir.IRVar:
				if defID, ok := info.varDef[id]; ok && defID != ir.NoInstr {
					m := joinScalar(info.instr[id], info.def[defID])
					changed = setInstr(id, m) || changed
					changed = setDef(defID, m) || changed
					if sh := info.compDef[defID]; sh != nil {
						changed = setCompInstr(id, sh) || changed
					}
				} else if resolveMathSymbol(prog, id, info) == "Math.pi" {
					changed = setInstr(id, scalarFloat) || changed
				}

			case ir.IRLet:
				arg0 := ir.InstrID(ins.Arg0)
				if int(arg0) < len(info.instr) {
					m := joinScalar(info.def[id], info.instr[arg0])
					changed = setDef(id, m) || changed
					changed = setInstr(arg0, m) || changed
					if sh := info.compInstr[arg0]; sh != nil {
						changed = setCompDef(id, sh) || changed
					}
				}
				if ir.InstrID(ins.Arg1) != ir.NoInstr && int(ins.Arg1) < len(info.instr) {
					arg1 := ir.InstrID(ins.Arg1)
					m := joinScalar(info.instr[id], info.instr[arg1])
					changed = setInstr(id, m) || changed
					changed = setInstr(arg1, m) || changed
					if sh := info.compInstr[arg1]; sh != nil {
						changed = setCompInstr(id, sh) || changed
					}
				} else if int(arg0) < len(info.instr) {
					m := joinScalar(info.instr[id], info.instr[arg0])
					changed = setInstr(id, m) || changed
					changed = setInstr(arg0, m) || changed
					if sh := info.compInstr[arg0]; sh != nil {
						changed = setCompInstr(id, sh) || changed
					}
				}

			case ir.IRStore:
				if ins.SubOp == ir.StoreVar {
					if defID, ok := info.storeDef[id]; ok && defID != ir.NoInstr && int(ins.Arg1) < len(info.instr) {
						arg1 := ir.InstrID(ins.Arg1)
						m := joinScalar(info.def[defID], info.instr[arg1])
						changed = setDef(defID, m) || changed
						changed = setInstr(arg1, m) || changed
					}
				}

			case ir.IRLoad:
				if ins.SubOp == ir.LoadADTTag || ins.SubOp == ir.LoadListIsEmpty {
					changed = setInstr(id, scalarInt) || changed
				} else if resolveMathSymbol(prog, id, info) == "Math.pi" {
					changed = setInstr(id, scalarFloat) || changed
				} else if int(ins.Arg0) < len(info.compInstr) && info.compInstr[ins.Arg0] != nil {
					sh := info.compInstr[ins.Arg0]
					switch ins.SubOp {
					case ir.LoadTupleElem:
						if sh.kind == compTuple && int(ins.Arg1) < len(sh.components) {
							changed = setInstr(id, sh.components[ins.Arg1]) || changed
						}
					case ir.LoadRecordField:
						if sh.kind == compRecord {
							wantField := token.StringID(ins.Data)
							for idx, fID := range sh.fieldIDs {
								if fID == wantField {
									changed = setInstr(id, sh.components[idx]) || changed
									break
								}
							}
						}
					case ir.LoadADTPayload:
						if sh.kind == compADT {
							if cTag, hasTag := info.adtCaseTag[id]; hasTag {
								if pk := sh.adtTags[cTag]; isNativeScalarKind(pk) {
									changed = setInstr(id, pk) || changed
								}
							} else if pk := sh.singleADTPayloadKind(); isNativeScalarKind(pk) {
								changed = setInstr(id, pk) || changed
							}
						}
					case ir.LoadListHead:
						if sh.kind == compList && isNativeSliceShape(sh) {
							changed = setInstr(id, sh.components[0]) || changed
						}
					case ir.LoadListTail:
						if sh.kind == compList && isNativeSliceShape(sh) {
							changed = setInstr(id, scalarConflict) || changed
							changed = setCompInstr(id, sh) || changed
						}
					}
				}

			case ir.IRSwitch:
				var branchKind scalarKind
				var branchComp *aotCompositeShape
				compValid := true
				count := uint32(ins.Data)
				for j := uint32(0); j < count; j++ {
					target := ir.InstrID(prog.Extra[ins.Arg1+j*2+1])
					if isIgnorableSwitchBranch(prog, target) {
						continue
					}
					branchKind = joinScalar(branchKind, info.instr[target])
					if compValid {
						if info.compInstr[target] == nil {
							compValid = false
						} else if mergedC, okC := mergeCompositeShapes(branchComp, info.compInstr[target]); okC {
							branchComp = mergedC
						} else {
							compValid = false
						}
					}
				}
				aux := ir.InstrID(ins.Aux)
				if !isIgnorableSwitchBranch(prog, aux) {
					branchKind = joinScalar(branchKind, info.instr[aux])
					if compValid {
						if info.compInstr[aux] == nil {
							compValid = false
						} else if mergedC, okC := mergeCompositeShapes(branchComp, info.compInstr[aux]); okC {
							branchComp = mergedC
						} else {
							compValid = false
						}
					}
				}
				merged := joinScalar(info.instr[id], branchKind)
				if merged != scalarUnknown {
					changed = setInstr(id, merged) || changed
					for j := uint32(0); j < count; j++ {
						target := ir.InstrID(prog.Extra[ins.Arg1+j*2+1])
						if !isIgnorableSwitchBranch(prog, target) {
							changed = setInstr(target, merged) || changed
						}
					}
					if !isIgnorableSwitchBranch(prog, aux) {
						changed = setInstr(aux, merged) || changed
					}
				}
				if compValid && branchComp != nil {
					changed = setCompInstr(id, branchComp) || changed
				}

			case ir.IRPrim:
				arg0 := ir.InstrID(ins.Arg0)
				arg1 := ir.InstrID(ins.Arg1)
				switch ins.SubOp {
				case ir.PrimSeqBlock:
					if ins.Arg1 > 0 {
						last := ir.InstrID(prog.Extra[ins.Arg0+ins.Arg1-1])
						if int(last) < len(info.instr) {
							m := joinScalar(info.instr[id], info.instr[last])
							changed = setInstr(id, m) || changed
							changed = setInstr(last, m) || changed
							if sh := info.compInstr[last]; sh != nil {
								changed = setCompInstr(id, sh) || changed
							}
						}
					}
				case ir.PrimForTo:
					changed = setDef(id, scalarInt) || changed
				case ir.PrimSprintf:
					changed = setInstr(id, scalarString) || changed
				case ir.PrimMod:
					changed = setInstr(id, scalarInt) || changed
					changed = setInstr(arg0, scalarInt) || changed
					changed = setInstr(arg1, scalarInt) || changed
				case ir.PrimNot:
					changed = setInstr(id, scalarBool) || changed
					changed = setInstr(arg0, scalarBool) || changed
				case ir.PrimAnd, ir.PrimOr:
					changed = setInstr(id, scalarBool) || changed
					changed = setInstr(arg0, scalarBool) || changed
					changed = setInstr(arg1, scalarBool) || changed
				case ir.PrimNeg:
					if int(arg0) < len(info.instr) {
						m := joinScalar(info.instr[id], info.instr[arg0])
						if m == scalarInt || m == scalarFloat || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(arg0, m) || changed
						}
					}
				case ir.PrimSub, ir.PrimMul, ir.PrimDiv:
					if int(arg0) < len(info.instr) && int(arg1) < len(info.instr) {
						m := joinScalar(info.instr[id], joinScalar(info.instr[arg0], info.instr[arg1]))
						if m == scalarInt || m == scalarFloat || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(arg0, m) || changed
							changed = setInstr(arg1, m) || changed
						}
					}
				case ir.PrimAdd:
					if int(arg0) < len(info.instr) && int(arg1) < len(info.instr) {
						m := joinScalar(info.instr[id], joinScalar(info.instr[arg0], info.instr[arg1]))
						if m == scalarInt || m == scalarFloat || m == scalarString || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(arg0, m) || changed
							changed = setInstr(arg1, m) || changed
						}
					}
				case ir.PrimLt, ir.PrimLe, ir.PrimGt, ir.PrimGe, ir.PrimEq, ir.PrimNeq:
					changed = setInstr(id, scalarBool) || changed
					if int(arg0) < len(info.instr) && int(arg1) < len(info.instr) {
						opKind := joinScalar(info.instr[arg0], info.instr[arg1])
						if opKind != scalarUnknown {
							changed = setInstr(arg0, opKind) || changed
							changed = setInstr(arg1, opKind) || changed
						}
					}
				case ir.PrimCons:
					changed = setInstr(id, scalarConflict) || changed
					if int(arg0) < len(info.instr) && isNativeScalarKind(info.instr[arg0]) {
						sh := getSliceShape(compList, info.instr[arg0])
						changed = setCompInstr(id, sh) || changed
						changed = setCompInstr(arg1, sh) || changed
					}
				case ir.PrimAppend:
					changed = setInstr(id, scalarConflict) || changed
					if int(arg0) < len(info.compInstr) && isNativeSliceShape(info.compInstr[arg0]) {
						changed = setCompInstr(id, info.compInstr[arg0]) || changed
						changed = setCompInstr(arg1, info.compInstr[arg0]) || changed
					}
					if int(arg1) < len(info.compInstr) && isNativeSliceShape(info.compInstr[arg1]) {
						changed = setCompInstr(id, info.compInstr[arg1]) || changed
						changed = setCompInstr(arg0, info.compInstr[arg1]) || changed
					}
				case ir.PrimRange:
					changed = setInstr(id, scalarConflict) || changed
					changed = setInstr(arg0, scalarInt) || changed
					changed = setInstr(arg1, scalarInt) || changed
					changed = setCompInstr(id, getSliceShape(compList, scalarInt)) || changed
				}
			}
		}
		if !changed {
			break
		}
	}

	candidates := make(map[ir.InstrID]*aotNativeFn)
	for letID, sig := range fnSigs {
		retKind := info.instr[sig.bodyID]
		retComp := info.compInstr[sig.bodyID]
		if retComp != nil && (retComp.kind == compList || retComp.kind == compArray) && !isNativeSliceShape(retComp) {
			retComp = nil
		}
		if !isNativeScalarKind(retKind) && retComp == nil {
			continue
		}
		paramKinds := make([]scalarKind, len(sig.paramDefs))
		allScalar := true
		for k, pDef := range sig.paramDefs {
			pk := info.def[pDef]
			if !isNativeScalarKind(pk) {
				allScalar = false
				break
			}
			paramKinds[k] = pk
		}
		if !allScalar {
			continue
		}
		fnName := prog.Strings.String(token.StringID(prog.Instrs[letID].Data))
		candidates[letID] = &aotNativeFn{
			letID:      letID,
			name:       fnName,
			paramDefs:  sig.paramDefs,
			paramKinds: paramKinds,
			bodyID:     sig.bodyID,
			retKind:    retKind,
			retComp:    retComp,
		}
	}

	if len(candidates) > 0 {
		// Build candidate caller->callee dependency graph once so disqualifying
		// a callee only re-validates its affected callers (O(F + E) instead of O(F^2)),
		// and validate callees before callers via post-order traversal.
		candIDs := make([]ir.InstrID, 0, len(candidates))
		for letID := range candidates {
			candIDs = append(candIDs, letID)
		}
		sort.Slice(candIDs, func(a, b int) bool { return candIDs[a] < candIDs[b] })

		calleesOf := make(map[ir.InstrID][]ir.InstrID, len(candidates))
		callersOf := make(map[ir.InstrID][]ir.InstrID, len(candidates))
		visitStamp := make([]uint32, len(prog.Instrs))
		var epoch uint32
		seenEdge := make(map[ir.InstrID]uint32, len(candidates))
		for _, letID := range candIDs {
			epoch++
			fn := candidates[letID]
			var collectDeps func(id ir.InstrID)
			collectDeps = func(id ir.InstrID) {
				if id == ir.NoInstr || int(id) >= len(prog.Instrs) || visitStamp[id] == epoch {
					return
				}
				visitStamp[id] = epoch
				ins := prog.Instrs[id]
				if ins.Kind == ir.IRVar {
					if defID, ok := info.varDef[id]; ok && defID != letID {
						if candidates[defID] != nil {
							if seenEdge[defID] != epoch {
								seenEdge[defID] = epoch
								calleesOf[letID] = append(calleesOf[letID], defID)
								callersOf[defID] = append(callersOf[defID], letID)
							}
						} else if int(defID) < len(prog.Instrs) && prog.Instrs[defID].Kind == ir.IRLet {
							// Non-candidate lambda bindings may be inlined by resolveLambdaChain
							// (e.g. List.map helper xs); follow through to any candidate callees.
							rhs := ir.InstrID(prog.Instrs[defID].Arg0)
							if rhs != ir.NoInstr && int(rhs) < len(prog.Instrs) && prog.Instrs[rhs].Kind == ir.IRFn {
								collectDeps(rhs)
							}
						}
					}
					return
				}
				prog.VisitChildren(id, collectDeps)
			}
			collectDeps(fn.bodyID)
		}

		// Post-order DFS so callees are evaluated before their callers.
		postOrder := make([]ir.InstrID, 0, len(candIDs))
		color := make(map[ir.InstrID]uint8, len(candIDs))
		var dfsOrder func(id ir.InstrID)
		dfsOrder = func(id ir.InstrID) {
			color[id] = 1
			for _, callee := range calleesOf[id] {
				if color[callee] == 0 {
					dfsOrder(callee)
				}
			}
			color[id] = 2
			postOrder = append(postOrder, id)
		}
		for _, letID := range candIDs {
			if color[letID] == 0 {
				dfsOrder(letID)
			}
		}

		queue := postOrder
		inQueue := make(map[ir.InstrID]bool, len(candIDs))
		for _, letID := range queue {
			inQueue[letID] = true
		}
		validated := make(map[ir.InstrID]bool, len(candIDs))
		for len(queue) > 0 {
			letID := queue[0]
			queue = queue[1:]
			inQueue[letID] = false
			fn := candidates[letID]
			if fn == nil {
				continue
			}
			vars := newNativeVarScope(len(fn.paramDefs) + 4)
			for k, pDef := range fn.paramDefs {
				vars.localVars[pDef] = fmt.Sprintf("p_%d", k)
			}
			hasTailLoop := false
			bodyCode, ok := emitNativeBlockWithTailFlag(prog, fn.bodyID, fn.retKind, fn.retComp, info, candidates, vars, letID, &hasTailLoop)
			if !ok {
				delete(candidates, letID)
				delete(validated, letID)
				for _, caller := range callersOf[letID] {
					if candidates[caller] != nil && validated[caller] && !inQueue[caller] {
						inQueue[caller] = true
						queue = append(queue, caller)
					}
				}
			} else {
				validated[letID] = true
				fn.bodyCode = bodyCode
				fn.hasTailLoop = hasTailLoop
			}
		}
	}
	info.nativeFns = candidates
	return info
}

func markADTSwitchCasePayloads(prog *ir.Program, info *aotScalarInfo) {
	for i, ins := range prog.Instrs {
		if i < len(info.refCount) && info.refCount[i] == 0 {
			continue
		}
		if ins.Kind != ir.IRSwitch || int(ins.Arg0) >= len(prog.Instrs) {
			continue
		}
		tagIns := prog.Instrs[ins.Arg0]
		if tagIns.Kind != ir.IRLoad || tagIns.SubOp != ir.LoadADTTag {
			continue
		}
		scrutID := ir.InstrID(tagIns.Arg0)
		scrutDef := info.varDef[scrutID]
		count := uint32(ins.Data)
		for j := uint32(0); j < count; j++ {
			if int(ins.Arg1+j*2+1) >= len(prog.Extra) {
				continue
			}
			caseTag := token.StringID(prog.Extra[ins.Arg1+j*2])
			target := ir.InstrID(prog.Extra[ins.Arg1+j*2+1])
			markCasePayloadLoads(prog, target, scrutID, scrutDef, caseTag, info, make(map[ir.InstrID]bool))
		}
	}
}

func markCasePayloadLoads(prog *ir.Program, id, scrutID, scrutDef ir.InstrID, caseTag token.StringID, info *aotScalarInfo, visited map[ir.InstrID]bool) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) || visited[id] {
		return
	}
	visited[id] = true
	ins := prog.Instrs[id]
	switch ins.Kind {
	case ir.IRLoad:
		if ins.SubOp == ir.LoadADTPayload {
			arg0 := ir.InstrID(ins.Arg0)
			if arg0 == scrutID || (scrutDef != ir.NoInstr && info.varDef[arg0] == scrutDef) {
				info.adtCaseTag[id] = caseTag
			}
		}
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg0), scrutID, scrutDef, caseTag, info, visited)
	case ir.IRLet:
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg0), scrutID, scrutDef, caseTag, info, visited)
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg1), scrutID, scrutDef, caseTag, info, visited)
	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock {
			for i := uint32(0); i < ins.Arg1; i++ {
				if int(ins.Arg0+i) < len(prog.Extra) {
					markCasePayloadLoads(prog, ir.InstrID(prog.Extra[ins.Arg0+i]), scrutID, scrutDef, caseTag, info, visited)
				}
			}
			return
		}
		if ins.SubOp == ir.PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				if int(ins.Arg0+i) < len(prog.Extra) {
					markCasePayloadLoads(prog, ir.InstrID(prog.Extra[ins.Arg0+i]), scrutID, scrutDef, caseTag, info, visited)
				}
			}
			return
		}
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg0), scrutID, scrutDef, caseTag, info, visited)
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg1), scrutID, scrutDef, caseTag, info, visited)
	case ir.IRApp:
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg0), scrutID, scrutDef, caseTag, info, visited)
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg1), scrutID, scrutDef, caseTag, info, visited)
	}
}

func isNativeScalarKind(k scalarKind) bool {
	return k == scalarInt || k == scalarFloat || k == scalarBool || k == scalarString
}

func goTypeForScalar(k scalarKind) string {
	switch k {
	case scalarInt:
		return "int64"
	case scalarFloat:
		return "float64"
	case scalarBool:
		return "bool"
	case scalarString:
		return "string"
	default:
		return "int64"
	}
}

func zeroLiteralForScalar(k scalarKind) string {
	switch k {
	case scalarInt:
		return "int64(0)"
	case scalarFloat:
		return "float64(0)"
	case scalarBool:
		return "false"
	case scalarString:
		return "\"\""
	default:
		return "int64(0)"
	}
}

func boxScalarExpr(k scalarKind, expr string) string {
	switch k {
	case scalarInt:
		return fmt.Sprintf("runtime.IntVal{V: %s}", expr)
	case scalarFloat:
		return fmt.Sprintf("runtime.FloatVal{V: %s}", expr)
	case scalarBool:
		return fmt.Sprintf("runtime.BoolVal{V: %s}", expr)
	case scalarString:
		return fmt.Sprintf("runtime.StringVal{V: %s}", expr)
	default:
		return "runtime.Unit"
	}
}

func goReturnTypeForFn(fn *aotNativeFn) string {
	if fn.retComp != nil {
		if fn.retComp.kind == compList || fn.retComp.kind == compArray {
			return goTypeForCompositeComponent(fn.retComp, 0)
		}
		parts := make([]string, len(fn.retComp.components))
		for i, ck := range fn.retComp.components {
			parts[i] = goTypeForScalar(ck)
		}
		return fmt.Sprintf("(%s)", strings.Join(parts, ", "))
	}
	return goTypeForScalar(fn.retKind)
}

func emitAOTNativeFunctions(buf *bytes.Buffer, _ *ir.Program, scalars *aotScalarInfo) {
	if scalars == nil || len(scalars.nativeFns) == 0 {
		return
	}
	var ids []int
	for id := range scalars.nativeFns {
		ids = append(ids, int(id))
	}
	sort.Ints(ids)
	for _, rawID := range ids {
		fn := scalars.nativeFns[ir.InstrID(rawID)]
		var params []string
		for k, pk := range fn.paramKinds {
			params = append(params, fmt.Sprintf("p_%d %s", k, goTypeForScalar(pk)))
		}
		fmt.Fprintf(buf, "// Native unboxed Go function for %s\n", fn.name)
		fmt.Fprintf(buf, "func aotFn_%d(%s) %s {\n", fn.letID, strings.Join(params, ", "), goReturnTypeForFn(fn))
		if fn.hasTailLoop {
			buf.WriteString("\tvar aotTick int64\n")
			buf.WriteString("aotTailLoop:\n\tfor {\n")
			buf.WriteString("\t\taotTick++\n")
			buf.WriteString("\t\tif (aotMaxSteps > 0 || aotCtx != nil) && aotTick&aotBatchMask == 0 {\n")
			buf.WriteString("\t\t\taotCheckLimitsBatch(aotBatchMask + 1)\n")
			buf.WriteString("\t\t}\n")
			buf.WriteString(fn.bodyCode)
			buf.WriteString("\t}\n")
		} else {
			buf.WriteString("\taotCheckLimits()\n")
			buf.WriteString(fn.bodyCode)
		}
		buf.WriteString("}\n\n")
	}
}

type localVarUndo struct {
	id      ir.InstrID
	prev    string
	existed bool
}

type compVarUndo struct {
	id      ir.InstrID
	prev    []string
	existed bool
}

type nativeVarScopeMark struct {
	local int
	comp  int
}

type nativeVarScope struct {
	localVars  map[ir.InstrID]string
	compVars   map[ir.InstrID][]string
	localTrail []localVarUndo
	compTrail  []compVarUndo
}

func newNativeVarScope(capHint int) *nativeVarScope {
	return &nativeVarScope{
		localVars:  make(map[ir.InstrID]string, capHint),
		localTrail: make([]localVarUndo, 0, capHint),
	}
}

func (s *nativeVarScope) mark() nativeVarScopeMark {
	return nativeVarScopeMark{local: len(s.localTrail), comp: len(s.compTrail)}
}

func (s *nativeVarScope) setLocal(id ir.InstrID, name string) {
	prev, existed := s.localVars[id]
	s.localTrail = append(s.localTrail, localVarUndo{id: id, prev: prev, existed: existed})
	s.localVars[id] = name
}

func (s *nativeVarScope) setComp(id ir.InstrID, names []string) {
	if s.compVars == nil {
		s.compVars = make(map[ir.InstrID][]string, 4)
	}
	prev, existed := s.compVars[id]
	s.compTrail = append(s.compTrail, compVarUndo{id: id, prev: prev, existed: existed})
	s.compVars[id] = names
}

func (s *nativeVarScope) unwind(m nativeVarScopeMark) {
	for i := len(s.localTrail) - 1; i >= m.local; i-- {
		u := s.localTrail[i]
		if u.existed {
			s.localVars[u.id] = u.prev
		} else {
			delete(s.localVars, u.id)
		}
	}
	s.localTrail = s.localTrail[:m.local]
	for i := len(s.compTrail) - 1; i >= m.comp; i-- {
		u := s.compTrail[i]
		if u.existed {
			s.compVars[u.id] = u.prev
		} else {
			delete(s.compVars, u.id)
		}
	}
	s.compTrail = s.compTrail[:m.comp]
}

func isLetOnlySeqBlock(prog *ir.Program, id ir.InstrID) bool {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return false
	}
	ins := prog.Instrs[id]
	if ins.Kind != ir.IRPrim || ins.SubOp != ir.PrimSeqBlock || ins.Arg1 == 0 {
		return false
	}
	for i := uint32(0); i < ins.Arg1; i++ {
		if int(ins.Arg0+i) >= len(prog.Extra) {
			return false
		}
		ch := ir.InstrID(prog.Extra[ins.Arg0+i])
		if int(ch) >= len(prog.Instrs) {
			return false
		}
		chIns := prog.Instrs[ch]
		if chIns.Kind == ir.IRLet && chIns.Flags == 0 && ir.InstrID(chIns.Arg1) == ir.NoInstr {
			continue
		}
		if isLetOnlySeqBlock(prog, ch) {
			continue
		}
		return false
	}
	return true
}

func flattenSeqBlockChildren(prog *ir.Program, ins ir.IRInstr) []ir.InstrID {
	var out []ir.InstrID
	var appendChildren func(bIns ir.IRInstr, allLets bool)
	appendChildren = func(bIns ir.IRInstr, allLets bool) {
		for i := uint32(0); i < bIns.Arg1; i++ {
			if int(bIns.Arg0+i) >= len(prog.Extra) {
				continue
			}
			ch := ir.InstrID(prog.Extra[bIns.Arg0+i])
			isLast := !allLets && (i == bIns.Arg1-1)
			if !isLast && isLetOnlySeqBlock(prog, ch) {
				appendChildren(prog.Instrs[ch], true)
			} else {
				out = append(out, ch)
			}
		}
	}
	appendChildren(ins, false)
	return out
}

func emitNativeLetBinding(prog *ir.Program, letID, rhsID ir.InstrID, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	isMutable := int(letID) < len(prog.Instrs) && prog.Instrs[letID].Flags&ir.IRFlagMutable != 0
	if compShape := scalars.compDef[letID]; compShape != nil {
		if isMutable {
			return "", false
		}
		cVars := make([]string, len(compShape.components))
		for i := range compShape.components {
			cVars[i] = fmt.Sprintf("local_%d_c%d", letID, i)
		}
		stmtCode, ok := emitNativeCompositeDecl(prog, rhsID, compShape, cVars, scalars, candidates, vars)
		if !ok {
			return "", false
		}
		vars.setComp(letID, cVars)
		var sb strings.Builder
		sb.WriteString(stmtCode)
		for _, cv := range cVars {
			fmt.Fprintf(&sb, "\t_ = %s\n", cv)
		}
		return sb.String(), true
	}

	k := scalars.def[letID]
	if !isNativeScalarKind(k) {
		return "", false
	}
	rhsExpr, ok := nativeScalarExpr(prog, rhsID, k, scalars, candidates, vars)
	if !ok {
		return "", false
	}
	localName := fmt.Sprintf("local_%d", letID)
	vars.setLocal(letID, localName)
	return fmt.Sprintf("\t%s := %s\n\t_ = %s\n", localName, rhsExpr, localName), true
}

func isUnboxableNativeLet(ins ir.IRInstr, letID ir.InstrID, scalars *aotScalarInfo) bool {
	if ins.Kind != ir.IRLet {
		return false
	}
	if ins.Flags == 0 {
		return true
	}
	return ins.Flags == ir.IRFlagMutable && scalars != nil && !scalars.capturedDefs[letID]
}

// emitNativeStmt lowers unit-valued imperative statements (let mutable, IRStore,
// PrimWhile, PrimForTo, PrimSeqBlock, unit if/else) inside aotNativeFn (OPT-BE-03).
func emitNativeStmt(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	return emitNativeStmtWithFB(prog, id, scalars, candidates, vars, &nativeFallbackCtx{})
}

func emitNativeStmtWithFB(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, fbCtx *nativeFallbackCtx) (string, bool) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return "", false
	}
	if fbCtx != nil {
		if entry, ok := fbCtx.active[id]; ok {
			entry.used = true
			return fmt.Sprintf("\t%s = true\n\tbreak %s\n", entry.flag, entry.label), true
		}
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst:
		if ins.SubOp == ir.ConstUnit {
			return "", true
		}
		return "", false

	case ir.IRLet:
		if !isUnboxableNativeLet(ins, id, scalars) {
			return "", false
		}
		if ir.InstrID(ins.Arg1) == ir.NoInstr {
			return emitNativeLetBinding(prog, id, ir.InstrID(ins.Arg0), scalars, candidates, vars)
		}
		mark := vars.mark()
		var out strings.Builder
		curID := id
		for curID != ir.NoInstr && int(curID) < len(prog.Instrs) {
			if curID != id && fbCtx != nil && fbCtx.active[curID] != nil {
				break
			}
			cIns := prog.Instrs[curID]
			if cIns.Kind != ir.IRLet || !isUnboxableNativeLet(cIns, curID, scalars) || ir.InstrID(cIns.Arg1) == ir.NoInstr {
				break
			}
			bindCode, ok := emitNativeLetBinding(prog, curID, ir.InstrID(cIns.Arg0), scalars, candidates, vars)
			if !ok {
				vars.unwind(mark)
				return "", false
			}
			out.WriteString(bindCode)
			curID = ir.InstrID(cIns.Arg1)
		}
		restCode, ok := emitNativeStmtWithFB(prog, curID, scalars, candidates, vars, fbCtx)
		vars.unwind(mark)
		if !ok {
			return "", false
		}
		out.WriteString(restCode)
		return out.String(), true

	case ir.IRStore:
		if ins.SubOp != ir.StoreVar {
			return "", false
		}
		defID, ok := scalars.storeDef[id]
		if !ok || defID == ir.NoInstr || scalars.capturedDefs[defID] {
			return "", false
		}
		if int(defID) >= len(prog.Instrs) || prog.Instrs[defID].Kind != ir.IRLet || prog.Instrs[defID].Flags != ir.IRFlagMutable {
			return "", false
		}
		targetVar, exists := vars.localVars[defID]
		if !exists {
			return "", false
		}
		k := scalars.def[defID]
		if !isNativeScalarKind(k) {
			return "", false
		}
		rhsExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), k, scalars, candidates, vars)
		if !ok {
			return "", false
		}
		return fmt.Sprintf("\t%s = %s\n", targetVar, rhsExpr), true

	case ir.IRPrim:
		switch ins.SubOp {
		case ir.PrimSeqBlock:
			if ins.Arg1 == 0 {
				return "", true
			}
			children := flattenSeqBlockChildren(prog, ins)
			mark := vars.mark()
			var out strings.Builder
			for idx, ch := range children {
				if int(ch) >= len(prog.Instrs) {
					vars.unwind(mark)
					return "", false
				}
				chIns := prog.Instrs[ch]
				if isUnboxableNativeLet(chIns, ch, scalars) && ir.InstrID(chIns.Arg1) == ir.NoInstr {
					bindCode, ok := emitNativeLetBinding(prog, ch, ir.InstrID(chIns.Arg0), scalars, candidates, vars)
					if !ok {
						vars.unwind(mark)
						return "", false
					}
					out.WriteString(bindCode)
					continue
				}
				chFB := fbCtx
				if idx < len(children)-1 {
					chFB = &nativeFallbackCtx{}
				}
				stCode, ok := emitNativeStmtWithFB(prog, ch, scalars, candidates, vars, chFB)
				if !ok {
					vars.unwind(mark)
					return "", false
				}
				out.WriteString(stCode)
			}
			vars.unwind(mark)
			return out.String(), true

		case ir.PrimWhile:
			condExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars)
			if !ok {
				return "", false
			}
			bodyCode, ok := emitNativeStmt(prog, ir.InstrID(ins.Arg1), scalars, candidates, vars)
			if !ok {
				return "", false
			}
			var sb strings.Builder
			fmt.Fprintf(&sb, "\tvar aotLoopTick_%d int64\n", id)
			fmt.Fprintf(&sb, "\tfor %s {\n", condExpr)
			fmt.Fprintf(&sb, "\t\taotLoopTick_%d++\n", id)
			fmt.Fprintf(&sb, "\t\tif (aotMaxSteps > 0 || aotCtx != nil) && aotLoopTick_%d&aotBatchMask == 0 {\n", id)
			sb.WriteString("\t\t\taotCheckLimitsBatch(aotBatchMask + 1)\n")
			sb.WriteString("\t\t}\n")
			sb.WriteString(bodyCode)
			sb.WriteString("\t}\n")
			return sb.String(), true

		case ir.PrimForTo:
			if int(ins.Arg0) >= len(prog.Instrs) {
				return "", false
			}
			rIns := prog.Instrs[ins.Arg0]
			if rIns.Kind != ir.IRPrim || rIns.SubOp != ir.PrimRange {
				return "", false
			}
			startExpr, okS := nativeScalarExpr(prog, ir.InstrID(rIns.Arg0), scalarInt, scalars, candidates, vars)
			endExpr, okE := nativeScalarExpr(prog, ir.InstrID(rIns.Arg1), scalarInt, scalars, candidates, vars)
			if !okS || !okE {
				return "", false
			}
			loopVar := fmt.Sprintf("local_%d", id)
			mark := vars.mark()
			vars.setLocal(id, loopVar)
			bodyCode, okB := emitNativeStmt(prog, ir.InstrID(ins.Arg1), scalars, candidates, vars)
			vars.unwind(mark)
			if !okB {
				return "", false
			}
			downto := ins.Flags != 0 || rIns.Flags != 0
			var sb strings.Builder
			fmt.Fprintf(&sb, "\tvar aotLoopTick_%d int64\n", id)
			if downto {
				fmt.Fprintf(&sb, "\tfor %s, aotEnd_%d := %s, %s; %s >= aotEnd_%d; %s-- {\n",
					loopVar, id, startExpr, endExpr, loopVar, id, loopVar)
			} else {
				fmt.Fprintf(&sb, "\tfor %s, aotEnd_%d := %s, %s; %s <= aotEnd_%d; %s++ {\n",
					loopVar, id, startExpr, endExpr, loopVar, id, loopVar)
			}
			fmt.Fprintf(&sb, "\t\t_ = %s\n", loopVar)
			fmt.Fprintf(&sb, "\t\taotLoopTick_%d++\n", id)
			fmt.Fprintf(&sb, "\t\tif (aotMaxSteps > 0 || aotCtx != nil) && aotLoopTick_%d&aotBatchMask == 0 {\n", id)
			sb.WriteString("\t\t\taotCheckLimitsBatch(aotBatchMask + 1)\n")
			sb.WriteString("\t\t}\n")
			sb.WriteString(bodyCode)
			if downto {
				fmt.Fprintf(&sb, "\t\tif %s == aotEnd_%d {\n\t\t\tbreak\n\t\t}\n", loopVar, id)
			} else {
				fmt.Fprintf(&sb, "\t\tif %s == aotEnd_%d {\n\t\t\tbreak\n\t\t}\n", loopVar, id)
			}
			sb.WriteString("\t}\n")
			return sb.String(), true
		}

	case ir.IRSwitch:
		count := uint32(ins.Data)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			auxID := ir.InstrID(ins.Aux)
			if caseTag == 0 || caseTag == 1 {
				if condExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars); ok {
					var fbEntry *nativeFallbackLabel
					if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
						fbEntry = fbCtx.register(scalars, auxID, true)
					}
					targetCode, okT := emitNativeStmtWithFB(prog, target, scalars, candidates, vars, fbCtx)
					if fbEntry != nil {
						delete(fbCtx.active, auxID)
					}
					auxCode, okA := emitNativeStmtWithFB(prog, auxID, scalars, candidates, vars, fbCtx)
					if okT && okA {
						cond := condExpr
						if caseTag == 0 {
							cond = fmt.Sprintf("!(%s)", condExpr)
						}
						if fbEntry != nil && fbEntry.used {
							return fmt.Sprintf("\t%s := false\n%s:\n\tswitch {\n\tcase %s:\n%s\tdefault:\n\t\t%s = true\n\t}\n\tif %s {\n%s\t}\n",
								fbEntry.flag, fbEntry.label, cond, targetCode, fbEntry.flag, fbEntry.flag, auxCode), true
						}
						if auxCode == "" {
							return fmt.Sprintf("\tif %s {\n%s\t}\n", cond, targetCode), true
						}
						return fmt.Sprintf("\tif %s {\n%s\t} else {\n%s\t}\n", cond, targetCode, auxCode), true
					}
				}
			}
		}
	}

	return "", false
}

func emitNativeBlock(prog *ir.Program, id ir.InstrID, retKind scalarKind, retComp *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, selfLetID ir.InstrID) (string, bool) {
	return emitNativeBlockWithFB(prog, id, retKind, retComp, scalars, candidates, vars, selfLetID, &nativeFallbackCtx{}, nil)
}

func emitNativeBlockWithTailFlag(prog *ir.Program, id ir.InstrID, retKind scalarKind, retComp *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, selfLetID ir.InstrID, hasTailLoop *bool) (string, bool) {
	return emitNativeBlockWithFB(prog, id, retKind, retComp, scalars, candidates, vars, selfLetID, &nativeFallbackCtx{}, hasTailLoop)
}

func emitNativeBlockWithFB(prog *ir.Program, id ir.InstrID, retKind scalarKind, retComp *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, selfLetID ir.InstrID, fbCtx *nativeFallbackCtx, hasTailLoop *bool) (string, bool) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return "", false
	}
	if fbCtx != nil {
		if entry, ok := fbCtx.active[id]; ok {
			entry.used = true
			return fmt.Sprintf("\tbreak %s\n", entry.label), true
		}
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRLet:
		if !isUnboxableNativeLet(ins, id, scalars) || ir.InstrID(ins.Arg1) == ir.NoInstr {
			return "", false
		}
		mark := vars.mark()
		var out strings.Builder
		curID := id
		for curID != ir.NoInstr && int(curID) < len(prog.Instrs) {
			if curID != id && fbCtx != nil && fbCtx.active[curID] != nil {
				break
			}
			cIns := prog.Instrs[curID]
			if cIns.Kind != ir.IRLet || !isUnboxableNativeLet(cIns, curID, scalars) || ir.InstrID(cIns.Arg1) == ir.NoInstr {
				break
			}
			bindCode, ok := emitNativeLetBinding(prog, curID, ir.InstrID(cIns.Arg0), scalars, candidates, vars)
			if !ok {
				vars.unwind(mark)
				return "", false
			}
			out.WriteString(bindCode)
			curID = ir.InstrID(cIns.Arg1)
		}
		restCode, ok := emitNativeBlockWithFB(prog, curID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
		vars.unwind(mark)
		if !ok {
			return "", false
		}
		out.WriteString(restCode)
		return out.String(), true

	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock && ins.Arg1 > 0 {
			children := flattenSeqBlockChildren(prog, ins)
			if len(children) == 0 {
				return "", false
			}
			mark := vars.mark()
			var out strings.Builder
			for j := 0; j < len(children)-1; j++ {
				ch := children[j]
				if int(ch) >= len(prog.Instrs) {
					vars.unwind(mark)
					return "", false
				}
				chIns := prog.Instrs[ch]
				if isUnboxableNativeLet(chIns, ch, scalars) && ir.InstrID(chIns.Arg1) == ir.NoInstr {
					bindCode, ok := emitNativeLetBinding(prog, ch, ir.InstrID(chIns.Arg0), scalars, candidates, vars)
					if !ok {
						vars.unwind(mark)
						return "", false
					}
					out.WriteString(bindCode)
					continue
				}
				stmtCode, ok := emitNativeStmt(prog, ch, scalars, candidates, vars)
				if !ok {
					vars.unwind(mark)
					return "", false
				}
				out.WriteString(stmtCode)
			}
			lastChild := children[len(children)-1]
			tailCode, ok := emitNativeBlockWithFB(prog, lastChild, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
			vars.unwind(mark)
			if !ok {
				return "", false
			}
			out.WriteString(tailCode)
			return out.String(), true
		}

	case ir.IRSwitch:
		count := uint32(ins.Data)
		auxID := ir.InstrID(ins.Aux)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			if caseTag == 0 || caseTag == 1 {
				if condExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars); ok {
					var fbEntry *nativeFallbackLabel
					if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
						fbEntry = fbCtx.register(scalars, auxID, false)
					}
					targetCode, okT := emitNativeBlockWithFB(prog, target, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
					if fbEntry != nil {
						delete(fbCtx.active, auxID)
					}
					auxCode, okA := emitNativeBlockWithFB(prog, auxID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
					if okT && okA {
						cond := condExpr
						if caseTag == 0 {
							cond = fmt.Sprintf("!(%s)", condExpr)
						}
						if fbEntry != nil && fbEntry.used {
							return fmt.Sprintf("%s:\n\tswitch {\n\tcase %s:\n%s\t}\n%s", fbEntry.label, cond, targetCode, auxCode), true
						}
						return fmt.Sprintf("\tif %s {\n%s\t}\n%s", cond, targetCode, auxCode), true
					}
				}
			}
		}
		if scrExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars); ok {
			var fbEntry *nativeFallbackLabel
			if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
				fbEntry = fbCtx.register(scalars, auxID, false)
			}
			var casesBuf strings.Builder
			seenTags := make(map[uint32]bool, count)
			for i := uint32(0); i < count; i++ {
				caseTag := prog.Extra[ins.Arg1+i*2]
				target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
				if seenTags[caseTag] {
					continue
				}
				seenTags[caseTag] = true
				cCode, okC := emitNativeBlockWithFB(prog, target, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
				if !okC {
					if fbEntry != nil {
						delete(fbCtx.active, auxID)
					}
					return "", false
				}
				fmt.Fprintf(&casesBuf, "\tcase %d:\n%s", caseTag, cCode)
			}
			if fbEntry != nil {
				delete(fbCtx.active, auxID)
			}
			var dCode string
			if isIgnorableSwitchBranch(prog, auxID) {
				if retComp != nil {
					zeros := make([]string, len(retComp.components))
					for i := range retComp.components {
						zeros[i] = zeroLiteralForCompositeComponent(retComp, i)
					}
					dCode = fmt.Sprintf("\treturn %s\n", strings.Join(zeros, ", "))
				} else {
					dCode = fmt.Sprintf("\treturn %s\n", zeroLiteralForScalar(retKind))
				}
			} else {
				var okD bool
				dCode, okD = emitNativeBlockWithFB(prog, auxID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
				if !okD {
					return "", false
				}
			}
			var sb strings.Builder
			if fbEntry != nil && fbEntry.used {
				fmt.Fprintf(&sb, "%s:\n\tswitch int64(%s) {\n%s\t}\n%s", fbEntry.label, scrExpr, casesBuf.String(), dCode)
			} else {
				fmt.Fprintf(&sb, "\tswitch int64(%s) {\n%s\tdefault:\n%s\t}\n", scrExpr, casesBuf.String(), dCode)
			}
			return sb.String(), true
		}
		return "", false

	case ir.IRApp:
		if selfFn, okSelf := candidates[selfLetID]; okSelf && selfFn != nil {
			var revBuf [8]ir.InstrID
			revArgs := revBuf[:0]
			spine := id
			for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
				revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
				spine = ir.InstrID(prog.Instrs[spine].Arg0)
			}
			if defID, okDef := scalars.varDef[spine]; okDef && defID == selfLetID && len(revArgs) == len(selfFn.paramDefs) {
				lhsParams := make([]string, len(revArgs))
				rhsArgs := make([]string, len(revArgs))
				allArgsOK := true
				for k := 0; k < len(revArgs); k++ {
					argID := revArgs[len(revArgs)-1-k]
					aExpr, okA := nativeScalarExpr(prog, argID, selfFn.paramKinds[k], scalars, candidates, vars)
					if !okA {
						allArgsOK = false
						break
					}
					lhsParams[k] = fmt.Sprintf("p_%d", k)
					rhsArgs[k] = aExpr
				}
				if allArgsOK {
					if hasTailLoop != nil {
						*hasTailLoop = true
					}
					return fmt.Sprintf("\t// Native tail-call loop step (zero-allocation TCO)\n\t%s = %s\n\tcontinue aotTailLoop\n",
						strings.Join(lhsParams, ", "), strings.Join(rhsArgs, ", ")), true
				}
			}
		}
	}

	if retComp != nil {
		if callExpr, ok := nativeCompositeCallExpr(prog, id, retComp, scalars, candidates, vars); ok {
			return fmt.Sprintf("\treturn %s\n", callExpr), true
		}
		exprs, ok := nativeCompositeExprs(prog, id, retComp, scalars, candidates, vars)
		if !ok {
			return "", false
		}
		return fmt.Sprintf("\treturn %s\n", strings.Join(exprs, ", ")), true
	}

	expr, ok := nativeScalarExpr(prog, id, retKind, scalars, candidates, vars)
	if !ok {
		return "", false
	}
	return fmt.Sprintf("\treturn %s\n", expr), true
}

func nativeCompositeCallExpr(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if scalars == nil || candidates == nil || wantShape == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return "", false
	}
	if prog.Instrs[id].Kind != ir.IRApp {
		return "", false
	}
	var revArgs []ir.InstrID
	spine := id
	for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
		revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
		spine = ir.InstrID(prog.Instrs[spine].Arg0)
	}
	defID, ok := scalars.varDef[spine]
	if !ok {
		return "", false
	}
	fn, okFn := candidates[defID]
	if !okFn || fn.retComp == nil || len(revArgs) != len(fn.paramDefs) {
		return "", false
	}
	if len(fn.retComp.components) != len(wantShape.components) {
		return "", false
	}
	for i := range wantShape.components {
		if fn.retComp.components[i] != wantShape.components[i] {
			return "", false
		}
	}
	argExprs := make([]string, len(revArgs))
	for k := 0; k < len(revArgs); k++ {
		argID := revArgs[len(revArgs)-1-k]
		aExpr, okA := nativeScalarExpr(prog, argID, fn.paramKinds[k], scalars, candidates, vars)
		if !okA {
			return "", false
		}
		argExprs[k] = aExpr
	}
	return fmt.Sprintf("aotFn_%d(%s)", defID, strings.Join(argExprs, ", ")), true
}

func emitNativeCompositeDecl(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, targetVars []string, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if callExpr, ok := nativeCompositeCallExpr(prog, id, wantShape, scalars, candidates, vars); ok {
		return fmt.Sprintf("\t%s := %s\n", strings.Join(targetVars, ", "), callExpr), true
	}
	if exprs, ok := nativeCompositeExprs(prog, id, wantShape, scalars, candidates, vars); ok {
		return fmt.Sprintf("\t%s := %s\n", strings.Join(targetVars, ", "), strings.Join(exprs, ", ")), true
	}
	var sb strings.Builder
	for i := range wantShape.components {
		fmt.Fprintf(&sb, "\tvar %s %s\n", targetVars[i], goTypeForCompositeComponent(wantShape, i))
	}
	assignCode, ok := emitNativeCompositeAssign(prog, id, wantShape, targetVars, scalars, candidates, vars)
	if !ok {
		return "", false
	}
	sb.WriteString(assignCode)
	return sb.String(), true
}

func emitNativeCompositeAssign(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, targetVars []string, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	return emitNativeCompositeAssignWithFB(prog, id, wantShape, targetVars, scalars, candidates, vars, &nativeFallbackCtx{})
}

func emitNativeCompositeAssignWithFB(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, targetVars []string, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, fbCtx *nativeFallbackCtx) (string, bool) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return "", false
	}
	if fbCtx != nil {
		if entry, ok := fbCtx.active[id]; ok {
			entry.used = true
			return fmt.Sprintf("\t%s = true\n\tbreak %s\n", entry.flag, entry.label), true
		}
	}
	if callExpr, ok := nativeCompositeCallExpr(prog, id, wantShape, scalars, candidates, vars); ok {
		return fmt.Sprintf("\t%s = %s\n", strings.Join(targetVars, ", "), callExpr), true
	}
	if exprs, ok := nativeCompositeExprs(prog, id, wantShape, scalars, candidates, vars); ok {
		return fmt.Sprintf("\t%s = %s\n", strings.Join(targetVars, ", "), strings.Join(exprs, ", ")), true
	}
	ins := prog.Instrs[id]
	switch ins.Kind {
	case ir.IRLet:
		if ins.Flags != 0 || ir.InstrID(ins.Arg1) == ir.NoInstr {
			return "", false
		}
		mark := vars.mark()
		var out strings.Builder
		curID := id
		for curID != ir.NoInstr && int(curID) < len(prog.Instrs) {
			if curID != id && fbCtx != nil && fbCtx.active[curID] != nil {
				break
			}
			cIns := prog.Instrs[curID]
			if cIns.Kind != ir.IRLet || cIns.Flags != 0 || ir.InstrID(cIns.Arg1) == ir.NoInstr {
				break
			}
			bindCode, ok := emitNativeLetBinding(prog, curID, ir.InstrID(cIns.Arg0), scalars, candidates, vars)
			if !ok {
				vars.unwind(mark)
				return "", false
			}
			out.WriteString(bindCode)
			curID = ir.InstrID(cIns.Arg1)
		}
		restCode, ok := emitNativeCompositeAssignWithFB(prog, curID, wantShape, targetVars, scalars, candidates, vars, fbCtx)
		vars.unwind(mark)
		if !ok {
			return "", false
		}
		out.WriteString(restCode)
		return out.String(), true

	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock && ins.Arg1 > 0 {
			children := flattenSeqBlockChildren(prog, ins)
			if len(children) == 0 {
				return "", false
			}
			mark := vars.mark()
			var out strings.Builder
			for j := 0; j < len(children)-1; j++ {
				ch := children[j]
				if int(ch) >= len(prog.Instrs) {
					vars.unwind(mark)
					return "", false
				}
				chIns := prog.Instrs[ch]
				if chIns.Kind != ir.IRLet || chIns.Flags != 0 || ir.InstrID(chIns.Arg1) != ir.NoInstr {
					vars.unwind(mark)
					return "", false
				}
				bindCode, ok := emitNativeLetBinding(prog, ch, ir.InstrID(chIns.Arg0), scalars, candidates, vars)
				if !ok {
					vars.unwind(mark)
					return "", false
				}
				out.WriteString(bindCode)
			}
			lastChild := children[len(children)-1]
			tailCode, ok := emitNativeCompositeAssignWithFB(prog, lastChild, wantShape, targetVars, scalars, candidates, vars, fbCtx)
			vars.unwind(mark)
			if !ok {
				return "", false
			}
			out.WriteString(tailCode)
			return out.String(), true
		}

	case ir.IRSwitch:
		count := uint32(ins.Data)
		auxID := ir.InstrID(ins.Aux)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			if caseTag == 0 || caseTag == 1 {
				if condExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars); ok {
					var fbEntry *nativeFallbackLabel
					if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
						fbEntry = fbCtx.register(scalars, auxID, true)
					}
					tCode, okT := emitNativeCompositeAssignWithFB(prog, target, wantShape, targetVars, scalars, candidates, vars, fbCtx)
					if fbEntry != nil {
						delete(fbCtx.active, auxID)
					}
					aCode, okA := emitNativeCompositeAssignWithFB(prog, auxID, wantShape, targetVars, scalars, candidates, vars, fbCtx)
					if okT && okA {
						cond := condExpr
						if caseTag == 0 {
							cond = fmt.Sprintf("!(%s)", condExpr)
						}
						if fbEntry != nil && fbEntry.used {
							return fmt.Sprintf("\t%s := false\n%s:\n\tswitch {\n\tcase %s:\n%s\tdefault:\n\t\t%s = true\n\t}\n\tif %s {\n%s\t}\n",
								fbEntry.flag, fbEntry.label, cond, tCode, fbEntry.flag, fbEntry.flag, aCode), true
						}
						return fmt.Sprintf("\tif %s {\n%s\t} else {\n%s\t}\n", cond, tCode, aCode), true
					}
				}
			}
		}
		if scrExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars); ok {
			var fbEntry *nativeFallbackLabel
			if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
				fbEntry = fbCtx.register(scalars, auxID, true)
			}
			var casesBuf strings.Builder
			seenTags := make(map[uint32]bool, count)
			for i := uint32(0); i < count; i++ {
				caseTag := prog.Extra[ins.Arg1+i*2]
				target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
				if seenTags[caseTag] {
					continue
				}
				seenTags[caseTag] = true
				cCode, okC := emitNativeCompositeAssignWithFB(prog, target, wantShape, targetVars, scalars, candidates, vars, fbCtx)
				if !okC {
					if fbEntry != nil {
						delete(fbCtx.active, auxID)
					}
					return "", false
				}
				fmt.Fprintf(&casesBuf, "\tcase %d:\n%s", caseTag, cCode)
			}
			if fbEntry != nil {
				delete(fbCtx.active, auxID)
			}
			var dCode string
			hasDefault := !isIgnorableSwitchBranch(prog, auxID)
			if hasDefault {
				var okD bool
				dCode, okD = emitNativeCompositeAssignWithFB(prog, auxID, wantShape, targetVars, scalars, candidates, vars, fbCtx)
				if !okD {
					return "", false
				}
			}
			var sb strings.Builder
			if fbEntry != nil && fbEntry.used && hasDefault {
				fmt.Fprintf(&sb, "\t%s := false\n%s:\n\tswitch int64(%s) {\n%s\tdefault:\n\t\t%s = true\n\t}\n\tif %s {\n%s\t}\n",
					fbEntry.flag, fbEntry.label, scrExpr, casesBuf.String(), fbEntry.flag, fbEntry.flag, dCode)
			} else {
				fmt.Fprintf(&sb, "\tswitch int64(%s) {\n%s", scrExpr, casesBuf.String())
				if hasDefault {
					fmt.Fprintf(&sb, "\tdefault:\n%s", dCode)
				}
				sb.WriteString("\t}\n")
			}
			return sb.String(), true
		}
	}
	return "", false
}

func nativeCompositeExprs(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) ([]string, bool) {
	if scalars == nil || wantShape == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return nil, false
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRVar:
		if vars == nil || vars.compVars == nil {
			return nil, false
		}
		defID, ok := scalars.varDef[id]
		if !ok || defID == ir.NoInstr {
			return nil, false
		}
		cNames, exists := vars.compVars[defID]
		defShape := scalars.compDef[defID]
		if !exists || defShape == nil || defShape.kind != wantShape.kind {
			return nil, false
		}
		if defShape.kind == compADT {
			out := make([]string, len(wantShape.components))
			out[0] = cNames[0]
			for i := 1; i < len(wantShape.components); i++ {
				pk := wantShape.components[i]
				if sIdx := defShape.adtPayloadSlot(pk); sIdx >= 1 && sIdx < len(cNames) {
					out[i] = cNames[sIdx]
				} else {
					out[i] = zeroLiteralForScalar(pk)
				}
			}
			return out, true
		}
		if len(cNames) != len(wantShape.components) {
			return nil, false
		}
		return cNames, true

	case ir.IRAlloc:
		switch ins.SubOp {
		case ir.AllocTuple:
			if wantShape.kind != compTuple || int(ins.Arg1) != len(wantShape.components) || int(ins.Arg0+ins.Arg1) > len(prog.Extra) {
				return nil, false
			}
			out := make([]string, ins.Arg1)
			for i := uint32(0); i < ins.Arg1; i++ {
				ch := ir.InstrID(prog.Extra[ins.Arg0+i])
				e, ok := nativeScalarExpr(prog, ch, wantShape.components[i], scalars, candidates, vars)
				if !ok {
					return nil, false
				}
				out[i] = e
			}
			return out, true

		case ir.AllocRecord:
			if wantShape.kind != compRecord || int(ins.Arg0+ins.Arg1) > len(prog.Extra) {
				return nil, false
			}
			fieldExprs := make(map[token.StringID]string, len(wantShape.fieldIDs))
			if ins.Flags != 0 {
				baseShape := scalars.compInstr[ins.Aux]
				if baseShape == nil || baseShape.kind != compRecord {
					return nil, false
				}
				baseExprs, ok := nativeCompositeExprs(prog, ir.InstrID(ins.Aux), baseShape, scalars, candidates, vars)
				if !ok {
					return nil, false
				}
				for idx, fID := range baseShape.fieldIDs {
					fieldExprs[fID] = baseExprs[idx]
				}
			}
			fieldKindMap := make(map[token.StringID]scalarKind, len(wantShape.fieldIDs))
			for idx, fID := range wantShape.fieldIDs {
				fieldKindMap[fID] = wantShape.components[idx]
			}
			for j := uint32(0); j+1 < ins.Arg1; j += 2 {
				fID := token.StringID(prog.Extra[ins.Arg0+j])
				valID := ir.InstrID(prog.Extra[ins.Arg0+j+1])
				fk, okK := fieldKindMap[fID]
				if !okK {
					return nil, false
				}
				e, okE := nativeScalarExpr(prog, valID, fk, scalars, candidates, vars)
				if !okE {
					return nil, false
				}
				fieldExprs[fID] = e
			}
			out := make([]string, len(wantShape.fieldIDs))
			for idx, fID := range wantShape.fieldIDs {
				e, exists := fieldExprs[fID]
				if !exists {
					return nil, false
				}
				out[idx] = e
			}
			return out, true

		case ir.AllocADT:
			if wantShape.kind != compADT {
				return nil, false
			}
			tag := token.StringID(ins.Data)
			out := make([]string, len(wantShape.components))
			out[0] = fmt.Sprintf("int64(%d)", tag)
			for i := 1; i < len(wantShape.components); i++ {
				out[i] = zeroLiteralForScalar(wantShape.components[i])
			}
			if ir.InstrID(ins.Arg0) != ir.NoInstr {
				pk := wantShape.adtTags[tag]
				slot := wantShape.adtPayloadSlot(pk)
				if slot < 1 {
					return nil, false
				}
				pExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), pk, scalars, candidates, vars)
				if !ok {
					return nil, false
				}
				out[slot] = pExpr
			}
			return out, true

		case ir.AllocList, ir.AllocArray:
			if !isNativeSliceShape(wantShape) || int(ins.Arg0+ins.Arg1) > len(prog.Extra) {
				return nil, false
			}
			if (ins.SubOp == ir.AllocList && wantShape.kind != compList) || (ins.SubOp == ir.AllocArray && wantShape.kind != compArray) {
				return nil, false
			}
			elemK := wantShape.components[0]
			elemGoTy := goTypeForScalar(elemK)
			elems := make([]string, ins.Arg1)
			for i := uint32(0); i < ins.Arg1; i++ {
				ch := ir.InstrID(prog.Extra[ins.Arg0+i])
				e, ok := nativeScalarExpr(prog, ch, elemK, scalars, candidates, vars)
				if !ok {
					return nil, false
				}
				elems[i] = e
			}
			return []string{fmt.Sprintf("[]%s{%s}", elemGoTy, strings.Join(elems, ", "))}, true
		}

	case ir.IRPrim:
		if !isNativeSliceShape(wantShape) || wantShape.kind != compList {
			return nil, false
		}
		elemK := wantShape.components[0]
		elemGoTy := goTypeForScalar(elemK)
		switch ins.SubOp {
		case ir.PrimCons:
			hExpr, okH := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), elemK, scalars, candidates, vars)
			tExpr, okT := nativeSliceExpr(prog, ir.InstrID(ins.Arg1), wantShape, scalars, candidates, vars)
			if okH && okT {
				return []string{fmt.Sprintf("append([]%s{%s}, %s...)", elemGoTy, hExpr, tExpr)}, true
			}
		case ir.PrimAppend:
			lExpr, okL := nativeSliceExpr(prog, ir.InstrID(ins.Arg0), wantShape, scalars, candidates, vars)
			rExpr, okR := nativeSliceExpr(prog, ir.InstrID(ins.Arg1), wantShape, scalars, candidates, vars)
			if okL && okR {
				return []string{fmt.Sprintf("append(append([]%s(nil), %s...), %s...)", elemGoTy, lExpr, rExpr)}, true
			}
		case ir.PrimRange:
			if elemK == scalarInt {
				sExpr, okS := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars)
				eExpr, okE := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarInt, scalars, candidates, vars)
				if okS && okE {
					return []string{fmt.Sprintf("aotRangeInt(%s, %s, %d)", sExpr, eExpr, ins.Flags)}, true
				}
			}
		}

	case ir.IRLoad:
		if ins.SubOp == ir.LoadListTail && isNativeSliceShape(wantShape) && wantShape.kind == compList {
			if srcExpr, okS := nativeSliceExpr(prog, ir.InstrID(ins.Arg0), wantShape, scalars, candidates, vars); okS {
				return []string{fmt.Sprintf("aotLoadListTail(%s)", srcExpr)}, true
			}
		}

	case ir.IRApp:
		if !isNativeSliceShape(wantShape) {
			return nil, false
		}
		elemK := wantShape.components[0]
		elemGoTy := goTypeForScalar(elemK)
		var revArgs []ir.InstrID
		spine := id
		for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
			revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
			spine = ir.InstrID(prog.Instrs[spine].Arg0)
		}
		switch mathSym := resolveMathSymbol(prog, spine, scalars); mathSym {
		case "List.tail":
			if wantShape.kind == compList && len(revArgs) == 1 {
				if srcExpr, okS := nativeSliceExpr(prog, revArgs[0], wantShape, scalars, candidates, vars); okS {
					return []string{fmt.Sprintf("aotListTail(%s)", srcExpr)}, true
				}
			}
		case "List.rev", "Array.rev":
			if len(revArgs) == 1 {
				if srcExpr, okS := nativeSliceExpr(prog, revArgs[0], wantShape, scalars, candidates, vars); okS {
					return []string{fmt.Sprintf("func() []%s { s := %s; out := make([]%s, len(s)); for i := range s { out[len(s)-1-i] = s[i] }; return out }()", elemGoTy, srcExpr, elemGoTy)}, true
				}
			}
		case "Array.append":
			if wantShape.kind == compArray && len(revArgs) == 2 {
				lExpr, okL := nativeSliceExpr(prog, revArgs[1], wantShape, scalars, candidates, vars)
				rExpr, okR := nativeSliceExpr(prog, revArgs[0], wantShape, scalars, candidates, vars)
				if okL && okR {
					return []string{fmt.Sprintf("append(append([]%s(nil), %s...), %s...)", elemGoTy, lExpr, rExpr)}, true
				}
			}
		case "Array.ofList":
			if wantShape.kind == compArray && len(revArgs) == 1 {
				listShape := &aotCompositeShape{kind: compList, components: wantShape.components}
				if srcExpr, okS := nativeSliceExpr(prog, revArgs[0], listShape, scalars, candidates, vars); okS {
					return []string{srcExpr}, true
				}
			}
		case "Array.toList":
			if wantShape.kind == compList && len(revArgs) == 1 {
				arrShape := &aotCompositeShape{kind: compArray, components: wantShape.components}
				if srcExpr, okS := nativeSliceExpr(prog, revArgs[0], arrShape, scalars, candidates, vars); okS {
					return []string{srcExpr}, true
				}
			}
		case "List.init", "Array.init":
			if len(revArgs) == 2 {
				cntExpr, okC := nativeScalarExpr(prog, revArgs[1], scalarInt, scalars, candidates, vars)
				pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[0], scalars)
				if okC && okL && len(pDefs) == 1 {
					idxVar := fmt.Sprintf("idx_%d", id)
					loopScope := vars
					var mark nativeVarScopeMark
					if loopScope == nil {
						loopScope = newNativeVarScope(2)
					} else {
						mark = loopScope.mark()
					}
					loopScope.setLocal(pDefs[0], idxVar)
					bodyExpr, okB := nativeScalarExpr(prog, bodyID, elemK, scalars, candidates, loopScope)
					if vars != nil {
						loopScope.unwind(mark)
					}
					if okB {
						return []string{fmt.Sprintf("func() []%s { n := int(%s); if n <= 0 { return nil }; out := make([]%s, n); for i := 0; i < n; i++ { %s := int64(i); _ = %s; out[i] = %s }; return out }()", elemGoTy, cntExpr, elemGoTy, idxVar, idxVar, bodyExpr)}, true
					}
				}
			}
		case "List.map", "Array.map":
			if len(revArgs) == 2 && int(revArgs[0]) < len(scalars.compInstr) && isNativeSliceShape(scalars.compInstr[revArgs[0]]) {
				inShape := scalars.compInstr[revArgs[0]]
				srcExpr, okS := nativeSliceExpr(prog, revArgs[0], inShape, scalars, candidates, vars)
				pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], scalars)
				if okS && okL && len(pDefs) == 1 {
					elemVar := fmt.Sprintf("elem_%d", id)
					loopScope := vars
					var mark nativeVarScopeMark
					if loopScope == nil {
						loopScope = newNativeVarScope(2)
					} else {
						mark = loopScope.mark()
					}
					loopScope.setLocal(pDefs[0], elemVar)
					bodyExpr, okB := nativeScalarExpr(prog, bodyID, elemK, scalars, candidates, loopScope)
					if vars != nil {
						loopScope.unwind(mark)
					}
					if okB {
						return []string{fmt.Sprintf("func() []%s { src := %s; out := make([]%s, len(src)); for i, %s := range src { out[i] = %s }; return out }()", elemGoTy, srcExpr, elemGoTy, elemVar, bodyExpr)}, true
					}
				}
			}
		case "List.filter", "Array.filter":
			if len(revArgs) == 2 {
				srcExpr, okS := nativeSliceExpr(prog, revArgs[0], wantShape, scalars, candidates, vars)
				pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], scalars)
				if okS && okL && len(pDefs) == 1 {
					elemVar := fmt.Sprintf("elem_%d", id)
					loopScope := vars
					var mark nativeVarScopeMark
					if loopScope == nil {
						loopScope = newNativeVarScope(2)
					} else {
						mark = loopScope.mark()
					}
					loopScope.setLocal(pDefs[0], elemVar)
					predExpr, okP := nativeScalarExpr(prog, bodyID, scalarBool, scalars, candidates, loopScope)
					if vars != nil {
						loopScope.unwind(mark)
					}
					if okP {
						return []string{fmt.Sprintf("func() []%s { src := %s; out := make([]%s, 0, len(src)); for _, %s := range src { if %s { out = append(out, %s) } }; return out }()", elemGoTy, srcExpr, elemGoTy, elemVar, predExpr, elemVar)}, true
					}
				}
			}
		}
	}
	return nil, false
}

func nativeSliceExpr(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if !isNativeSliceShape(wantShape) {
		return "", false
	}
	if callExpr, ok := nativeCompositeCallExpr(prog, id, wantShape, scalars, candidates, vars); ok {
		return callExpr, true
	}
	if exprs, ok := nativeCompositeExprs(prog, id, wantShape, scalars, candidates, vars); ok && len(exprs) == 1 {
		return exprs[0], true
	}
	tmpVars := []string{fmt.Sprintf("tmp_slice_%d", id)}
	declCode, ok := emitNativeCompositeDecl(prog, id, wantShape, tmpVars, scalars, candidates, vars)
	if !ok {
		return "", false
	}
	return fmt.Sprintf("func() %s {\n%s\treturn %s\n}()", goTypeForCompositeComponent(wantShape, 0), declCode, tmpVars[0]), true
}

func nativeScalarFromCompositeSlot(prog *ir.Program, srcID ir.InstrID, srcShape *aotCompositeShape, slot int, wantKind scalarKind, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if srcShape == nil || slot < 0 || slot >= len(srcShape.components) || srcShape.components[slot] != wantKind {
		return "", false
	}
	if exprs, ok := nativeCompositeExprs(prog, srcID, srcShape, scalars, candidates, vars); ok {
		return exprs[slot], true
	}
	tmpVars := make([]string, len(srcShape.components))
	for i := range srcShape.components {
		tmpVars[i] = fmt.Sprintf("tmp_%d_c%d", srcID, i)
	}
	declCode, ok := emitNativeCompositeDecl(prog, srcID, srcShape, tmpVars, scalars, candidates, vars)
	if !ok {
		return "", false
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "func() %s {\n%s", goTypeForScalar(wantKind), declCode)
	for i, tv := range tmpVars {
		if i != slot {
			fmt.Fprintf(&sb, "\t_ = %s\n", tv)
		}
	}
	fmt.Fprintf(&sb, "\treturn %s\n}()", tmpVars[slot])
	return sb.String(), true
}

func nativeScalarExpr(prog *ir.Program, id ir.InstrID, wantKind scalarKind, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if scalars == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) || scalars.instr[id] != wantKind {
		return "", false
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst:
		switch wantKind {
		case scalarInt:
			if ins.SubOp == ir.ConstInt {
				return "int64(" + strconv.FormatInt(int64(ins.Data), 10) + ")", true
			}
		case scalarFloat:
			if ins.SubOp == ir.ConstFloat {
				return "math.Float64frombits(0x" + strconv.FormatUint(ins.Data, 16) + ")", true
			}
		case scalarBool:
			if ins.SubOp == ir.ConstBool {
				if ins.Data != 0 {
					return "true", true
				}
				return "false", true
			}
		case scalarString:
			if ins.SubOp == ir.ConstString {
				return strconv.Quote(prog.Strings.String(token.StringID(ins.Data))), true
			}
		}

	case ir.IRVar:
		if wantKind == scalarFloat && resolveMathSymbol(prog, id, scalars) == "Math.pi" {
			return "float64(math.Pi)", true
		}
		defID, ok := scalars.varDef[id]
		if !ok || defID == ir.NoInstr || scalars.def[defID] != wantKind {
			return "", false
		}
		if vars != nil {
			name, exists := vars.localVars[defID]
			return name, exists
		}
		switch wantKind {
		case scalarInt:
			return fmt.Sprintf("aotLoadInt(vm, env, token.StringID(%d))", ins.Data), true
		case scalarFloat:
			return fmt.Sprintf("aotLoadFloat(vm, env, token.StringID(%d))", ins.Data), true
		case scalarBool:
			return fmt.Sprintf("aotLoadBool(vm, env, token.StringID(%d))", ins.Data), true
		case scalarString:
			return fmt.Sprintf("aotLoadString(vm, env, token.StringID(%d))", ins.Data), true
		}

	case ir.IRLoad:
		if wantKind == scalarFloat && resolveMathSymbol(prog, id, scalars) == "Math.pi" {
			return "float64(math.Pi)", true
		}
		srcID := ir.InstrID(ins.Arg0)
		if int(srcID) < len(scalars.compInstr) && scalars.compInstr[srcID] != nil {
			sh := scalars.compInstr[srcID]
			switch ins.SubOp {
			case ir.LoadTupleElem:
				if sh.kind == compTuple && int(ins.Arg1) < len(sh.components) {
					if e, ok := nativeScalarFromCompositeSlot(prog, srcID, sh, int(ins.Arg1), wantKind, scalars, candidates, vars); ok {
						return e, true
					}
				}
			case ir.LoadRecordField:
				if sh.kind == compRecord {
					wantField := token.StringID(ins.Data)
					for idx, fID := range sh.fieldIDs {
						if fID == wantField {
							if e, ok := nativeScalarFromCompositeSlot(prog, srcID, sh, idx, wantKind, scalars, candidates, vars); ok {
								return e, true
							}
							break
						}
					}
				}
			case ir.LoadADTTag:
				if sh.kind == compADT && wantKind == scalarInt {
					if e, ok := nativeScalarFromCompositeSlot(prog, srcID, sh, 0, scalarInt, scalars, candidates, vars); ok {
						return e, true
					}
				}
			case ir.LoadADTPayload:
				if sh.kind == compADT {
					slot := sh.adtPayloadSlot(wantKind)
					if slot >= 1 {
						if e, ok := nativeScalarFromCompositeSlot(prog, srcID, sh, slot, wantKind, scalars, candidates, vars); ok {
							return e, true
						}
					}
				}
			case ir.LoadListHead:
				if sh.kind == compList && isNativeSliceShape(sh) && sh.components[0] == wantKind {
					if sExpr, okS := nativeSliceExpr(prog, srcID, sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("aotLoadListHead(%s)", sExpr), true
					}
				}
			case ir.LoadListIsEmpty:
				if sh.kind == compList && isNativeSliceShape(sh) && wantKind == scalarInt {
					if sExpr, okS := nativeSliceExpr(prog, srcID, sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("func() int64 { if len(%s) == 0 { return 1 }; return 0 }()", sExpr), true
					}
				}
			}
		}
		if ins.SubOp == ir.LoadADTTag && wantKind == scalarInt && vars == nil && int(srcID) < len(prog.Instrs) && prog.Instrs[srcID].Kind == ir.IRVar {
			return fmt.Sprintf("aotLoadADTTag(vm, env, token.StringID(%d))", prog.Instrs[srcID].Data), true
		}

	case ir.IRLet:
		if vars != nil {
			if blockCode, ok := emitNativeBlock(prog, id, wantKind, nil, scalars, candidates, vars, ir.NoInstr); ok {
				return fmt.Sprintf("func() %s {\n%s}()", goTypeForScalar(wantKind), blockCode), true
			}
		}

	case ir.IRSwitch:
		count := uint32(ins.Data)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			auxID := ir.InstrID(ins.Aux)
			if caseTag == 0 || caseTag == 1 {
				if isSharedFallbackTarget(prog, scalars, auxID) {
					if vars != nil {
						if blockCode, ok := emitNativeBlock(prog, id, wantKind, nil, scalars, candidates, vars, ir.NoInstr); ok {
							return fmt.Sprintf("func() %s {\n%s}()", goTypeForScalar(wantKind), blockCode), true
						}
					}
					return "", false
				}
				condExpr, okC := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars)
				tExpr, okT := nativeScalarExpr(prog, target, wantKind, scalars, candidates, vars)
				aExpr, okA := nativeScalarExpr(prog, auxID, wantKind, scalars, candidates, vars)
				if okC && okT && okA {
					goTy := goTypeForScalar(wantKind)
					if caseTag == 1 {
						return fmt.Sprintf("func() %s { if %s { return %s }; return %s }()", goTy, condExpr, tExpr, aExpr), true
					}
					return fmt.Sprintf("func() %s { if !(%s) { return %s }; return %s }()", goTy, condExpr, tExpr, aExpr), true
				}
			}
		}
		if vars != nil {
			if blockCode, ok := emitNativeBlock(prog, id, wantKind, nil, scalars, candidates, vars, ir.NoInstr); ok {
				return fmt.Sprintf("func() %s {\n%s}()", goTypeForScalar(wantKind), blockCode), true
			}
		}

	case ir.IRApp:
		var revArgs []ir.InstrID
		spine := id
		for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
			revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
			spine = ir.InstrID(prog.Instrs[spine].Arg0)
		}
		switch mathSym := resolveMathSymbol(prog, spine, scalars); mathSym {
		case "Math.sqrt", "Math.sin", "Math.cos", "Math.floor", "Math.ceil", "Math.round":
			if wantKind == scalarFloat && len(revArgs) == 1 {
				if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarFloat, scalars, candidates, vars); ok0 {
					goFn := "math.Sqrt"
					switch mathSym {
					case "Math.sin":
						goFn = "math.Sin"
					case "Math.cos":
						goFn = "math.Cos"
					case "Math.floor":
						goFn = "math.Floor"
					case "Math.ceil":
						goFn = "math.Ceil"
					case "Math.round":
						goFn = "math.Round"
					}
					return fmt.Sprintf("%s(%s)", goFn, a0), true
				}
			}
		case "Math.abs":
			if len(revArgs) == 1 {
				if wantKind == scalarFloat {
					if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarFloat, scalars, candidates, vars); ok0 {
						return fmt.Sprintf("math.Abs(%s)", a0), true
					}
				} else if wantKind == scalarInt {
					if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarInt, scalars, candidates, vars); ok0 {
						return fmt.Sprintf("aotAbsInt(%s)", a0), true
					}
				}
			}
		case "Math.pow":
			if wantKind == scalarFloat && len(revArgs) == 2 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarFloat, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarFloat, scalars, candidates, vars)
				if ok0 && ok1 {
					return fmt.Sprintf("math.Pow(%s, %s)", a0, a1), true
				}
			}
		case "Math.min", "Math.max":
			if len(revArgs) == 2 {
				if wantKind == scalarFloat {
					a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarFloat, scalars, candidates, vars)
					a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarFloat, scalars, candidates, vars)
					if ok0 && ok1 {
						if mathSym == "Math.min" {
							return fmt.Sprintf("math.Min(%s, %s)", a0, a1), true
						}
						return fmt.Sprintf("math.Max(%s, %s)", a0, a1), true
					}
				} else if wantKind == scalarInt {
					a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarInt, scalars, candidates, vars)
					a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarInt, scalars, candidates, vars)
					if ok0 && ok1 {
						if mathSym == "Math.min" {
							return fmt.Sprintf("aotMinInt(%s, %s)", a0, a1), true
						}
						return fmt.Sprintf("aotMaxInt(%s, %s)", a0, a1), true
					}
				}
			}
		case "String.length":
			if wantKind == scalarInt && len(revArgs) == 1 {
				if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars); ok0 {
					return fmt.Sprintf("int64(utf8.RuneCountInString(%s))", a0), true
				}
			}
		case "String.trim", "String.toUpper", "String.toLower":
			if wantKind == scalarString && len(revArgs) == 1 {
				if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars); ok0 {
					goFn := "strings.TrimSpace"
					switch mathSym {
					case "String.toUpper":
						goFn = "strings.ToUpper"
					case "String.toLower":
						goFn = "strings.ToLower"
					}
					return fmt.Sprintf("%s(%s)", goFn, a0), true
				}
			}
		case "String.contains", "String.startsWith", "String.endsWith":
			if wantKind == scalarBool && len(revArgs) == 2 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarString, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars)
				if ok0 && ok1 {
					goFn := "strings.Contains"
					switch mathSym {
					case "String.startsWith":
						goFn = "strings.HasPrefix"
					case "String.endsWith":
						goFn = "strings.HasSuffix"
					}
					return fmt.Sprintf("%s(%s, %s)", goFn, a1, a0), true
				}
			}
		case "String.indexOf":
			if wantKind == scalarInt && len(revArgs) == 2 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarString, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars)
				if ok0 && ok1 {
					return fmt.Sprintf("aotIndexOf(%s, %s)", a1, a0), true
				}
			}
		case "String.replace":
			if wantKind == scalarString && len(revArgs) == 3 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[2], scalarString, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[1], scalarString, scalars, candidates, vars)
				a2, ok2 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars)
				if ok0 && ok1 && ok2 {
					return fmt.Sprintf("strings.ReplaceAll(%s, %s, %s)", a2, a0, a1), true
				}
			}
		case "String.substring":
			if wantKind == scalarString && len(revArgs) == 3 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[2], scalarInt, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[1], scalarInt, scalars, candidates, vars)
				a2, ok2 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars)
				if ok0 && ok1 && ok2 {
					return fmt.Sprintf("aotSubstring(%s, %s, %s)", a0, a1, a2), true
				}
			}
		case "Option.isSome", "Option.isNone", "Result.isOk", "Result.isError":
			if wantKind == scalarBool && len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; sh != nil && sh.kind == compADT {
					if tagExpr, okT := nativeScalarFromCompositeSlot(prog, revArgs[0], sh, 0, scalarInt, scalars, candidates, vars); okT {
						tagName := "Some"
						switch mathSym {
						case "Option.isNone":
							tagName = "None"
						case "Result.isOk":
							tagName = "Ok"
						case "Result.isError":
							tagName = "Error"
						}
						tagID := prog.Strings.InternString(tagName)
						return fmt.Sprintf("(%s == int64(%d))", tagExpr, tagID), true
					}
				}
			}
		case "Option.defaultValue", "Result.defaultValue":
			if len(revArgs) == 2 && int(revArgs[0]) < len(scalars.compInstr) {
				defArg := revArgs[1]
				adtArg := revArgs[0]
				if sh := scalars.compInstr[adtArg]; sh != nil && sh.kind == compADT {
					slot := sh.adtPayloadSlot(wantKind)
					if slot >= 1 {
						defExpr, okD := nativeScalarExpr(prog, defArg, wantKind, scalars, candidates, vars)
						if okD {
							tagName := "Some"
							if mathSym == "Result.defaultValue" {
								tagName = "Ok"
							}
							tagID := prog.Strings.InternString(tagName)
							goTy := goTypeForScalar(wantKind)
							if exprs, okE := nativeCompositeExprs(prog, adtArg, sh, scalars, candidates, vars); okE {
								return fmt.Sprintf("func() %s { if %s == int64(%d) { return %s }; return %s }()", goTy, exprs[0], tagID, exprs[slot], defExpr), true
							}
							tmpVars := make([]string, len(sh.components))
							for i := range sh.components {
								tmpVars[i] = fmt.Sprintf("tmp_%d_c%d", adtArg, i)
							}
							if declCode, okDecl := emitNativeCompositeDecl(prog, adtArg, sh, tmpVars, scalars, candidates, vars); okDecl {
								var sb strings.Builder
								fmt.Fprintf(&sb, "func() %s {\n%s", goTy, declCode)
								for i, tv := range tmpVars {
									if i != 0 && i != slot {
										fmt.Fprintf(&sb, "\t_ = %s\n", tv)
									}
								}
								fmt.Fprintf(&sb, "\tif %s == int64(%d) {\n\t\treturn %s\n\t}\n\treturn %s\n}()", tmpVars[0], tagID, tmpVars[slot], defExpr)
								return sb.String(), true
							}
						}
					}
				}
			}
		case "List.length", "Array.length":
			if wantKind == scalarInt && len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) {
					if sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("int64(len(%s))", sExpr), true
					}
				}
			}
		case "List.isEmpty":
			if wantKind == scalarBool && len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) {
					if sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("(len(%s) == 0)", sExpr), true
					}
				}
			}
		case "List.head":
			if len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) && sh.components[0] == wantKind {
					if sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("aotListHead(%s)", sExpr), true
					}
				}
			}
		case "Array.get":
			if len(revArgs) == 2 && int(revArgs[1]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[1]]; isNativeSliceShape(sh) && sh.components[0] == wantKind {
					sExpr, okS := nativeSliceExpr(prog, revArgs[1], sh, scalars, candidates, vars)
					idxExpr, okI := nativeScalarExpr(prog, revArgs[0], scalarInt, scalars, candidates, vars)
					if okS && okI {
						return fmt.Sprintf("aotArrayGet(%s, %s)", sExpr, idxExpr), true
					}
				}
			}
		case "List.sum":
			if (wantKind == scalarInt || wantKind == scalarFloat) && len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) && sh.components[0] == wantKind {
					if sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars); okS {
						goTy := goTypeForScalar(wantKind)
						return fmt.Sprintf("func() %s { var acc %s; for _, v := range %s { acc += v }; return acc }()", goTy, goTy, sExpr), true
					}
				}
			}
		case "List.fold", "Array.fold":
			if len(revArgs) == 3 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) {
					sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars)
					initExpr, okI := nativeScalarExpr(prog, revArgs[1], wantKind, scalars, candidates, vars)
					pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[2], scalars)
					if okS && okI && okL && len(pDefs) == 2 {
						accVar := fmt.Sprintf("acc_%d", id)
						elemVar := fmt.Sprintf("elem_%d", id)
						loopScope := vars
						var mark nativeVarScopeMark
						if loopScope == nil {
							loopScope = newNativeVarScope(2)
						} else {
							mark = loopScope.mark()
						}
						loopScope.setLocal(pDefs[0], accVar)
						loopScope.setLocal(pDefs[1], elemVar)
						stepExpr, okB := nativeScalarExpr(prog, bodyID, wantKind, scalars, candidates, loopScope)
						if vars != nil {
							loopScope.unwind(mark)
						}
						if okB {
							goTy := goTypeForScalar(wantKind)
							return fmt.Sprintf("func() %s { %s := %s; for _, %s := range %s { %s = %s }; return %s }()", goTy, accVar, initExpr, elemVar, sExpr, accVar, stepExpr, accVar), true
						}
					}
				}
			}
		case "List.exists", "Array.exists", "List.forall", "Array.forall":
			if wantKind == scalarBool && len(revArgs) == 2 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) {
					sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars)
					pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], scalars)
					if okS && okL && len(pDefs) == 1 {
						elemVar := fmt.Sprintf("elem_%d", id)
						loopScope := vars
						var mark nativeVarScopeMark
						if loopScope == nil {
							loopScope = newNativeVarScope(2)
						} else {
							mark = loopScope.mark()
						}
						loopScope.setLocal(pDefs[0], elemVar)
						predExpr, okP := nativeScalarExpr(prog, bodyID, scalarBool, scalars, candidates, loopScope)
						if vars != nil {
							loopScope.unwind(mark)
						}
						if okP {
							if mathSym == "List.exists" || mathSym == "Array.exists" {
								return fmt.Sprintf("func() bool { for _, %s := range %s { if %s { return true } }; return false }()", elemVar, sExpr, predExpr), true
							}
							return fmt.Sprintf("func() bool { for _, %s := range %s { if !(%s) { return false } }; return true }()", elemVar, sExpr, predExpr), true
						}
					}
				}
			}
		}
		if candidates == nil {
			return "", false
		}
		defID, ok := scalars.varDef[spine]
		if !ok {
			return "", false
		}
		fn, okFn := candidates[defID]
		if !okFn || fn.retComp != nil || fn.retKind != wantKind || len(revArgs) != len(fn.paramDefs) {
			return "", false
		}
		argExprs := make([]string, len(revArgs))
		for k := 0; k < len(revArgs); k++ {
			argID := revArgs[len(revArgs)-1-k]
			aExpr, okA := nativeScalarExpr(prog, argID, fn.paramKinds[k], scalars, candidates, vars)
			if !okA {
				return "", false
			}
			argExprs[k] = aExpr
		}
		return fmt.Sprintf("aotFn_%d(%s)", defID, strings.Join(argExprs, ", ")), true

	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock && vars != nil {
			if blockCode, ok := emitNativeBlock(prog, id, wantKind, nil, scalars, candidates, vars, ir.NoInstr); ok {
				return fmt.Sprintf("func() %s {\n%s}()", goTypeForScalar(wantKind), blockCode), true
			}
			return "", false
		}
		switch wantKind {
		case scalarInt:
			switch ins.SubOp {
			case ir.PrimNeg:
				if op, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars); ok {
					return fmt.Sprintf("(-%s)", op), true
				}
			case ir.PrimAdd, ir.PrimSub, ir.PrimMul:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarInt || scalars.instr[ins.Arg1] != scalarInt {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarInt, scalars, candidates, vars)
				if okL && okR {
					op := "+"
					if ins.SubOp == ir.PrimSub {
						op = "-"
					} else if ins.SubOp == ir.PrimMul {
						op = "*"
					}
					return fmt.Sprintf("(%s %s %s)", lhs, op, rhs), true
				}
			case ir.PrimDiv, ir.PrimMod:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarInt || scalars.instr[ins.Arg1] != scalarInt {
					return "", false
				}
				if int(ins.Arg1) < len(prog.Instrs) {
					rIns := prog.Instrs[ins.Arg1]
					if rIns.Kind == ir.IRConst && rIns.SubOp == ir.ConstInt && int64(rIns.Data) != 0 {
						if lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars); okL {
							op := "/"
							if ins.SubOp == ir.PrimMod {
								op = "%"
							}
							return fmt.Sprintf("(%s %s int64(%d))", lhs, op, int64(rIns.Data)), true
						}
					}
				}
				if vars != nil {
					lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars)
					rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarInt, scalars, candidates, vars)
					if okL && okR {
						if ins.SubOp == ir.PrimMod {
							return fmt.Sprintf("aotModInt(%s, %s)", lhs, rhs), true
						}
						return fmt.Sprintf("aotDivInt(%s, %s)", lhs, rhs), true
					}
				}
			}

		case scalarFloat:
			switch ins.SubOp {
			case ir.PrimNeg:
				if op, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarFloat, scalars, candidates, vars); ok {
					return fmt.Sprintf("(-%s)", op), true
				}
			case ir.PrimAdd, ir.PrimSub, ir.PrimMul:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarFloat || scalars.instr[ins.Arg1] != scalarFloat {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarFloat, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarFloat, scalars, candidates, vars)
				if okL && okR {
					op := "+"
					if ins.SubOp == ir.PrimSub {
						op = "-"
					} else if ins.SubOp == ir.PrimMul {
						op = "*"
					}
					return fmt.Sprintf("(%s %s %s)", lhs, op, rhs), true
				}
			case ir.PrimDiv:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarFloat || scalars.instr[ins.Arg1] != scalarFloat {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarFloat, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarFloat, scalars, candidates, vars)
				if okL && okR {
					return fmt.Sprintf("aotDivFloat(%s, %s)", lhs, rhs), true
				}
			}

		case scalarBool:
			switch ins.SubOp {
			case ir.PrimNot:
				if op, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars); ok {
					return fmt.Sprintf("(!%s)", op), true
				}
			case ir.PrimAnd, ir.PrimOr:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarBool || scalars.instr[ins.Arg1] != scalarBool {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarBool, scalars, candidates, vars)
				if okL && okR {
					op := "&&"
					if ins.SubOp == ir.PrimOr {
						op = "||"
					}
					return fmt.Sprintf("(%s %s %s)", lhs, op, rhs), true
				}
			case ir.PrimEq, ir.PrimNeq, ir.PrimLt, ir.PrimLe, ir.PrimGt, ir.PrimGe:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) {
					return "", false
				}
				argKind := scalars.instr[ins.Arg0]
				if argKind != scalars.instr[ins.Arg1] {
					return "", false
				}
				if argKind == scalarBool && ins.SubOp != ir.PrimEq && ins.SubOp != ir.PrimNeq {
					return "", false
				}
				if !isNativeScalarKind(argKind) {
					return "", false
				}
				cmpOp := primCmpOpString(ins.SubOp)
				if lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), argKind, scalars, candidates, vars); okL {
					if rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), argKind, scalars, candidates, vars); okR {
						return fmt.Sprintf("(%s %s %s)", lhs, cmpOp, rhs), true
					}
				}
			}

		case scalarString:
			if ins.SubOp == ir.PrimAdd {
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarString || scalars.instr[ins.Arg1] != scalarString {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarString, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarString, scalars, candidates, vars)
				if okL && okR {
					return fmt.Sprintf("(%s + %s)", lhs, rhs), true
				}
			}
			if ins.SubOp == ir.PrimSprintf {
				if expr, ok := nativeSprintfExpr(prog, ins, scalars, candidates, vars); ok {
					return expr, true
				}
			}
		}
	}
	return "", false
}

// aotGoSprintfVerb maps an FML interpolation format specifier + known scalar kind
// to a direct Go fmt.Sprintf verb and argument expression.
func aotGoSprintfVerb(spec string, kind scalarKind, expr string) (verb string, arg string, ok bool) {
	spec = strings.TrimSpace(spec)
	if spec == "" {
		switch kind {
		case scalarString:
			return "%s", expr, true
		case scalarInt:
			return "%d", expr, true
		case scalarFloat:
			return "%g", expr, true
		case scalarBool:
			return "%t", expr, true
		}
		return "", "", false
	}
	// Fixed decimal format: `0.0`, `0.00`, ...
	if strings.HasPrefix(spec, "0.") && len(spec) >= 3 {
		allZeros := true
		for i := 2; i < len(spec); i++ {
			if spec[i] != '0' {
				allZeros = false
				break
			}
		}
		if allZeros && (kind == scalarFloat || kind == scalarInt) {
			prec := len(spec) - 2
			if kind == scalarInt {
				return fmt.Sprintf("%%.%df", prec), fmt.Sprintf("float64(%s)", expr), true
			}
			return fmt.Sprintf("%%.%df", prec), expr, true
		}
	}
	// Zero-padded integer format: `0000`
	if spec[0] == '0' && kind == scalarInt {
		allZeros := true
		for i := 0; i < len(spec); i++ {
			if spec[i] != '0' {
				allZeros = false
				break
			}
		}
		if allZeros {
			return fmt.Sprintf("%%0%dd", len(spec)), expr, true
		}
	}
	// Precision float `.2f`
	if len(spec) >= 3 && spec[0] == '.' && (spec[len(spec)-1] == 'f' || spec[len(spec)-1] == 'F') && (kind == scalarFloat || kind == scalarInt) {
		if prec, err := strconv.Atoi(spec[1 : len(spec)-1]); err == nil {
			if kind == scalarInt {
				return fmt.Sprintf("%%.%df", prec), fmt.Sprintf("float64(%s)", expr), true
			}
			return fmt.Sprintf("%%.%df", prec), expr, true
		}
	}
	// Standard single-letter specifiers
	lead := spec[0]
	prec := 2
	hasPrec := false
	if len(spec) > 1 {
		p, err := strconv.Atoi(spec[1:])
		if err != nil {
			return "", "", false
		}
		prec = p
		hasPrec = true
	}
	switch lead {
	case 'f', 'F', 'n', 'N':
		if kind == scalarFloat || kind == scalarInt {
			if kind == scalarInt {
				return fmt.Sprintf("%%.%df", prec), fmt.Sprintf("float64(%s)", expr), true
			}
			return fmt.Sprintf("%%.%df", prec), expr, true
		}
	case 'p', 'P':
		if kind == scalarFloat || kind == scalarInt {
			if kind == scalarInt {
				return fmt.Sprintf("%%.%df%%%%", prec), fmt.Sprintf("(float64(%s) * 100.0)", expr), true
			}
			return fmt.Sprintf("%%.%df%%%%", prec), fmt.Sprintf("(%s * 100.0)", expr), true
		}
	case 'd', 'D':
		if kind == scalarInt {
			if hasPrec {
				return fmt.Sprintf("%%0%dd", prec), expr, true
			}
			return "%d", expr, true
		}
	case 'x':
		if kind == scalarInt {
			if hasPrec {
				return fmt.Sprintf("%%0%dx", prec), expr, true
			}
			return "%x", expr, true
		}
	case 'X':
		if kind == scalarInt {
			if hasPrec {
				return fmt.Sprintf("%%0%dX", prec), expr, true
			}
			return "%X", expr, true
		}
	}
	return "", "", false
}

func nativeSprintfExpr(prog *ir.Program, ins ir.IRInstr, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	var fmtBuf strings.Builder
	var args []string
	for i := uint32(0); i+1 < ins.Arg1; i += 2 {
		valID := ir.InstrID(prog.Extra[ins.Arg0+i])
		specID := token.StringID(prog.Extra[ins.Arg0+i+1])
		spec := ""
		if specID != token.NoString {
			spec = prog.Strings.String(specID)
		}
		if spec == "" && int(valID) < len(prog.Instrs) {
			vIns := prog.Instrs[valID]
			if vIns.Kind == ir.IRConst && vIns.SubOp == ir.ConstString {
				lit := prog.Strings.String(token.StringID(vIns.Data))
				fmtBuf.WriteString(strings.ReplaceAll(lit, "%", "%%"))
				continue
			}
		}
		var matched bool
		for _, k := range []scalarKind{scalarString, scalarInt, scalarFloat, scalarBool} {
			if expr, ok := nativeScalarExpr(prog, valID, k, scalars, candidates, vars); ok {
				if verb, arg, okV := aotGoSprintfVerb(spec, k, expr); okV {
					fmtBuf.WriteString(verb)
					args = append(args, arg)
					matched = true
					break
				}
			}
		}
		if !matched {
			return "", false
		}
	}
	if len(args) == 0 {
		return strconv.Quote(strings.ReplaceAll(fmtBuf.String(), "%%", "%")), true
	}
	return fmt.Sprintf("fmt.Sprintf(%q, %s)", fmtBuf.String(), strings.Join(args, ", ")), true
}

func isIgnorableSwitchBranch(prog *ir.Program, id ir.InstrID) bool {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return true
	}
	ins := prog.Instrs[id]
	if ins.Kind == ir.IRConst && ins.SubOp == ir.ConstUnit {
		return true
	}
	if ins.Kind == ir.IRPrim && ins.SubOp == ir.PrimRaise {
		return true
	}
	return false
}

type lexScopeUndo struct {
	sym       token.StringID
	prevPlus1 uint32
}

type lexDefResolver struct {
	prog          *ir.Program
	info          *aotScalarInfo
	scopePlus1    []uint32
	scopeOverflow map[token.StringID]uint32
	trail         []lexScopeUndo
	defOwnerCode  []uint32 // 0 = unset, 1 = ir.NoInstr, id+2 = InstrID(id)
	visited       []bool
}

func (r *lexDefResolver) lookup(sym token.StringID) (ir.InstrID, bool) {
	if sym == token.NoString {
		return ir.NoInstr, false
	}
	if int(sym) < len(r.scopePlus1) {
		v := r.scopePlus1[sym]
		if v == 0 {
			return ir.NoInstr, false
		}
		return ir.InstrID(v - 1), true
	}
	if r.scopeOverflow == nil {
		return ir.NoInstr, false
	}
	v := r.scopeOverflow[sym]
	if v == 0 {
		return ir.NoInstr, false
	}
	return ir.InstrID(v - 1), true
}

func (r *lexDefResolver) push(sym token.StringID, defID ir.InstrID) {
	if sym == token.NoString {
		return
	}
	var prev uint32
	if int(sym) < len(r.scopePlus1) {
		prev = r.scopePlus1[sym]
		r.scopePlus1[sym] = uint32(defID) + 1
	} else {
		if r.scopeOverflow == nil {
			r.scopeOverflow = make(map[token.StringID]uint32)
		}
		prev = r.scopeOverflow[sym]
		r.scopeOverflow[sym] = uint32(defID) + 1
	}
	r.trail = append(r.trail, lexScopeUndo{sym: sym, prevPlus1: prev})
}

func (r *lexDefResolver) unwind(mark int) {
	for i := len(r.trail) - 1; i >= mark; i-- {
		u := r.trail[i]
		if int(u.sym) < len(r.scopePlus1) {
			r.scopePlus1[u.sym] = u.prevPlus1
		} else if r.scopeOverflow != nil {
			if u.prevPlus1 == 0 {
				delete(r.scopeOverflow, u.sym)
			} else {
				r.scopeOverflow[u.sym] = u.prevPlus1
			}
		}
	}
	r.trail = r.trail[:mark]
}

func encodeOwnerFn(fn ir.InstrID) uint32 {
	if fn == ir.NoInstr {
		return 1
	}
	return uint32(fn) + 2
}

func (r *lexDefResolver) setOwner(defID, enclosingFn ir.InstrID) {
	if int(defID) < len(r.defOwnerCode) {
		r.defOwnerCode[defID] = encodeOwnerFn(enclosingFn)
	}
}

func (r *lexDefResolver) checkCaptured(defID, enclosingFn ir.InstrID) {
	if int(defID) < len(r.defOwnerCode) {
		code := r.defOwnerCode[defID]
		if code != 0 && code != encodeOwnerFn(enclosingFn) {
			r.info.capturedDefs[defID] = true
		}
	}
}

func resolveLexicalDefs(prog *ir.Program, info *aotScalarInfo) {
	if prog == nil || prog.Root == ir.NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return
	}
	symCap := 0
	if prog.Strings != nil {
		symCap = prog.Strings.Len() + 1
	}
	r := lexDefResolver{
		prog:         prog,
		info:         info,
		scopePlus1:   make([]uint32, symCap),
		trail:        make([]lexScopeUndo, 0, 64),
		defOwnerCode: make([]uint32, len(prog.Instrs)),
		visited:      make([]bool, len(prog.Instrs)),
	}
	r.walk(prog.Root, ir.NoInstr)
}

func (r *lexDefResolver) walk(id ir.InstrID, enclosingFn ir.InstrID) {
	if id == ir.NoInstr || int(id) >= len(r.prog.Instrs) || r.visited[id] {
		return
	}
	r.visited[id] = true
	ins := r.prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst:
		return
	case ir.IRVar:
		sym := token.StringID(ins.Data)
		if defID, ok := r.lookup(sym); ok {
			r.info.varDef[id] = defID
			r.checkCaptured(defID, enclosingFn)
		}
	case ir.IRLet:
		sym := token.StringID(ins.Data)
		r.setOwner(id, enclosingFn)
		if ins.Flags&ir.IRFlagRec != 0 && sym != token.NoString {
			rhsMark := len(r.trail)
			r.push(sym, id)
			r.walk(ir.InstrID(ins.Arg0), enclosingFn)
			r.unwind(rhsMark)
		} else {
			r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		}
		if ir.InstrID(ins.Arg1) != ir.NoInstr {
			bodyMark := len(r.trail)
			if sym != token.NoString {
				r.push(sym, id)
			}
			r.walk(ir.InstrID(ins.Arg1), enclosingFn)
			r.unwind(bodyMark)
		}
	case ir.IRFn:
		r.setOwner(id, id)
		mark := len(r.trail)
		if param := token.StringID(ins.Data); param != token.NoString {
			r.push(param, id)
		}
		r.walk(ir.InstrID(ins.Arg0), id)
		r.unwind(mark)
	case ir.IRApp:
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		r.walk(ir.InstrID(ins.Arg1), enclosingFn)
	case ir.IRSwitch:
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			target := ir.InstrID(r.prog.Extra[ins.Arg1+i*2+1])
			r.walk(target, enclosingFn)
		}
		r.walk(ir.InstrID(ins.Aux), enclosingFn)
	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock {
			mark := len(r.trail)
			children := flattenSeqBlockChildren(r.prog, ins)
			for _, ch := range children {
				if int(ch) < len(r.prog.Instrs) {
					chIns := r.prog.Instrs[ch]
					if chIns.Kind == ir.IRLet && chIns.Flags&ir.IRFlagRec != 0 && chIns.Data != 0 {
						r.setOwner(ch, enclosingFn)
						r.push(token.StringID(chIns.Data), ch)
					}
				}
			}
			for _, ch := range children {
				r.walk(ch, enclosingFn)
				if int(ch) < len(r.prog.Instrs) {
					chIns := r.prog.Instrs[ch]
					if chIns.Kind == ir.IRLet && ir.InstrID(chIns.Arg1) == ir.NoInstr && chIns.Data != 0 {
						r.setOwner(ch, enclosingFn)
						r.push(token.StringID(chIns.Data), ch)
					}
				}
			}
			r.unwind(mark)
			return
		}
		if ins.SubOp == ir.PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				ch := ir.InstrID(r.prog.Extra[ins.Arg0+i])
				r.walk(ch, enclosingFn)
			}
			return
		}
		if ins.SubOp == ir.PrimForIn || ins.SubOp == ir.PrimForTo || ins.SubOp == ir.PrimTryWith {
			r.walk(ir.InstrID(ins.Arg0), enclosingFn)
			r.setOwner(id, enclosingFn)
			mark := len(r.trail)
			if sym := token.StringID(ins.Data); sym != token.NoString {
				r.push(sym, id)
			}
			r.walk(ir.InstrID(ins.Arg1), enclosingFn)
			r.unwind(mark)
			return
		}
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		r.walk(ir.InstrID(ins.Arg1), enclosingFn)
	case ir.IRAlloc:
		if ins.SubOp == ir.AllocADT {
			r.walk(ir.InstrID(ins.Arg0), enclosingFn)
			return
		}
		if ins.SubOp == ir.AllocRecord {
			if ins.Flags != 0 {
				r.walk(ir.InstrID(ins.Aux), enclosingFn)
			}
			for i := uint32(0); i < ins.Arg1; i += 2 {
				valID := ir.InstrID(r.prog.Extra[ins.Arg0+i+1])
				r.walk(valID, enclosingFn)
			}
			return
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(r.prog.Extra[ins.Arg0+i])
			r.walk(ch, enclosingFn)
		}
	case ir.IRLoad:
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		if ins.SubOp == ir.LoadADTPayload && ins.Arg1 != 0 && ir.InstrID(ins.Arg1) != ir.NoInstr {
			r.walk(ir.InstrID(ins.Arg1), enclosingFn)
		}
	case ir.IRStore:
		if ins.SubOp == ir.StoreVar {
			if defID, ok := r.lookup(token.StringID(ins.Data)); ok {
				r.info.storeDef[id] = defID
				r.checkCaptured(defID, enclosingFn)
			}
			r.walk(ir.InstrID(ins.Arg1), enclosingFn)
			return
		}
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		r.walk(ir.InstrID(ins.Arg1), enclosingFn)
		if ins.SubOp == ir.StoreArrayElem {
			r.walk(ir.InstrID(ins.Aux), enclosingFn)
		}
	}
}

func unboxedIntExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil {
		return "", false
	}
	return nativeScalarExpr(prog, id, scalarInt, scalars, scalars.nativeFns, nil)
}

func unboxedFloatExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil {
		return "", false
	}
	return nativeScalarExpr(prog, id, scalarFloat, scalars, scalars.nativeFns, nil)
}

func unboxedBoolExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil {
		return "", false
	}
	return nativeScalarExpr(prog, id, scalarBool, scalars, scalars.nativeFns, nil)
}

func unboxedStringExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil {
		return "", false
	}
	return nativeScalarExpr(prog, id, scalarString, scalars, scalars.nativeFns, nil)
}

func primCmpOpString(subOp uint16) string {
	switch subOp {
	case ir.PrimEq:
		return "=="
	case ir.PrimNeq:
		return "!="
	case ir.PrimLt:
		return "<"
	case ir.PrimLe:
		return "<="
	case ir.PrimGt:
		return ">"
	case ir.PrimGe:
		return ">="
	default:
		return "=="
	}
}

func unboxedCompositeCallValueExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if scalars == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) || prog.Instrs[id].Kind != ir.IRApp {
		return "", false
	}
	sh := scalars.compInstr[id]
	if sh == nil {
		return "", false
	}
	callExpr, ok := nativeCompositeCallExpr(prog, id, sh, scalars, scalars.nativeFns, nil)
	if !ok {
		return "", false
	}
	tmpVars := make([]string, len(sh.components))
	for i := range sh.components {
		tmpVars[i] = fmt.Sprintf("c_%d", i)
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "func() runtime.Value {\n\t%s := %s\n", strings.Join(tmpVars, ", "), callExpr)
	switch sh.kind {
	case compTuple:
		boxed := make([]string, len(sh.components))
		for i, ck := range sh.components {
			boxed[i] = boxScalarExpr(ck, tmpVars[i])
		}
		fmt.Fprintf(&sb, "\treturn runtime.TupleVal{Elems: []runtime.Value{%s}}\n}()", strings.Join(boxed, ", "))
		return sb.String(), true

	case compRecord:
		immutable := true
		if scalars != nil && len(scalars.mutatedFields) > 0 {
			for _, fID := range sh.fieldIDs {
				if scalars.mutatedFields[fID] {
					immutable = false
					break
				}
			}
		}
		fmt.Fprintf(&sb, "\trec := runtime.NewRecordVal(%d, %v)\n", len(sh.fieldIDs), immutable)
		for i, fID := range sh.fieldIDs {
			fName := prog.Strings.String(fID)
			bExpr := boxScalarExpr(sh.components[i], tmpVars[i])
			fmt.Fprintf(&sb, "\trec.Fields = append(rec.Fields, runtime.RecordField{ID: token.StringID(%d), Name: %q, Val: %s})\n", fID, fName, bExpr)
		}
		sb.WriteString("\treturn rec\n}()")
		return sb.String(), true

	case compADT:
		for i := 1; i < len(tmpVars); i++ {
			fmt.Fprintf(&sb, "\t_ = %s\n", tmpVars[i])
		}
		fmt.Fprintf(&sb, "\tswitch token.StringID(%s) {\n", tmpVars[0])
		var tags []int
		for t := range sh.adtTags {
			tags = append(tags, int(t))
		}
		sort.Ints(tags)
		for _, rawTag := range tags {
			tag := token.StringID(rawTag)
			tagName := prog.Strings.String(tag)
			pk := sh.adtTags[tag]
			fmt.Fprintf(&sb, "\tcase token.StringID(%d):\n", tag)
			if isNativeScalarKind(pk) {
				slot := sh.adtPayloadSlot(pk)
				fmt.Fprintf(&sb, "\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q, Payload: %s}\n", tag, tagName, boxScalarExpr(pk, tmpVars[slot]))
			} else {
				fmt.Fprintf(&sb, "\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q}\n", tag, tagName)
			}
		}
		sb.WriteString("\tdefault:\n\t\treturn runtime.Unit\n\t}\n}()")
		return sb.String(), true

	case compList:
		if !isNativeSliceShape(sh) {
			return "", false
		}
		elemK := sh.components[0]
		fmt.Fprintf(&sb, "\telems := make([]runtime.Value, len(%s))\n", tmpVars[0])
		fmt.Fprintf(&sb, "\tfor i, v := range %s {\n\t\telems[i] = %s\n\t}\n", tmpVars[0], boxScalarExpr(elemK, "v"))
		sb.WriteString("\treturn runtime.SliceToList(elems)\n}()")
		return sb.String(), true

	case compArray:
		if !isNativeSliceShape(sh) {
			return "", false
		}
		elemK := sh.components[0]
		fmt.Fprintf(&sb, "\telems := make([]runtime.Value, len(%s))\n", tmpVars[0])
		fmt.Fprintf(&sb, "\tfor i, v := range %s {\n\t\telems[i] = %s\n\t}\n", tmpVars[0], boxScalarExpr(elemK, "v"))
		sb.WriteString("\treturn &runtime.ArrayVal{Elems: elems}\n}()")
		return sb.String(), true
	}
	return "", false
}

func unboxedValueExpr(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) (string, bool) {
	if iExpr, ok := unboxedIntExpr(prog, id, scalars); ok {
		return "runtime.IntVal{V: " + iExpr + "}", true
	}
	if fExpr, ok := unboxedFloatExpr(prog, id, scalars); ok {
		return "runtime.FloatVal{V: " + fExpr + "}", true
	}
	if bExpr, ok := unboxedBoolExpr(prog, id, scalars); ok {
		return "runtime.BoolVal{V: " + bExpr + "}", true
	}
	if sExpr, ok := unboxedStringExpr(prog, id, scalars); ok {
		return "runtime.StringVal{V: " + sExpr + "}", true
	}
	if cExpr, ok := unboxedCompositeCallValueExpr(prog, id, scalars); ok {
		return cExpr, true
	}
	return "", false
}

type aotCaseEmitter struct {
	prog    *ir.Program
	emitted []bool
	inQueue []bool
	queue   []ir.InstrID
}

func writeBufInt(buf *bytes.Buffer, v int64) {
	var tmp [24]byte
	buf.Write(strconv.AppendInt(tmp[:0], v, 10))
}

func writeBufUint(buf *bytes.Buffer, v uint64) {
	var tmp [24]byte
	buf.Write(strconv.AppendUint(tmp[:0], v, 10))
}

func writeBufHex(buf *bytes.Buffer, v uint64) {
	var tmp [24]byte
	buf.Write(strconv.AppendUint(tmp[:0], v, 16))
}

func emitCompiledCasesDemandDriven(out *bytes.Buffer, prog *ir.Program, selfTailCalls map[ir.InstrID]*selfTailCallInfo, scalars *aotScalarInfo) {
	if prog == nil || prog.Root == ir.NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return
	}
	n := len(prog.Instrs)
	flags := make([]bool, n*2)
	em := &aotCaseEmitter{
		prog:    prog,
		emitted: flags[:n],
		inQueue: flags[n:],
		queue:   make([]ir.InstrID, 0, 64),
	}
	em.need(prog.Root)
	for head := 0; head < len(em.queue); head++ {
		id := em.queue[head]
		em.inQueue[id] = false
		em.emitted[id] = true
		emitCompiledCase(out, prog, id, prog.Instrs[id], selfTailCalls, scalars, em)
	}
}

func (em *aotCaseEmitter) need(id ir.InstrID) {
	if em == nil || id == ir.NoInstr || int(id) >= len(em.prog.Instrs) {
		return
	}
	if em.emitted[id] || em.inQueue[id] {
		return
	}
	em.inQueue[id] = true
	em.queue = append(em.queue, id)
}

func emitCompiledCase(buf *bytes.Buffer, prog *ir.Program, id ir.InstrID, ins ir.IRInstr, selfTailCalls map[ir.InstrID]*selfTailCallInfo, scalars *aotScalarInfo, em *aotCaseEmitter) {
	buf.WriteString("\t\tcase ")
	writeBufUint(buf, uint64(id))
	buf.WriteString(":\n")
	switch ins.Kind {
	case ir.IRConst:
		switch ins.SubOp {
		case ir.ConstUnit:
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		case ir.ConstBool:
			if ins.Data != 0 {
				buf.WriteString("\t\t\treturn runtime.BoolVal{V: true}, nil\n")
			} else {
				buf.WriteString("\t\t\treturn runtime.BoolVal{V: false}, nil\n")
			}
		case ir.ConstInt:
			buf.WriteString("\t\t\treturn runtime.IntVal{V: ")
			writeBufInt(buf, int64(ins.Data))
			buf.WriteString("}, nil\n")
		case ir.ConstFloat:
			buf.WriteString("\t\t\treturn runtime.FloatVal{V: math.Float64frombits(0x")
			writeBufHex(buf, ins.Data)
			buf.WriteString(")}, nil\n")
		case ir.ConstString:
			s := prog.Strings.String(token.StringID(ins.Data))
			buf.WriteString("\t\t\treturn runtime.StringVal{V: ")
			buf.WriteString(strconv.Quote(s))
			buf.WriteString("}, nil\n")
		default:
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		}

	case ir.IRVar:
		symName := prog.Strings.String(token.StringID(ins.Data))
		buf.WriteString("\t\t\tif v, ok := env.Get(token.StringID(")
		writeBufUint(buf, ins.Data)
		buf.WriteString(")); ok {\n\t\t\t\treturn runtime.DerefCell(v), nil\n\t\t\t}\n\t\t\tif v, ok := vm.Globals[token.StringID(")
		writeBufUint(buf, ins.Data)
		buf.WriteString(")]; ok {\n\t\t\t\treturn runtime.DerefCell(v), nil\n\t\t\t}\n\t\t\treturn nil, fmt.Errorf(\"unbound identifier %q\", ")
		buf.WriteString(strconv.Quote(symName))
		buf.WriteString(")\n")

	case ir.IRLet:
		sym := token.StringID(ins.Data)
		hasBody := ir.InstrID(ins.Arg1) != ir.NoInstr
		scopedBody := hasBody && !ir.LetExportsBinding(prog, ins)
		if ins.Flags&(ir.IRFlagRec|ir.IRFlagDispose) == 0 {
			if uVal, ok := unboxedValueExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
				buf.WriteString("\t\t\tval := runtime.Value(")
				buf.WriteString(uVal)
				buf.WriteString(")\n")
				if scopedBody {
					buf.WriteString("\t\t\tenv = env.Clone()\n")
				}
				if ins.Flags&ir.IRFlagMutable != 0 {
					buf.WriteString("\t\t\tval = &runtime.RefCell{Val: val}\n")
				}
				if sym != token.NoString {
					buf.WriteString("\t\t\tenv.Bind(token.StringID(")
					writeBufUint(buf, uint64(sym))
					buf.WriteString("), val)\n")
				}
				if hasBody {
					em.need(ir.InstrID(ins.Arg1))
					buf.WriteString("\t\t\tid = ")
					writeBufUint(buf, uint64(ins.Arg1))
					buf.WriteString("\n\t\t\tcontinue tcoLoop\n")
				} else {
					buf.WriteString("\t\t\treturn runtime.DerefCell(val), nil\n")
				}
				return
			}
		}
		em.need(ir.InstrID(ins.Arg0))
		buf.WriteString("\t\t\tval, err := evalAOTInner(vm, ")
		writeBufUint(buf, uint64(ins.Arg0))
		buf.WriteString(", env)\n\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		if scopedBody {
			buf.WriteString("\t\t\tenv = env.Clone()\n")
		}
		if ins.Flags&ir.IRFlagRec != 0 {
			buf.WriteString("\t\t\tif clos, ok := val.(*runtime.ClosureVal); ok {\n")
			fmt.Fprintf(buf, "\t\t\t\tclos.SelfSym = token.StringID(%d)\n", sym)
			fmt.Fprintf(buf, "\t\t\t\tenv.WireMutualRec(token.StringID(%d), clos)\n", sym)
			buf.WriteString("\t\t\t}\n")
		}
		if ins.Flags&ir.IRFlagMutable != 0 {
			buf.WriteString("\t\t\tval = &runtime.RefCell{Val: runtime.DerefCell(val)}\n")
		}
		if sym != token.NoString {
			fmt.Fprintf(buf, "\t\t\tenv.Bind(token.StringID(%d), val)\n", sym)
		}
		if hasBody {
			em.need(ir.InstrID(ins.Arg1))
			if ins.Flags&ir.IRFlagDispose != 0 {
				fmt.Fprintf(buf, "\t\t\tres, err := evalAOT(vm, %d, env)\n", ins.Arg1)
				buf.WriteString("\t\t\truntime.DisposeValue(val)\n")
				buf.WriteString("\t\t\treturn res, err\n")
			} else {
				fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ins.Arg1)
			}
		} else {
			buf.WriteString("\t\t\treturn runtime.DerefCell(val), nil\n")
		}

	case ir.IRFn:
		param := token.StringID(ins.Data)
		body := ir.InstrID(ins.Arg0)
		em.need(body)
		closed := ins.Flags&ir.IRFlagClosed != 0
		if ins.Aux > 0 {
			buf.WriteString("\t\t\tenv.Escaped = true\n")
			fmt.Fprintf(buf, "\t\t\tcaptured := make([]runtime.EnvBinding, 0, %d)\n", ins.Aux)
			for i := uint32(0); i < ins.Aux; i++ {
				capSym := token.StringID(prog.Extra[ins.Arg1+i])
				fmt.Fprintf(buf, "\t\t\tif v, ok := env.Get(token.StringID(%d)); ok {\n", capSym)
				fmt.Fprintf(buf, "\t\t\t\tcaptured = append(captured, runtime.EnvBinding{Sym: token.StringID(%d), Val: v})\n", capSym)
				fmt.Fprintf(buf, "\t\t\t} else if v, ok := vm.Globals[token.StringID(%d)]; ok {\n", capSym)
				fmt.Fprintf(buf, "\t\t\t\tcaptured = append(captured, runtime.EnvBinding{Sym: token.StringID(%d), Val: v})\n", capSym)
				buf.WriteString("\t\t\t} else {\n")
				fmt.Fprintf(buf, "\t\t\t\tcaptured = append(captured, runtime.EnvBinding{Sym: token.StringID(%d), Val: nil})\n", capSym)
				buf.WriteString("\t\t\t}\n")
			}
			fmt.Fprintf(buf, "\t\t\treturn &runtime.ClosureVal{Param: token.StringID(%d), Body: %d, Captures: captured, Closed: %v}, nil\n", param, body, closed)
		} else if closed {
			fmt.Fprintf(buf, "\t\t\treturn &runtime.ClosureVal{Param: token.StringID(%d), Body: %d, Closed: true}, nil\n", param, body)
		} else {
			buf.WriteString("\t\t\tenv.Escaped = true\n")
			buf.WriteString("\t\t\tcaptured := env.SnapshotAll()\n")
			fmt.Fprintf(buf, "\t\t\treturn &runtime.ClosureVal{Param: token.StringID(%d), Body: %d, Captures: captured}, nil\n", param, body)
		}

	case ir.IRApp:
		if tc, ok := selfTailCalls[id]; ok {
			buf.WriteString("\t\t\t// Direct self-recursive tail-call loop lowering\n")
			for i, argID := range tc.argIDs {
				if uVal, ok := unboxedValueExpr(prog, argID, scalars); ok {
					fmt.Fprintf(buf, "\t\t\targVal_%d := runtime.Value(%s)\n", i, uVal)
					continue
				}
				if int(argID) < len(prog.Instrs) {
					aIns := prog.Instrs[argID]
					if aIns.Kind == ir.IRPrim && (aIns.SubOp == ir.PrimDiv || aIns.SubOp == ir.PrimMod) {
						if lhs, okL := unboxedIntExpr(prog, ir.InstrID(aIns.Arg0), scalars); okL {
							if rhs, okR := unboxedIntExpr(prog, ir.InstrID(aIns.Arg1), scalars); okR {
								op := "/"
								errMsg := "division by zero"
								if aIns.SubOp == ir.PrimMod {
									op = "%"
									errMsg = "modulo by zero"
								}
								fmt.Fprintf(buf, "\t\t\trhsInt_%d := %s\n", i, rhs)
								fmt.Fprintf(buf, "\t\t\tif rhsInt_%d == 0 {\n\t\t\t\treturn nil, fmt.Errorf(%q)\n\t\t\t}\n", i, errMsg)
								fmt.Fprintf(buf, "\t\t\targVal_%d := runtime.Value(runtime.IntVal{V: (%s %s rhsInt_%d)})\n", i, lhs, op, i)
								continue
							}
						}
					}
				}
				em.need(argID)
				fmt.Fprintf(buf, "\t\t\targVal_%d, err := evalAOTInner(vm, %d, env)\n", i, argID)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			}
			if tc.inPlaceEnv {
				for i, p := range tc.params {
					if p != token.NoString {
						fmt.Fprintf(buf, "\t\t\tenv.Bind(token.StringID(%d), runtime.DerefCell(argVal_%d))\n", p, i)
					}
				}
			} else {
				buf.WriteString("\t\t\tnextEnv := env.Clone()\n")
				for i, p := range tc.params {
					if p != token.NoString {
						fmt.Fprintf(buf, "\t\t\tnextEnv.Bind(token.StringID(%d), runtime.DerefCell(argVal_%d))\n", p, i)
					}
				}
				buf.WriteString("\t\t\tenv = nextEnv\n")
			}
			em.need(tc.targetBody)
			fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", tc.targetBody)
			return
		}
		if uVal, ok := unboxedValueExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Direct native Go function call specialization\n")
			fmt.Fprintf(buf, "\t\t\treturn %s, nil\n", uVal)
			return
		}
		// Unroll left-nested multi-arg IRApp spines for BuiltinVals (OPT-BE-05).
		if ins.Flags&ir.IRFlagTailCall == 0 && int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRApp {
			var argIDs [4]ir.InstrID
			nArgs := 1
			argIDs[0] = ir.InstrID(ins.Arg1)
			headID := ir.InstrID(ins.Arg0)
			for nArgs < len(argIDs) && int(headID) < len(prog.Instrs) && prog.Instrs[headID].Kind == ir.IRApp {
				h := prog.Instrs[headID]
				argIDs[nArgs] = ir.InstrID(h.Arg1)
				nArgs++
				headID = ir.InstrID(h.Arg0)
			}
			for l, r := 0, nArgs-1; l < r; l, r = l+1, r-1 {
				argIDs[l], argIDs[r] = argIDs[r], argIDs[l]
			}
			em.need(headID)
			fmt.Fprintf(buf, "\t\t\theadVal, err := evalAOTInner(vm, %d, env)\n", headID)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			buf.WriteString("\t\t\theadVal = runtime.Deref(headVal)\n")
			fmt.Fprintf(buf, "\t\t\tif b, ok := headVal.(*runtime.BuiltinVal); ok && len(b.Args)+%d <= b.Arity {\n", nArgs)
			fmt.Fprintf(buf, "\t\t\t\tvar argVals [%d]runtime.Value\n", nArgs)
			for i := 0; i < nArgs; i++ {
				em.need(argIDs[i])
				fmt.Fprintf(buf, "\t\t\t\tav_%d, err := evalAOTInner(vm, %d, env)\n", i, argIDs[i])
				buf.WriteString("\t\t\t\tif err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\t\targVals[%d] = runtime.DerefCell(av_%d)\n", i, i)
			}
			buf.WriteString("\t\t\t\treturn vm.ApplyN(b, argVals[:])\n")
			buf.WriteString("\t\t\t}\n")
			buf.WriteString("\t\t\tcurVal := headVal\n")
			for i := 0; i < nArgs; i++ {
				fmt.Fprintf(buf, "\t\t\tfav_%d, err := evalAOTInner(vm, %d, env)\n", i, argIDs[i])
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\tcurVal, err = vm.Apply(curVal, fav_%d)\n", i)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			}
			buf.WriteString("\t\t\treturn curVal, nil\n")
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		em.need(ir.InstrID(ins.Arg1))
		fmt.Fprintf(buf, "\t\t\tfnVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\targVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg1)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		if ins.Flags&ir.IRFlagTailCall != 0 {
			buf.WriteString("\t\t\tfnVal = runtime.Deref(fnVal)\n")
			buf.WriteString("\t\t\targVal = runtime.DerefCell(argVal)\n")
			buf.WriteString("\t\t\tif clos, ok := fnVal.(*runtime.ClosureVal); ok {\n")
			buf.WriteString("\t\t\t\tif env.Escaped {\n\t\t\t\t\tenv = &runtime.Env{}\n\t\t\t\t} else {\n\t\t\t\t\tenv.N = 0\n\t\t\t\t\tenv.Extra = env.Extra[:0]\n\t\t\t\t}\n")
			buf.WriteString("\t\t\t\tenv.Captures = clos.Captures\n")
			buf.WriteString("\t\t\t\tif clos.SelfSym != token.NoString {\n\t\t\t\t\tenv.Bind(clos.SelfSym, clos)\n\t\t\t\t}\n")
			buf.WriteString("\t\t\t\tif clos.Param != token.NoString {\n\t\t\t\t\tenv.Bind(clos.Param, argVal)\n\t\t\t\t}\n")
			buf.WriteString("\t\t\t\tid = clos.Body\n")
			buf.WriteString("\t\t\t\tcontinue tcoLoop\n")
			buf.WriteString("\t\t\t}\n")
		}
		buf.WriteString("\t\t\treturn vm.Apply(fnVal, argVal)\n")

	case ir.IRSwitch:
		count := uint32(ins.Data)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			if caseTag == 0 || caseTag == 1 {
				if condExpr, ok := unboxedBoolExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
					em.need(target)
					em.need(ir.InstrID(ins.Aux))
					buf.WriteString("\t\t\t// Unboxed boolean branch specialization\n")
					if caseTag == 1 {
						fmt.Fprintf(buf, "\t\t\tif %s {\n\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n\t\t\t}\n", condExpr, target)
						fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ir.InstrID(ins.Aux))
					} else {
						fmt.Fprintf(buf, "\t\t\tif !(%s) {\n\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n\t\t\t}\n", condExpr, target)
						fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ir.InstrID(ins.Aux))
					}
					return
				}
			}
		}
		if intExpr, ok := unboxedIntExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
			buf.WriteString("\t\t\t// Unboxed int64 switch specialization\n")
			fmt.Fprintf(buf, "\t\t\tswitch int64(%s) {\n", intExpr)
			seenTags := make(map[uint32]bool, count)
			for i := uint32(0); i < count; i++ {
				caseTag := prog.Extra[ins.Arg1+i*2]
				target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
				if seenTags[caseTag] {
					continue
				}
				seenTags[caseTag] = true
				em.need(target)
				fmt.Fprintf(buf, "\t\t\tcase %d:\n\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n", caseTag, target)
			}
			em.need(ir.InstrID(ins.Aux))
			fmt.Fprintf(buf, "\t\t\tdefault:\n\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n", ir.InstrID(ins.Aux))
			buf.WriteString("\t\t\t}\n")
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tscrutVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tif scrutTag, ok := runtime.ExtractSwitchTagChecked(runtime.Deref(scrutVal), vm.Prog.Strings); ok {\n")
		buf.WriteString("\t\t\t\tswitch scrutTag {\n")
		seenTags := make(map[uint32]bool, count)
		for i := uint32(0); i < count; i++ {
			caseTag := prog.Extra[ins.Arg1+i*2]
			target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
			if seenTags[caseTag] {
				continue
			}
			seenTags[caseTag] = true
			em.need(target)
			fmt.Fprintf(buf, "\t\t\t\tcase %d:\n\t\t\t\t\tid = %d\n\t\t\t\t\tcontinue tcoLoop\n", caseTag, target)
		}
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		em.need(ir.InstrID(ins.Aux))
		fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ir.InstrID(ins.Aux))

	case ir.IRPrim:
		emitCompiledPrim(buf, prog, id, ins, scalars, em)

	case ir.IRAlloc:
		emitCompiledAlloc(buf, prog, ins, scalars, em)

	case ir.IRLoad:
		emitCompiledLoad(buf, prog, id, ins, scalars, em)

	case ir.IRStore:
		if ins.SubOp == ir.StoreRecordField {
			if int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRVar {
				fmt.Fprintf(buf, "\t\t\trecvVal := aotLoadValue(vm, env, token.StringID(%d))\n", prog.Instrs[ins.Arg0].Data)
			} else {
				em.need(ir.InstrID(ins.Arg0))
				fmt.Fprintf(buf, "\t\t\trecvVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				buf.WriteString("\t\t\trecvVal = runtime.Deref(recvVal)\n")
			}
			if uVal, ok := unboxedValueExpr(prog, ir.InstrID(ins.Arg1), scalars); ok {
				fmt.Fprintf(buf, "\t\t\tval := runtime.Value(%s)\n", uVal)
			} else {
				em.need(ir.InstrID(ins.Arg1))
				fmt.Fprintf(buf, "\t\t\tval, err := evalAOTInner(vm, %d, env)\n", ins.Arg1)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				buf.WriteString("\t\t\tval = runtime.Deref(val)\n")
			}
			fID := token.StringID(ins.Data)
			fName := prog.Strings.String(fID)
			buf.WriteString("\t\t\trec, ok := recvVal.(*runtime.RecordVal)\n")
			buf.WriteString("\t\t\tif !ok {\n\t\t\t\treturn nil, fmt.Errorf(\"field mutation on non-record value %v\", recvVal)\n\t\t\t}\n")
			fmt.Fprintf(buf, "\t\t\tif !rec.SetField(token.StringID(%d), %q, val) {\n\t\t\t\treturn nil, fmt.Errorf(\"missing record field %%q\", %q)\n\t\t\t}\n", fID, fName, fName)
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
			return
		}
		if uVal, ok := unboxedValueExpr(prog, ir.InstrID(ins.Arg1), scalars); ok {
			fmt.Fprintf(buf, "\t\t\tval := runtime.Value(%s)\n", uVal)
		} else {
			em.need(ir.InstrID(ins.Arg1))
			fmt.Fprintf(buf, "\t\t\tval, err := evalAOTInner(vm, %d, env)\n", ins.Arg1)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			buf.WriteString("\t\t\tval = runtime.Deref(val)\n")
		}
		if ins.SubOp == ir.StoreArrayElem {
			em.need(ir.InstrID(ins.Arg0))
			em.need(ir.InstrID(ins.Aux))
			fmt.Fprintf(buf, "\t\t\tarrVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			fmt.Fprintf(buf, "\t\t\tidxVal, err := evalAOTInner(vm, %d, env)\n", ins.Aux)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			buf.WriteString("\t\t\tarr, okA := runtime.Deref(arrVal).(*runtime.ArrayVal)\n")
			buf.WriteString("\t\t\tiv, okI := runtime.Deref(idxVal).(runtime.IntVal)\n")
			buf.WriteString("\t\t\tif !okA || !okI {\n\t\t\t\treturn nil, fmt.Errorf(\"array store requires array and int index\")\n\t\t\t}\n")
			buf.WriteString("\t\t\tif !arr.Set(int(iv.V), val) {\n\t\t\t\treturn nil, fmt.Errorf(\"array index %d out of bounds\", iv.V)\n\t\t\t}\n")
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		} else {
			sym := token.StringID(ins.Data)
			fmt.Fprintf(buf, "\t\t\tif existing, ok := env.Get(token.StringID(%d)); ok {\n", sym)
			buf.WriteString("\t\t\t\tif cell, isCell := existing.(*runtime.RefCell); isCell {\n")
			buf.WriteString("\t\t\t\t\tcell.Set(val)\n\t\t\t\t\treturn runtime.Unit, nil\n")
			buf.WriteString("\t\t\t\t}\n\t\t\t}\n")
			fmt.Fprintf(buf, "\t\t\tif existing, ok := vm.Globals[token.StringID(%d)]; ok {\n", sym)
			buf.WriteString("\t\t\t\tif cell, isCell := existing.(*runtime.RefCell); isCell {\n")
			buf.WriteString("\t\t\t\t\tcell.Set(val)\n\t\t\t\t\treturn runtime.Unit, nil\n")
			buf.WriteString("\t\t\t\t}\n\t\t\t}\n")
			fmt.Fprintf(buf, "\t\t\tenv.Bind(token.StringID(%d), &runtime.RefCell{Val: val})\n", sym)
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		}
	}
}

func emitCompiledPrim(buf *bytes.Buffer, prog *ir.Program, id ir.InstrID, ins ir.IRInstr, scalars *aotScalarInfo, em *aotCaseEmitter) {
	switch ins.SubOp {
	case ir.PrimSeqBlock:
		if ins.Arg1 == 0 {
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
			return
		}
		for j := uint32(0); j < ins.Arg1-1; j++ {
			childID := ir.InstrID(prog.Extra[ins.Arg0+j])
			em.need(childID)
			fmt.Fprintf(buf, "\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n", childID)
		}
		lastChild := ir.InstrID(prog.Extra[ins.Arg0+ins.Arg1-1])
		em.need(lastChild)
		fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", lastChild)
		return

	case ir.PrimWhile:
		em.need(ir.InstrID(ins.Arg1))
		if condExpr, ok := unboxedBoolExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
			buf.WriteString("\t\t\t// Unboxed while-loop condition specialization\n")
			fmt.Fprintf(buf, "\t\t\tfor %s {\n", condExpr)
			fmt.Fprintf(buf, "\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n", ins.Arg1)
			buf.WriteString("\t\t\t}\n")
			buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		buf.WriteString("\t\t\tfor {\n")
		fmt.Fprintf(buf, "\t\t\t\tcVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\t\tif err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n")
		buf.WriteString("\t\t\t\tbv, ok := runtime.Deref(cVal).(runtime.BoolVal)\n")
		buf.WriteString("\t\t\t\tif !ok || !bv.V {\n\t\t\t\t\tbreak\n\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		return

	case ir.PrimForTo:
		em.need(ir.InstrID(ins.Arg1))
		if int(ins.Arg0) < len(prog.Instrs) {
			rIns := prog.Instrs[ins.Arg0]
			if rIns.Kind == ir.IRPrim && rIns.SubOp == ir.PrimRange {
				buf.WriteString("\t\t\t// Direct integer for-to loop (0 ListVal/slice allocations)\n")
				if sExpr, okS := unboxedIntExpr(prog, ir.InstrID(rIns.Arg0), scalars); okS {
					fmt.Fprintf(buf, "\t\t\taotStart := %s\n", sExpr)
				} else {
					em.need(ir.InstrID(rIns.Arg0))
					fmt.Fprintf(buf, "\t\t\tsVal, err := evalAOTInner(vm, %d, env)\n", rIns.Arg0)
					buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
					buf.WriteString("\t\t\tsInt, okS := runtime.Deref(sVal).(runtime.IntVal)\n")
					buf.WriteString("\t\t\tif !okS {\n\t\t\t\treturn nil, fmt.Errorf(\"type error: '..' range requires int bounds\")\n\t\t\t}\n")
					buf.WriteString("\t\t\taotStart := sInt.V\n")
				}
				if eExpr, okE := unboxedIntExpr(prog, ir.InstrID(rIns.Arg1), scalars); okE {
					fmt.Fprintf(buf, "\t\t\taotEnd := %s\n", eExpr)
				} else {
					em.need(ir.InstrID(rIns.Arg1))
					fmt.Fprintf(buf, "\t\t\teVal, err := evalAOTInner(vm, %d, env)\n", rIns.Arg1)
					buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
					buf.WriteString("\t\t\teInt, okE := runtime.Deref(eVal).(runtime.IntVal)\n")
					buf.WriteString("\t\t\tif !okE {\n\t\t\t\treturn nil, fmt.Errorf(\"type error: '..' range requires int bounds\")\n\t\t\t}\n")
					buf.WriteString("\t\t\taotEnd := eInt.V\n")
				}
				downto := ins.Flags != 0 || rIns.Flags != 0
				buf.WriteString("\t\t\tvar aotLoopTick int64\n")
				if downto {
					buf.WriteString("\t\t\tfor aotI := aotStart; aotI >= aotEnd; aotI-- {\n")
				} else {
					buf.WriteString("\t\t\tfor aotI := aotStart; aotI <= aotEnd; aotI++ {\n")
				}
				buf.WriteString("\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
				buf.WriteString("\t\t\t\t\taotLoopTick++\n")
				buf.WriteString("\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
				buf.WriteString("\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t}\n")
				buf.WriteString("\t\t\t\t\t}\n")
				buf.WriteString("\t\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\t\tenv.Bind(token.StringID(%d), runtime.IntVal{V: aotI})\n", token.StringID(ins.Data))
				fmt.Fprintf(buf, "\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n", ins.Arg1)
				buf.WriteString("\t\t\t\tif aotI == aotEnd {\n\t\t\t\t\tbreak\n\t\t\t\t}\n")
				buf.WriteString("\t\t\t}\n")
				buf.WriteString("\t\t\tif aotMaxSteps > 0 {\n")
				buf.WriteString("\t\t\t\tif rem := aotLoopTick & aotBatchMask; rem > 0 {\n")
				buf.WriteString("\t\t\t\t\tif err := vm.CheckLimitsBatch(rem); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n")
				buf.WriteString("\t\t\t\t}\n")
				buf.WriteString("\t\t\t}\n")
				buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
				return
			}
		}
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\trVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tvar aotLoopTick int64\n")
		buf.WriteString("\t\t\tswitch c := runtime.Deref(rVal).(type) {\n")
		buf.WriteString("\t\t\tcase *runtime.ListVal:\n")
		buf.WriteString("\t\t\t\tfor curr := c; curr != nil && !curr.Empty; curr = curr.Tail {\n")
		buf.WriteString("\t\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\t\t\t\taotLoopTick++\n")
		buf.WriteString("\t\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\t\tenv.Bind(token.StringID(%d), curr.Head)\n", token.StringID(ins.Data))
		fmt.Fprintf(buf, "\t\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\tcase *runtime.ArrayVal:\n")
		buf.WriteString("\t\t\t\tfor _, elem := range c.Snapshot() {\n")
		buf.WriteString("\t\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\t\t\t\taotLoopTick++\n")
		buf.WriteString("\t\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\t\tenv.Bind(token.StringID(%d), elem)\n", token.StringID(ins.Data))
		fmt.Fprintf(buf, "\t\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\tif aotMaxSteps > 0 {\n")
		buf.WriteString("\t\t\t\tif rem := aotLoopTick & aotBatchMask; rem > 0 {\n")
		buf.WriteString("\t\t\t\t\tif err := vm.CheckLimitsBatch(rem); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		return

	case ir.PrimForIn:
		em.need(ir.InstrID(ins.Arg0))
		em.need(ir.InstrID(ins.Arg1))
		fmt.Fprintf(buf, "\t\t\trVal, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tvar aotLoopTick int64\n")
		buf.WriteString("\t\t\tswitch c := runtime.Deref(rVal).(type) {\n")
		buf.WriteString("\t\t\tcase *runtime.ListVal:\n")
		buf.WriteString("\t\t\t\tfor curr := c; curr != nil && !curr.Empty; curr = curr.Tail {\n")
		buf.WriteString("\t\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\t\t\t\taotLoopTick++\n")
		buf.WriteString("\t\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\t\tenv.Bind(token.StringID(%d), curr.Head)\n", token.StringID(ins.Data))
		fmt.Fprintf(buf, "\t\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\tcase *runtime.ArrayVal:\n")
		buf.WriteString("\t\t\t\tfor _, elem := range c.Snapshot() {\n")
		buf.WriteString("\t\t\t\t\tif aotMaxSteps > 0 || aotCtx != nil {\n")
		buf.WriteString("\t\t\t\t\t\taotLoopTick++\n")
		buf.WriteString("\t\t\t\t\t\tif aotLoopTick&aotBatchMask == 0 {\n")
		buf.WriteString("\t\t\t\t\t\t\tif err := vm.CheckLimitsBatch(aotBatchMask + 1); err != nil {\n\t\t\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\t\t\tenv.Bind(token.StringID(%d), elem)\n", token.StringID(ins.Data))
		fmt.Fprintf(buf, "\t\t\t\t\tif _, err := evalAOTInner(vm, %d, env); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n", ins.Arg1)
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\tif aotMaxSteps > 0 {\n")
		buf.WriteString("\t\t\t\tif rem := aotLoopTick & aotBatchMask; rem > 0 {\n")
		buf.WriteString("\t\t\t\t\tif err := vm.CheckLimitsBatch(rem); err != nil {\n\t\t\t\t\t\treturn nil, err\n\t\t\t\t\t}\n")
		buf.WriteString("\t\t\t\t}\n")
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
		return

	case ir.PrimTryFinally:
		em.need(ir.InstrID(ins.Arg0))
		em.need(ir.InstrID(ins.Arg1))
		fmt.Fprintf(buf, "\t\t\tres, err := evalAOT(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil && runtime.IsFatalRuntimeError(err) {\n")
		if ins.Flags&ir.IRFlagDispose != 0 && int(ins.Arg1) < len(prog.Instrs) {
			disposeSym := token.StringID(prog.Instrs[ins.Arg1].Data)
			fmt.Fprintf(buf, "\t\t\t\tif symVal, ok := env.Get(token.StringID(%d)); ok {\n", disposeSym)
			buf.WriteString("\t\t\t\t\truntime.DisposeValue(symVal)\n")
			buf.WriteString("\t\t\t\t}\n")
		}
		buf.WriteString("\t\t\t\treturn nil, err\n\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\tcleanupVal, cErr := evalAOTInner(vm, %d, env)\n", ins.Arg1)
		if ins.Flags&ir.IRFlagDispose != 0 && int(ins.Arg1) < len(prog.Instrs) {
			disposeSym := token.StringID(prog.Instrs[ins.Arg1].Data)
			fmt.Fprintf(buf, "\t\t\tif symVal, ok := env.Get(token.StringID(%d)); ok {\n", disposeSym)
			buf.WriteString("\t\t\t\truntime.DisposeValue(symVal)\n")
			buf.WriteString("\t\t\t} else {\n\t\t\t\truntime.DisposeValue(cleanupVal)\n\t\t\t}\n")
		} else {
			buf.WriteString("\t\t\t_ = cleanupVal\n")
		}
		buf.WriteString("\t\t\tif cErr != nil {\n\t\t\t\treturn nil, cErr\n\t\t\t}\n")
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn res, nil\n")
		return

	case ir.PrimTryWith:
		em.need(ir.InstrID(ins.Arg0))
		em.need(ir.InstrID(ins.Arg1))
		fmt.Fprintf(buf, "\t\t\tres, err := evalAOT(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n")
		buf.WriteString("\t\t\t\tif runtime.IsFatalRuntimeError(err) {\n\t\t\t\t\treturn nil, err\n\t\t\t\t}\n")
		if exnSym := token.StringID(ins.Data); exnSym != token.NoString {
			buf.WriteString("\t\t\t\thEnv := env.Clone()\n")
			fmt.Fprintf(buf, "\t\t\t\thEnv.Bind(token.StringID(%d), runtime.ExtractExceptionValue(vm.Prog.Strings, err))\n", exnSym)
			buf.WriteString("\t\t\t\tenv = hEnv\n")
		}
		fmt.Fprintf(buf, "\t\t\t\tid = %d\n\t\t\t\tcontinue tcoLoop\n", ins.Arg1)
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn res, nil\n")
		return

	case ir.PrimRaise:
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tv, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn nil, runtime.NewRaisedException(v)\n")
		return

	case ir.PrimSeqGen:
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tid = %d\n\t\t\tcontinue tcoLoop\n", ins.Arg0)
		return

	case ir.PrimSprintf:
		if sExpr, ok := unboxedStringExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Specialized direct fmt.Sprintf AOT emission\n")
			fmt.Fprintf(buf, "\t\t\treturn runtime.StringVal{V: %s}, nil\n", sExpr)
			return
		}
		buf.WriteString("\t\t\t// Specialized fmt.Sprintf AOT emission\n")
		var fmtBuf strings.Builder
		var args []string
		argIdx := 0
		for i := uint32(0); i+1 < ins.Arg1; i += 2 {
			valID := ir.InstrID(prog.Extra[ins.Arg0+i])
			specID := token.StringID(prog.Extra[ins.Arg0+i+1])
			spec := ""
			if specID != token.NoString {
				spec = prog.Strings.String(specID)
			}
			if spec == "" && int(valID) < len(prog.Instrs) {
				vIns := prog.Instrs[valID]
				if vIns.Kind == ir.IRConst && vIns.SubOp == ir.ConstString {
					lit := prog.Strings.String(token.StringID(vIns.Data))
					fmtBuf.WriteString(strings.ReplaceAll(lit, "%", "%%"))
					continue
				}
			}
			unboxed := false
			if scalars != nil {
				for _, k := range []scalarKind{scalarString, scalarInt, scalarFloat, scalarBool} {
					if expr, ok := nativeScalarExpr(prog, valID, k, scalars, scalars.nativeFns, nil); ok {
						if verb, arg, okV := aotGoSprintfVerb(spec, k, expr); okV {
							fmtBuf.WriteString(verb)
							args = append(args, arg)
							unboxed = true
							break
						}
					}
				}
			}
			if unboxed {
				continue
			}
			em.need(valID)
			tmpVar := fmt.Sprintf("sp_%d", argIdx)
			argIdx++
			fmt.Fprintf(buf, "\t\t\t%s, err := evalAOTInner(vm, %d, env)\n", tmpVar, valID)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			fmtBuf.WriteString("%s")
			if spec == "" {
				args = append(args, fmt.Sprintf("runtime.Deref(%s).String()", tmpVar))
			} else {
				args = append(args, fmt.Sprintf("runtime.FormatInterpolatedValue(%s, %q)", tmpVar, spec))
			}
		}
		if len(args) == 0 {
			fmt.Fprintf(buf, "\t\t\treturn runtime.StringVal{V: %q}, nil\n", strings.ReplaceAll(fmtBuf.String(), "%%", "%"))
		} else {
			fmt.Fprintf(buf, "\t\t\treturn runtime.StringVal{V: fmt.Sprintf(%q, %s)}, nil\n", fmtBuf.String(), strings.Join(args, ", "))
		}
		return

	case ir.PrimNeg:
		if iExpr, ok := unboxedIntExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Unboxed int64 specialization\n")
			fmt.Fprintf(buf, "\t\t\treturn runtime.IntVal{V: %s}, nil\n", iExpr)
			return
		}
		if fExpr, ok := unboxedFloatExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Unboxed float64 specialization\n")
			fmt.Fprintf(buf, "\t\t\treturn runtime.FloatVal{V: %s}, nil\n", fExpr)
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tv, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tswitch nv := runtime.Deref(v).(type) {\n")
		buf.WriteString("\t\t\tcase runtime.IntVal:\n\t\t\t\treturn runtime.IntVal{V: -nv.V}, nil\n")
		buf.WriteString("\t\t\tcase runtime.FloatVal:\n\t\t\t\treturn runtime.FloatVal{V: -nv.V}, nil\n")
		buf.WriteString("\t\t\tdefault:\n\t\t\t\treturn nil, fmt.Errorf(\"unary negation requires numeric value\")\n\t\t\t}\n")
		return

	case ir.PrimNot:
		if bExpr, ok := unboxedBoolExpr(prog, id, scalars); ok {
			buf.WriteString("\t\t\t// Unboxed bool specialization\n")
			fmt.Fprintf(buf, "\t\t\treturn runtime.BoolVal{V: %s}, nil\n", bExpr)
			return
		}
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\tv, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\tbv, ok := runtime.Deref(v).(runtime.BoolVal)\n")
		buf.WriteString("\t\t\tif !ok {\n\t\t\t\treturn nil, fmt.Errorf(\"not requires bool\")\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.BoolVal{V: !bv.V}, nil\n")
		return
	}

	// Unboxed scalar specialization for binary arithmetic, comparison, and boolean logic
	if iExpr, ok := unboxedIntExpr(prog, id, scalars); ok {
		buf.WriteString("\t\t\t// Unboxed int64 specialization\n")
		fmt.Fprintf(buf, "\t\t\treturn runtime.IntVal{V: %s}, nil\n", iExpr)
		return
	}
	if fExpr, ok := unboxedFloatExpr(prog, id, scalars); ok {
		if ins.SubOp == ir.PrimDiv {
			buf.WriteString("\t\t\t// Unboxed float64 division specialization\n")
		} else {
			buf.WriteString("\t\t\t// Unboxed float64 specialization\n")
		}
		fmt.Fprintf(buf, "\t\t\treturn runtime.FloatVal{V: %s}, nil\n", fExpr)
		return
	}
	if bExpr, ok := unboxedBoolExpr(prog, id, scalars); ok {
		buf.WriteString("\t\t\t// Unboxed bool specialization\n")
		fmt.Fprintf(buf, "\t\t\treturn runtime.BoolVal{V: %s}, nil\n", bExpr)
		return
	}
	if sExpr, ok := unboxedStringExpr(prog, id, scalars); ok {
		buf.WriteString("\t\t\t// Unboxed string specialization\n")
		fmt.Fprintf(buf, "\t\t\treturn runtime.StringVal{V: %s}, nil\n", sExpr)
		return
	}
	if ins.SubOp == ir.PrimDiv || ins.SubOp == ir.PrimMod {
		if lhs, okL := unboxedIntExpr(prog, ir.InstrID(ins.Arg0), scalars); okL {
			if rhs, okR := unboxedIntExpr(prog, ir.InstrID(ins.Arg1), scalars); okR {
				op := "/"
				errMsg := "division by zero"
				if ins.SubOp == ir.PrimMod {
					op = "%"
					errMsg = "modulo by zero"
				}
				buf.WriteString("\t\t\t// Unboxed int64 division/modulo specialization\n")
				fmt.Fprintf(buf, "\t\t\trhsInt := %s\n", rhs)
				fmt.Fprintf(buf, "\t\t\tif rhsInt == 0 {\n\t\t\t\treturn nil, fmt.Errorf(%q)\n\t\t\t}\n", errMsg)
				fmt.Fprintf(buf, "\t\t\treturn runtime.IntVal{V: (%s %s rhsInt)}, nil\n", lhs, op)
				return
			}
		}
		if ins.SubOp == ir.PrimDiv {
			if lhs, okL := unboxedFloatExpr(prog, ir.InstrID(ins.Arg0), scalars); okL {
				if rhs, okR := unboxedFloatExpr(prog, ir.InstrID(ins.Arg1), scalars); okR {
					buf.WriteString("\t\t\t// Unboxed float64 division specialization (IEEE-754)\n")
					fmt.Fprintf(buf, "\t\t\treturn runtime.FloatVal{V: aotDivFloat(%s, %s)}, nil\n", lhs, rhs)
					return
				}
			}
		}
	}

	// Binary primitives fallback
	em.need(ir.InstrID(ins.Arg0))
	em.need(ir.InstrID(ins.Arg1))
	fmt.Fprintf(buf, "\t\t\tlhs, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
	buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
	fmt.Fprintf(buf, "\t\t\trhs, err := evalAOTInner(vm, %d, env)\n", ins.Arg1)
	buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
	fmt.Fprintf(buf, "\t\t\treturn runtime.EvalBinaryPrim(%d, %d, lhs, rhs)\n", ins.SubOp, ins.Flags)
}

func emitCompiledAlloc(buf *bytes.Buffer, prog *ir.Program, ins ir.IRInstr, scalars *aotScalarInfo, em *aotCaseEmitter) {
	switch ins.SubOp {
	case ir.AllocTuple, ir.AllocArray, ir.AllocList:
		fmt.Fprintf(buf, "\t\t\telems := make([]runtime.Value, %d)\n", ins.Arg1)
		needsEval := false
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(prog.Extra[ins.Arg0+i])
			if _, ok := unboxedValueExpr(prog, ch, scalars); !ok {
				needsEval = true
				break
			}
		}
		if needsEval {
			buf.WriteString("\t\t\tvar v runtime.Value\n\t\t\tvar err error\n")
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(prog.Extra[ins.Arg0+i])
			if uVal, ok := unboxedValueExpr(prog, ch, scalars); ok {
				fmt.Fprintf(buf, "\t\t\telems[%d] = %s\n", i, uVal)
			} else {
				em.need(ch)
				fmt.Fprintf(buf, "\t\t\tv, err = evalAOTInner(vm, %d, env)\n", ch)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\telems[%d] = runtime.DerefCell(v)\n", i)
			}
		}
		switch ins.SubOp {
		case ir.AllocArray:
			buf.WriteString("\t\t\treturn &runtime.ArrayVal{Elems: elems}, nil\n")
		case ir.AllocList:
			buf.WriteString("\t\t\treturn runtime.SliceToList(elems), nil\n")
		default:
			buf.WriteString("\t\t\treturn runtime.TupleVal{Elems: elems}, nil\n")
		}

	case ir.AllocRecord:
		nFields := int(ins.Arg1 / 2)
		capHint := nFields
		if ins.Flags != 0 {
			capHint += 4
		}
		canBeImmutable := true
		if scalars != nil && len(scalars.mutatedFields) > 0 {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				fID := token.StringID(prog.Extra[ins.Arg0+i])
				if scalars.mutatedFields[fID] {
					canBeImmutable = false
					break
				}
			}
		}
		fmt.Fprintf(buf, "\t\t\trec := runtime.NewRecordVal(%d, %v)\n", capHint, canBeImmutable)
		if ins.Flags != 0 {
			em.need(ir.InstrID(ins.Aux))
			fmt.Fprintf(buf, "\t\t\tbaseVal, err := evalAOTInner(vm, %d, env)\n", ins.Aux)
			buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
			buf.WriteString("\t\t\tif baseRec, ok := runtime.Deref(baseVal).(*runtime.RecordVal); ok {\n")
			buf.WriteString("\t\t\t\tif !rec.CopyFieldsFrom(baseRec) {\n\t\t\t\t\trec.Immutable = false\n\t\t\t\t}\n")
			buf.WriteString("\t\t\t}\n")
		}
		needsEval := false
		for i := uint32(0); i < ins.Arg1; i += 2 {
			valInstr := ir.InstrID(prog.Extra[ins.Arg0+i+1])
			if _, ok := unboxedValueExpr(prog, valInstr, scalars); !ok {
				needsEval = true
				break
			}
		}
		if needsEval {
			buf.WriteString("\t\t\tvar fv runtime.Value\n\t\t\tvar fErr error\n")
		}
		for i := uint32(0); i < ins.Arg1; i += 2 {
			fID := token.StringID(prog.Extra[ins.Arg0+i])
			valInstr := ir.InstrID(prog.Extra[ins.Arg0+i+1])
			fName := prog.Strings.String(fID)
			if uVal, ok := unboxedValueExpr(prog, valInstr, scalars); ok {
				if ins.Flags == 0 {
					fmt.Fprintf(buf, "\t\t\trec.Fields = append(rec.Fields, runtime.RecordField{ID: token.StringID(%d), Name: %q, Val: %s})\n", fID, fName, uVal)
				} else {
					fmt.Fprintf(buf, "\t\t\trec.PutFieldInit(token.StringID(%d), %q, %s)\n", fID, fName, uVal)
				}
			} else {
				em.need(valInstr)
				fmt.Fprintf(buf, "\t\t\tfv, fErr = evalAOTInner(vm, %d, env)\n", valInstr)
				buf.WriteString("\t\t\tif fErr != nil {\n\t\t\t\treturn nil, fErr\n\t\t\t}\n")
				buf.WriteString("\t\t\tfv = runtime.DerefCell(fv)\n")
				if ins.Flags == 0 {
					fmt.Fprintf(buf, "\t\t\trec.Fields = append(rec.Fields, runtime.RecordField{ID: token.StringID(%d), Name: %q, Val: fv})\n", fID, fName)
				} else {
					fmt.Fprintf(buf, "\t\t\trec.PutFieldInit(token.StringID(%d), %q, fv)\n", fID, fName)
				}
			}
		}
		buf.WriteString("\t\t\treturn rec, nil\n")

	case ir.AllocADT:
		tag := token.StringID(ins.Data)
		tagName := prog.Strings.String(tag)
		if ir.InstrID(ins.Arg0) != ir.NoInstr {
			if uVal, ok := unboxedValueExpr(prog, ir.InstrID(ins.Arg0), scalars); ok {
				fmt.Fprintf(buf, "\t\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q, Payload: %s}, nil\n", tag, tagName, uVal)
			} else {
				em.need(ir.InstrID(ins.Arg0))
				fmt.Fprintf(buf, "\t\t\tv, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
				buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
				fmt.Fprintf(buf, "\t\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q, Payload: runtime.DerefCell(v)}, nil\n", tag, tagName)
			}
		} else {
			fmt.Fprintf(buf, "\t\t\treturn runtime.ADTVal{Tag: token.StringID(%d), TagName: %q}, nil\n", tag, tagName)
		}

	default:
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")
	}
}

func emitCompiledLoad(buf *bytes.Buffer, prog *ir.Program, id ir.InstrID, ins ir.IRInstr, scalars *aotScalarInfo, em *aotCaseEmitter) {
	if ins.SubOp == ir.LoadRecordField && ins.Aux != 0 {
		qualSym := token.StringID(ins.Aux)
		fmt.Fprintf(buf, "\t\t\tif v, ok := env.Get(token.StringID(%d)); ok {\n", qualSym)
		buf.WriteString("\t\t\t\treturn runtime.Deref(v), nil\n\t\t\t}\n")
		if int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRVar {
			recvSym := token.StringID(prog.Instrs[ins.Arg0].Data)
			fmt.Fprintf(buf, "\t\t\tif _, shadowed := env.Get(token.StringID(%d)); !shadowed {\n", recvSym)
			fmt.Fprintf(buf, "\t\t\t\tif _, gShadowed := vm.Globals[token.StringID(%d)]; !gShadowed {\n", recvSym)
			fmt.Fprintf(buf, "\t\t\t\t\tif v, ok := vm.Globals[token.StringID(%d)]; ok {\n", qualSym)
			buf.WriteString("\t\t\t\t\t\treturn runtime.Deref(v), nil\n\t\t\t\t\t}\n\t\t\t\t}\n\t\t\t}\n")
		} else {
			fmt.Fprintf(buf, "\t\t\tif v, ok := vm.Globals[token.StringID(%d)]; ok {\n", qualSym)
			buf.WriteString("\t\t\t\treturn runtime.Deref(v), nil\n\t\t\t}\n")
		}
	} else if uVal, ok := unboxedValueExpr(prog, id, scalars); ok {
		buf.WriteString("\t\t\t// Unboxed composite/ADT load specialization\n")
		fmt.Fprintf(buf, "\t\t\treturn %s, nil\n", uVal)
		return
	}

	if int(ins.Arg0) < len(prog.Instrs) && prog.Instrs[ins.Arg0].Kind == ir.IRVar {
		fmt.Fprintf(buf, "\t\t\ttarget := aotLoadValue(vm, env, token.StringID(%d))\n", prog.Instrs[ins.Arg0].Data)
	} else {
		em.need(ir.InstrID(ins.Arg0))
		fmt.Fprintf(buf, "\t\t\ttarget, err := evalAOTInner(vm, %d, env)\n", ins.Arg0)
		buf.WriteString("\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n")
		buf.WriteString("\t\t\ttarget = runtime.Deref(target)\n")
	}

	switch ins.SubOp {
	case ir.LoadTupleElem:
		buf.WriteString("\t\t\ttup, ok := target.(runtime.TupleVal)\n")
		fmt.Fprintf(buf, "\t\t\tif !ok || %d >= len(tup.Elems) {\n", ins.Arg1)
		fmt.Fprintf(buf, "\t\t\t\treturn nil, fmt.Errorf(\"tuple element index %d out of bounds\")\n", ins.Arg1)
		buf.WriteString("\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\treturn tup.Elems[%d], nil\n", ins.Arg1)

	case ir.LoadRecordField:
		fID := token.StringID(ins.Data)
		fName := prog.Strings.String(fID)
		buf.WriteString("\t\t\trec, ok := target.(*runtime.RecordVal)\n")
		buf.WriteString("\t\t\tif !ok {\n\t\t\t\treturn nil, fmt.Errorf(\"field access on non-record value %v\", target)\n\t\t\t}\n")
		fmt.Fprintf(buf, "\t\t\tif v, exists := rec.GetFieldByID(token.StringID(%d)); exists {\n\t\t\t\treturn v, nil\n\t\t\t}\n", fID)
		fmt.Fprintf(buf, "\t\t\tif v, exists := rec.GetField(token.NoString, %q); exists {\n\t\t\t\treturn v, nil\n\t\t\t}\n", fName)
		fmt.Fprintf(buf, "\t\t\treturn nil, fmt.Errorf(\"missing record field %%q\", %q)\n", fName)

	case ir.LoadADTTag:
		buf.WriteString("\t\t\tif adt, ok := target.(runtime.ADTVal); ok {\n")
		buf.WriteString("\t\t\t\treturn runtime.IntVal{V: int64(adt.Tag)}, nil\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.IntVal{V: 0}, nil\n")

	case ir.LoadADTPayload:
		buf.WriteString("\t\t\tif adt, ok := target.(runtime.ADTVal); ok {\n")
		if ins.Data != 0 {
			expectedName := prog.Strings.String(token.StringID(ins.Data))
			fmt.Fprintf(buf, "\t\t\t\tif adt.Tag != token.StringID(%d) {\n\t\t\t\t\treturn nil, fmt.Errorf(\"match failure: expected constructor %%s, got %%s\", %q, adt.TagName)\n\t\t\t\t}\n", ins.Data, expectedName)
		}
		buf.WriteString("\t\t\t\tif adt.Payload != nil {\n\t\t\t\t\treturn adt.Payload, nil\n\t\t\t\t}\n")
		if ins.Arg1 != 0 {
			em.need(ir.InstrID(ins.Arg1))
			fmt.Fprintf(buf, "\t\t\t\treturn evalAOTInner(vm, %d, env)\n", ins.Arg1)
		}
		buf.WriteString("\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.Unit, nil\n")

	case ir.LoadListIsEmpty:
		buf.WriteString("\t\t\tif lv, ok := target.(*runtime.ListVal); ok && (lv == nil || lv.Empty) {\n")
		buf.WriteString("\t\t\t\treturn runtime.IntVal{V: 1}, nil\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.IntVal{V: 0}, nil\n")

	case ir.LoadListHead:
		buf.WriteString("\t\t\tif lv, ok := target.(*runtime.ListVal); ok && lv != nil && !lv.Empty {\n")
		buf.WriteString("\t\t\t\treturn lv.Head, nil\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn nil, fmt.Errorf(\"head of empty list\")\n")

	case ir.LoadListTail:
		buf.WriteString("\t\t\tif lv, ok := target.(*runtime.ListVal); ok && lv != nil && !lv.Empty {\n")
		buf.WriteString("\t\t\t\tif lv.Tail == nil {\n\t\t\t\t\treturn runtime.EmptyList, nil\n\t\t\t\t}\n")
		buf.WriteString("\t\t\t\treturn lv.Tail, nil\n\t\t\t}\n")
		buf.WriteString("\t\t\treturn runtime.EmptyList, nil\n")

	default:
		buf.WriteString("\t\t\treturn target, nil\n")
	}
}

var (
	embeddedRuntimeMu sync.RWMutex
	embeddedRuntimeFS fs.FS

	errModuleRootNotFound = errors.New("cannot locate fml module root (go.mod)")
)

// SetEmbeddedRuntime registers an embedded filesystem containing go.mod and
// the internal runtime packages used as a fallback when building AOT binaries
// outside an fml source tree.
func SetEmbeddedRuntime(fsys fs.FS) {
	embeddedRuntimeMu.Lock()
	embeddedRuntimeFS = fsys
	embeddedRuntimeMu.Unlock()
}

func getEmbeddedRuntime() fs.FS {
	embeddedRuntimeMu.RLock()
	defer embeddedRuntimeMu.RUnlock()
	return embeddedRuntimeFS
}

// BuildBinary compiles an FML source file at srcPath into a standalone native
// executable at outBinPath using the Go toolchain.
func BuildBinary(srcPath, outBinPath string) error {
	return BuildBinaryWithOptions(srcPath, outBinPath, AOTOptions{})
}

// BuildBinaryWithOptions compiles an FML source file at srcPath into a
// standalone native executable at outBinPath with default execution guard
// bounds baked into main().
func BuildBinaryWithOptions(srcPath, outBinPath string, opts AOTOptions) error {
	prog, err := CompileFile(srcPath)
	if err != nil {
		return err
	}
	warnOut := opts.WarningWriter
	if warnOut == nil {
		warnOut = WarningWriter
	}
	if warnOut != nil {
		for _, w := range prog.Warnings {
			fmt.Fprintln(warnOut, w)
		}
	}
	emitOpts := opts
	emitOpts.SkipDisassembly = true
	emitOpts.SkipFormat = true
	goSrc, err := EmitGoSourceWithOptions(prog, emitOpts)
	if err != nil {
		return err
	}

	absOut, err := filepath.Abs(outBinPath)
	if err != nil {
		return err
	}

	modRoot, modErr := resolveModuleRoot()
	return buildGoBinary(goSrc, absOut, modRoot, modErr, getEmbeddedRuntime())
}

func buildGoBinary(goSrc []byte, absOut, modRoot string, modErr error, embeddedFS fs.FS) error {
	if modErr != nil {
		if !errors.Is(modErr, errModuleRootNotFound) || embeddedFS == nil {
			return modErr
		}
	}

	tmpDir, err := os.MkdirTemp("", "fml-aot-*")
	if err != nil {
		return fmt.Errorf("create temp build dir: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	if modErr == nil {
		if err := stageModuleRootWorkspace(tmpDir, modRoot); err != nil {
			// Fallback when os.Symlink fails (e.g. Windows without symlink privilege).
			if embeddedFS != nil {
				if embErr := stageEmbeddedRuntimeWorkspace(tmpDir, embeddedFS); embErr != nil {
					return fmt.Errorf("%w (embedded fallback failed: %v)", err, embErr)
				}
			} else if copyErr := copyModuleRootWorkspace(tmpDir, modRoot); copyErr != nil {
				return fmt.Errorf("%w (copy fallback failed: %v)", err, copyErr)
			}
		}
	} else {
		if err := stageEmbeddedRuntimeWorkspace(tmpDir, embeddedFS); err != nil {
			return err
		}
	}

	mainGoPath := filepath.Join(tmpDir, "main.go")
	if err := os.WriteFile(mainGoPath, goSrc, 0o600); err != nil {
		return fmt.Errorf("write generated Go source: %w", err)
	}

	cmd := exec.Command("go", "build", "-trimpath", "-o", absOut, mainGoPath)
	cmd.Dir = tmpDir
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("go build failed: %w\n%s", err, string(out))
	}
	return nil
}

// symlinkFunc allows tests to simulate environments where os.Symlink fails
// (such as unprivileged Windows setups).
var symlinkFunc = os.Symlink

// stageModuleRootWorkspace creates a temporary `module fml` workspace in tmpDir
// that symlinks `<modRoot>/internal` so `go build` can import `fml/internal/*`
// without writing temporary files into a potentially read-only source tree.
func stageModuleRootWorkspace(tmpDir, modRoot string) error {
	goModBytes, err := os.ReadFile(filepath.Join(modRoot, "go.mod"))
	if err != nil {
		goModBytes = []byte("module fml\n\ngo 1.24\n")
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), goModBytes, 0o600); err != nil {
		return fmt.Errorf("write temp go.mod: %w", err)
	}
	if err := symlinkFunc(filepath.Join(modRoot, "internal"), filepath.Join(tmpDir, "internal")); err != nil {
		return fmt.Errorf("link fml internal packages: %w", err)
	}
	return nil
}

// copyModuleRootWorkspace copies go.mod and non-test Go source files under
// `<modRoot>/internal` into tmpDir as a fallback when os.Symlink is unavailable.
func copyModuleRootWorkspace(tmpDir, modRoot string) error {
	goModBytes, err := os.ReadFile(filepath.Join(modRoot, "go.mod"))
	if err != nil {
		goModBytes = []byte("module fml\n\ngo 1.24\n")
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), goModBytes, 0o600); err != nil {
		return fmt.Errorf("write temp go.mod: %w", err)
	}
	internalRoot := filepath.Join(modRoot, "internal")
	return filepath.WalkDir(internalRoot, func(srcPath string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		rel, err := filepath.Rel(modRoot, srcPath)
		if err != nil {
			return err
		}
		dstPath := filepath.Join(tmpDir, rel)
		if d.IsDir() {
			return os.MkdirAll(dstPath, 0o700)
		}
		if !strings.HasSuffix(d.Name(), ".go") || strings.HasSuffix(d.Name(), "_test.go") {
			return nil
		}
		data, err := os.ReadFile(srcPath)
		if err != nil {
			return err
		}
		return os.WriteFile(dstPath, data, 0o600)
	})
}

// stageEmbeddedRuntimeWorkspace extracts go.mod and non-test Go source files
// from the embedded runtime filesystem into tmpDir.
func stageEmbeddedRuntimeWorkspace(tmpDir string, fsys fs.FS) error {
	if fsys == nil {
		return errors.New("embedded runtime filesystem is nil")
	}
	wroteGoMod := false
	err := fs.WalkDir(fsys, ".", func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if path == "." {
			return nil
		}
		cleanPath := filepath.Clean(filepath.FromSlash(path))
		if strings.HasPrefix(cleanPath, "..") || filepath.IsAbs(cleanPath) {
			return fmt.Errorf("invalid embedded path %q", path)
		}
		dstPath := filepath.Join(tmpDir, cleanPath)
		if d.IsDir() {
			return os.MkdirAll(dstPath, 0o700)
		}
		if path == "go.mod" {
			wroteGoMod = true
		} else if !strings.HasSuffix(path, ".go") || strings.HasSuffix(path, "_test.go") {
			return nil
		}
		if err := os.MkdirAll(filepath.Dir(dstPath), 0o700); err != nil {
			return err
		}
		data, err := fs.ReadFile(fsys, path)
		if err != nil {
			return err
		}
		return os.WriteFile(dstPath, data, 0o600)
	})
	if err != nil {
		return fmt.Errorf("extract embedded fml runtime: %w", err)
	}
	if !wroteGoMod {
		if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte("module fml\n\ngo 1.24\n"), 0o600); err != nil {
			return fmt.Errorf("write temp go.mod: %w", err)
		}
	}
	return nil
}

func isFMLModuleDir(dir string) bool {
	if dir == "" {
		return false
	}
	b, err := os.ReadFile(filepath.Join(dir, "go.mod"))
	if err != nil {
		return false
	}
	for _, line := range strings.Split(string(b), "\n") {
		if strings.TrimSpace(line) == "module fml" {
			return true
		}
	}
	return false
}

func findModuleRoot() string {
	if root, err := resolveModuleRoot(); err == nil {
		return root
	}
	wd, _ := os.Getwd()
	return wd
}

func resolveModuleRoot() (string, error) {
	if envRoot := strings.TrimSpace(os.Getenv("FML_ROOT")); envRoot != "" {
		if abs, err := filepath.Abs(envRoot); err == nil && isFMLModuleDir(abs) {
			return abs, nil
		}
		return "", fmt.Errorf("FML_ROOT=%q does not contain the fml go.mod module", envRoot)
	}
	searchFrom := func(start string) string {
		if start == "" {
			return ""
		}
		dir := start
		for i := 0; i < 6; i++ {
			if isFMLModuleDir(dir) {
				if abs, err := filepath.Abs(dir); err == nil {
					return abs
				}
				return dir
			}
			parent := filepath.Dir(dir)
			if parent == dir {
				break
			}
			dir = parent
		}
		return ""
	}
	if _, file, _, ok := runtime.Caller(0); ok {
		if root := searchFrom(filepath.Dir(file)); root != "" {
			return root, nil
		}
	}
	if exe, err := os.Executable(); err == nil {
		if resolved, err := filepath.EvalSymlinks(exe); err == nil {
			exe = resolved
		}
		if root := searchFrom(filepath.Dir(exe)); root != "" {
			return root, nil
		}
	}
	if wd, err := os.Getwd(); err == nil {
		if root := searchFrom(wd); root != "" {
			return root, nil
		}
	}
	return "", fmt.Errorf("%w; run from the fml source tree or set FML_ROOT=/path/to/fml", errModuleRootNotFound)
}
