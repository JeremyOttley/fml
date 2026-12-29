package codegen

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
)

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
