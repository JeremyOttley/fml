package project

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestParseTOMLAndManifest(t *testing.T) {
	t.Parallel()
	src := `
# Project manifest
[package]
name = "demo-app"
version = "0.2.0"
entry = "src/main.fml"
description = 'Literal string with # hash'
authors = [
    "Alice",
    "Bob",
]

[build]
src_dirs = ["src", "lib"]
output = "bin/demo-app"

[dependencies]
mathlib = "../mathlib"
netkit = { path = "../netkit", src = "pkg", version = "1.0.0" }

[dependencies.extra]
path = "../extra"
src_dirs = ["sources"]
enabled = true
retries = 3_000
ratio = 1.5
`
	m, err := ParseManifest([]byte(src), "/workspace/demo-app")
	if err != nil {
		t.Fatalf("ParseManifest failed: %v", err)
	}
	if m.Package.Name != "demo-app" || m.Package.Version != "0.2.0" || m.Package.Entry != "src/main.fml" {
		t.Fatalf("unexpected package config: %+v", m.Package)
	}
	if m.Package.Description != "Literal string with # hash" || len(m.Package.Authors) != 2 {
		t.Fatalf("unexpected description/authors: %+v", m.Package)
	}
	if len(m.Build.SrcDirs) != 2 || m.Build.SrcDirs[0] != "src" || m.Build.SrcDirs[1] != "lib" {
		t.Fatalf("unexpected src_dirs: %+v", m.Build.SrcDirs)
	}
	if m.Build.Output != "bin/demo-app" {
		t.Fatalf("unexpected build.output: %q", m.Build.Output)
	}
	if d := m.Dependencies["mathlib"]; d.Path != "../mathlib" {
		t.Fatalf("unexpected mathlib dep: %+v", d)
	}
	if d := m.Dependencies["netkit"]; d.Path != "../netkit" || len(d.SrcDirs) != 1 || d.SrcDirs[0] != "pkg" || d.Version != "1.0.0" {
		t.Fatalf("unexpected netkit dep: %+v", d)
	}
	if d := m.Dependencies["extra"]; d.Path != "../extra" || len(d.SrcDirs) != 1 || d.SrcDirs[0] != "sources" {
		t.Fatalf("unexpected extra dep: %+v", d)
	}
	entry, err := m.EntryPath()
	if err != nil || entry != filepath.Join("/workspace/demo-app", "src", "main.fml") {
		t.Fatalf("unexpected EntryPath: %q err=%v", entry, err)
	}
	if out := m.OutputPath(); out != filepath.Join("/workspace/demo-app", "bin", "demo-app") {
		t.Fatalf("unexpected OutputPath: %q", out)
	}
}

func TestParseTOMLErrorsAndDefaults(t *testing.T) {
	t.Parallel()
	// Defaults when minimal manifest provided.
	m, err := ParseManifest([]byte("src_dirs = [\"app\"]\n[build]\nentry = \"app/boot.fml\"\n"), "/tmp/myproj")
	if err != nil {
		t.Fatalf("minimal manifest failed: %v", err)
	}
	if m.Package.Name != "myproj" || m.Package.Version != "0.1.0" {
		t.Fatalf("unexpected defaults: %+v", m.Package)
	}
	if len(m.Build.SrcDirs) != 1 || m.Build.SrcDirs[0] != "app" {
		t.Fatalf("expected top-level src_dirs fallback, got %+v", m.Build.SrcDirs)
	}
	if out := m.OutputPath(); out != filepath.Join("/tmp/myproj", "myproj") {
		t.Fatalf("unexpected default OutputPath: %q", out)
	}

	// Dotted keys and quoted keys + inline tables with nested keys + false bool.
	doc, err := parseTOML(`
"dotted.key".sub = "val"
'lit'.flag = false
empty_arr = []
empty_tbl = {}
nested = { a.b = "ok", list = ["x", "y"] }
`)
	if err != nil {
		t.Fatalf("dotted/quoted TOML failed: %v", err)
	}
	if doc["empty_arr"] == nil || doc["empty_tbl"] == nil {
		t.Fatalf("expected empty array/table parsed: %+v", doc)
	}

	badInputs := []string{
		"[unterminated",
		"[]",
		"no_equals_line",
		"arr = [1, 2",
		"bad_str = \"unterminated",
		"bad_lit = 'unterminated",
		"bad_val = @@@",
		"a = 1\n[a]\nb = 2",
		"tbl = { badentry }",
		"k = \"bad \\q escape\"",
		"[a..b]",
		"a = ",
	}
	for _, in := range badInputs {
		if _, err := parseTOML(in); err == nil {
			t.Fatalf("expected parseTOML error for %q", in)
		}
	}
	if _, err := ParseManifest([]byte("[dependencies]\nbad = 123\n"), "/tmp"); err == nil {
		t.Fatalf("expected invalid dependency type error")
	}
	var nilM *Manifest
	if _, err := nilM.EntryPath(); err == nil {
		t.Fatalf("expected error for nil manifest EntryPath")
	}
	if nilM.OutputPath() != "fml-out" {
		t.Fatalf("unexpected nil manifest OutputPath")
	}
	if paths, err := nilM.ResolvePaths(); err != nil || len(paths.SearchDirs) != 0 {
		t.Fatalf("unexpected nil ResolvePaths: %+v err=%v", paths, err)
	}
}

func TestDiscoverResolveTransitiveAndInit(t *testing.T) {
	t.Parallel()
	tmp := t.TempDir()

	// Create transitive dependency: corelib -> mathlib -> app
	coreDir := filepath.Join(tmp, "corelib")
	mathDir := filepath.Join(tmp, "mathlib")
	rawDepDir := filepath.Join(tmp, "rawdep")
	appDir := filepath.Join(tmp, "app")

	for _, d := range []string{
		filepath.Join(coreDir, "src"),
		filepath.Join(mathDir, "src", "Ops"),
		filepath.Join(rawDepDir, "src"),
		filepath.Join(appDir, "src", "Sub"),
		filepath.Join(appDir, "lib"),
	} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}

	// corelib has fml.toml with circular back-edge to mathlib to test cycle detection.
	if err := os.WriteFile(filepath.Join(coreDir, ManifestFilename), []byte(`
[package]
name = "corelib"
[dependencies]
mathlib = "../mathlib"
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(coreDir, "src", "lib.fml"), []byte("let coreVal = 100\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	if err := os.WriteFile(filepath.Join(mathDir, ManifestFilename), []byte(`
[package]
name = "mathlib"
[build]
src_dirs = ["src"]
[dependencies]
corelib = { path = "../corelib" }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(mathDir, "src", "Ops", "Adder.fml"), []byte("let add2 x = x + 2\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	// rawdep has no fml.toml, just src/raw_helper.fml
	if err := os.WriteFile(filepath.Join(rawDepDir, "src", "raw_helper.fml"), []byte("let rawK = 7\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	// app manifest
	if err := os.WriteFile(filepath.Join(appDir, ManifestFilename), []byte(`
[package]
name = "app"
src_dirs = ["src", "lib"]

[dependencies]
mathlib = "../mathlib"
rawdep = { path = "../rawdep" }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	mainFile := filepath.Join(appDir, "src", "main.fml")
	if err := os.WriteFile(mainFile, []byte("1\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(appDir, "lib", "Utils.fml"), []byte("let u = 1\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	// Discover from nested subdirectory file.
	m, err := Discover(filepath.Join(appDir, "src", "Sub", "nested.fml"))
	if err != nil || m == nil {
		t.Fatalf("Discover failed: m=%v err=%v", m, err)
	}
	if m.Package.Name != "app" {
		t.Fatalf("expected app manifest, got %q", m.Package.Name)
	}
	entry, err := m.EntryPath()
	if err != nil || entry != mainFile {
		t.Fatalf("expected fallback EntryPath %q, got %q err=%v", mainFile, entry, err)
	}

	paths, err := m.ResolvePaths()
	if err != nil {
		t.Fatalf("ResolvePaths failed: %v", err)
	}

	// Resolve from project lib root
	if got, ok := ResolveModuleFile("Utils", filepath.Join(appDir, "src"), paths.SearchDirs, paths.DepDirs); !ok || !strings.HasSuffix(got, filepath.Join("lib", "Utils.fml")) {
		t.Fatalf("expected Utils.fml from lib root, got %q ok=%v", got, ok)
	}
	// Resolve via named dependency prefix `Mathlib.Ops.Adder`
	if got, ok := ResolveModuleFile("Mathlib.Ops.Adder", filepath.Join(appDir, "src"), paths.SearchDirs, paths.DepDirs); !ok || !strings.HasSuffix(got, filepath.Join("Ops", "Adder.fml")) {
		t.Fatalf("expected Adder.fml via dep prefix, got %q ok=%v", got, ok)
	}
	// Resolve via transitive dependency package entry `Corelib` -> `src/lib.fml`
	if got, ok := ResolveModuleFile("Corelib", filepath.Join(appDir, "src"), paths.SearchDirs, paths.DepDirs); !ok || !strings.HasSuffix(got, filepath.Join("corelib", "src", "lib.fml")) {
		t.Fatalf("expected corelib/src/lib.fml, got %q ok=%v", got, ok)
	}
	// Resolve raw dependency without manifest via snake_case `RawHelper`
	if got, ok := ResolveModuleFile("RawHelper", filepath.Join(appDir, "src"), paths.SearchDirs, paths.DepDirs); !ok || !strings.HasSuffix(got, "raw_helper.fml") {
		t.Fatalf("expected raw_helper.fml, got %q ok=%v", got, ok)
	}
	// Missing module returns false
	if _, ok := ResolveModuleFile("NoSuchMod", filepath.Join(appDir, "src"), paths.SearchDirs, paths.DepDirs); ok {
		t.Fatalf("expected false for missing module")
	}
	if _, ok := ResolveModuleFile("", filepath.Join(appDir, "src"), paths.SearchDirs, paths.DepDirs); ok {
		t.Fatalf("expected false for empty module name")
	}

	// Test InitProject scaffolding and duplicate guard.
	initDir := filepath.Join(tmp, "fresh_proj")
	if err := os.MkdirAll(initDir, 0o755); err != nil {
		t.Fatal(err)
	}
	mPath, err := InitProject(initDir, "fresh_app")
	if err != nil {
		t.Fatalf("InitProject failed: %v", err)
	}
	if _, err := InitProject(initDir, "fresh_app"); err == nil {
		t.Fatalf("expected error on duplicate InitProject")
	}
	loaded, err := Load(mPath)
	if err != nil || loaded.Package.Name != "fresh_app" {
		t.Fatalf("Load initialized manifest failed: %+v err=%v", loaded, err)
	}
	// Discover with empty path returns nil, nil
	if dm, err := Discover(""); err != nil || dm != nil {
		t.Fatalf("expected nil, nil for empty Discover, got %v, %v", dm, err)
	}
}
