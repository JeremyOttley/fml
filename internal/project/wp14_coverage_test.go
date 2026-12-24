package project

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// TestWP14_TOMLParserMalformedAndEscaped covers malformed TOML inputs, quoted/escaped
// keys and strings, inline tables, arrays, and splitTOMLComma edge cases.
func TestWP14_TOMLParserMalformedAndEscaped(t *testing.T) {
	t.Parallel()

	// Valid rich TOML exercising escaped strings, literal strings, quoted keys,
	// dotted inline table keys, nested arrays/tables, booleans, ints/floats with underscores.
	validTOML := `
"a\"b".c = "line1\nline2\t\"quoted\"\\"
'k=1'.'k,2' = 'raw=val,still#lit'
empty_arr = []
empty_tbl = {}
bool_t = true
bool_f = false
big_int = 1_000_000
pi_val = 3.14_15
nested_arr = [[1, 2], ["a,b", 'c,d', "e\"f"]]
trailing = [1, 2, ]
inline = { a.b = "x,y", c = 'z,w', d = [1, 2], e = { f = "g\"h" }, }
`
	doc, err := parseTOML(validTOML)
	if err != nil {
		t.Fatalf("parseTOML valid rich failed: %v", err)
	}
	if doc["bool_t"] != true || doc["bool_f"] != false {
		t.Errorf("unexpected bools: %v, %v", doc["bool_t"], doc["bool_f"])
	}
	if doc["big_int"] != int64(1000000) {
		t.Errorf("big_int = %v", doc["big_int"])
	}
	if arr, ok := doc["nested_arr"].([]any); !ok || len(arr) != 2 {
		t.Errorf("nested_arr = %#v", doc["nested_arr"])
	}
	if inl, ok := doc["inline"].(map[string]any); !ok || inl["c"] != "z,w" {
		t.Errorf("inline = %#v", doc["inline"])
	}

	malformed := []struct {
		name string
		src  string
	}{
		{"unterminated_table_header", "[package\nname = \"a\""},
		{"empty_table_header", "[]\n"},
		{"bad_table_key", "[\"unterm]\n"},
		{"duplicate_table", "[package]\nname = \"a\"\n[package]\nversion = \"1\"\n"},
		{"table_conflicts_scalar", "a = 1\n[a]\nb = 2\n"},
		{"missing_equals", "just_a_key\n"},
		{"unclosed_array", "a = [1, 2\n"},
		{"unclosed_inline_table", "a = { x = 1\n"},
		{"empty_key_segment", "a..b = 1\n"},
		{"empty_trailing_key", "a. = 1\n"},
		{"unterminated_basic_key", "\"abc = 1\n"},
		{"unterminated_literal_key", "'abc = 1\n"},
		{"empty_value", "a = \n"},
		{"unterminated_basic_string", "a = \"hello\n"},
		{"invalid_basic_escape", "a = \"\\q\"\n"},
		{"unterminated_literal_string", "a = 'hello\n"},
		{"literal_string_extra_quote", "a = 'a'b'\n"},
		{"invalid_array_elem", "a = [bad_ident]\n"},
		{"inline_missing_eq", "a = { bad }\n"},
		{"inline_bad_key", "a = { a..b = 1 }\n"},
		{"inline_bad_val", "a = { k = bad_val }\n"},
		{"inline_dup_key", "a = { k = 1, k = 2 }\n"},
		{"inline_table_conflict", "a = { k = 1, k.sub = 2 }\n"},
		{"dotted_key_conflict", "a = 1\na.b = 2\n"},
		{"duplicate_key", "a = 1\na = 2\n"},
		{"invalid_bare_value", "a = nope\n"},
	}
	for _, tc := range malformed {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if _, err := parseTOML(tc.src); err == nil {
				t.Errorf("parseTOML(%s) unexpectedly succeeded", tc.name)
			}
		})
	}

	// Direct parseTOMLValue unterminated array/inline table checks
	if _, err := parseTOMLValue("[1, 2"); err == nil {
		t.Errorf("expected error for unterminated array")
	}
	if _, err := parseTOMLValue("{ a = 1"); err == nil {
		t.Errorf("expected error for unterminated inline table")
	}
}

// TestWP14_ParseManifestAndPathValidation covers Manifest validation errors,
// dependency path rules, EntryPath/OutputPath fallbacks, Discover, Load, and ResolvePaths.
func TestWP14_ParseManifestAndPathValidation(t *testing.T) {
	t.Parallel()

	root := t.TempDir()

	badManifests := []struct {
		name string
		src  string
	}{
		{"package_not_table", "package = \"bad\"\n"},
		{"package_name_int", "[package]\nname = 123\n"},
		{"package_version_int", "[package]\nversion = 123\n"},
		{"package_entry_int", "[package]\nentry = 123\n"},
		{"package_desc_int", "[package]\ndescription = 123\n"},
		{"package_authors_str", "[package]\nauthors = \"alice\"\n"},
		{"package_authors_elem_int", "[package]\nauthors = [1]\n"},
		{"package_src_dirs_str", "[package]\nsrc_dirs = \"src\"\n"},
		{"build_not_table", "build = 1\n"},
		{"build_entry_int", "[build]\nentry = 1\n"},
		{"build_output_int", "[build]\noutput = 1\n"},
		{"build_src_dirs_int", "[build]\nsrc_dirs = 1\n"},
		{"top_src_dirs_int", "src_dirs = 1\n"},
		{"build_entry_escapes", "[build]\nentry = \"../escape.fml\"\n"},
		{"build_output_escapes", "[build]\noutput = \"../out\"\n"},
		{"src_dirs_escapes", "[build]\nsrc_dirs = [\"../outside\"]\n"},
		{"deps_not_table", "dependencies = \"bad\"\n"},
		{"dep_invalid_type", "[dependencies]\nfoo = 123\n"},
		{"dep_path_int", "[dependencies]\nfoo = { path = 123 }\n"},
		{"dep_version_int", "[dependencies]\nfoo = { path = \"lib\", version = 1 }\n"},
		{"dep_src_dirs_int", "[dependencies]\nfoo = { path = \"lib\", src_dirs = 1 }\n"},
		{"dep_src_int", "[dependencies]\nfoo = { path = \"lib\", src = 1 }\n"},
		{"dep_version_no_path", "[dependencies]\nfoo = { version = \"1.0.0\" }\n"},
		{"dep_empty_path", "[dependencies]\nfoo = { path = \"\" }\n"},
		{"dep_src_dirs_escapes", "[dependencies]\nfoo = { path = \"lib\", src_dirs = [\"../bad\"] }\n"},
		{"dep_parent_only", "[dependencies]\nfoo = \"..\"\n"},
		{"dep_too_deep", "[dependencies]\nfoo = \"../../outside\"\n"},
		{"dep_abs_path", "[dependencies]\nfoo = \"/etc/passwd\"\n"},
	}
	for _, tc := range badManifests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if _, err := ParseManifest([]byte(tc.src), root); err == nil {
				t.Errorf("ParseManifest(%s) unexpectedly succeeded", tc.name)
			}
		})
	}

	// Valid manifest with package.src_dirs, top-level src_dirs, dep.src
	m, err := ParseManifest([]byte("src_dirs = [\"app\"]\n[dependencies]\nhelper = { path = \"vendor/helper\", src = \"lib\" }\n"), root)
	if err != nil {
		t.Fatalf("ParseManifest valid failed: %v", err)
	}
	if len(m.Build.SrcDirs) != 1 || m.Build.SrcDirs[0] != "app" {
		t.Errorf("unexpected SrcDirs: %v", m.Build.SrcDirs)
	}
	if dep := m.Dependencies["helper"]; len(dep.SrcDirs) != 1 || dep.SrcDirs[0] != "lib" {
		t.Errorf("unexpected helper dep: %+v", dep)
	}

	// validateWithinRoot, validateDepPath, workspaceRootFor edge cases
	if _, err := validateWithinRoot(root, "a\x00b", "field"); err == nil {
		t.Errorf("expected error for NUL in validateWithinRoot")
	}
	if rel, err := validateWithinRoot("", "src/main.fml", "field"); err != nil || rel != filepath.FromSlash("src/main.fml") {
		t.Errorf("validateWithinRoot empty rootDir = (%q, %v)", rel, err)
	}
	if _, err := validateDepPath(root, "", "a\x00b", "d", false); err == nil {
		t.Errorf("expected error for NUL in validateDepPath")
	}
	if rel, err := validateDepPath("", "", "lib/a", "d", false); err != nil || rel != filepath.FromSlash("lib/a") {
		t.Errorf("validateDepPath empty baseRoot = (%q, %v)", rel, err)
	}
	if ws := workspaceRootFor(""); ws != "" {
		t.Errorf("workspaceRootFor(\"\") = %q", ws)
	}
	if ws := workspaceRootFor(string(filepath.Separator)); ws != string(filepath.Separator) {
		t.Errorf("workspaceRootFor(/) = %q", ws)
	}

	// EntryPath and OutputPath edge cases
	var nilM *Manifest
	if _, err := nilM.EntryPath(); err == nil {
		t.Errorf("expected error for nil Manifest.EntryPath")
	}
	if out := nilM.OutputPath(); out != "fml-out" {
		t.Errorf("nil OutputPath = %q, want fml-out", out)
	}
	if rp, err := nilM.ResolvePaths(); err != nil || rp == nil || len(rp.SearchDirs) != 0 {
		t.Errorf("nil Manifest.ResolvePaths = (%+v, %v)", rp, err)
	}

	// Fallback to root main.fml, then missing entry error
	epDir := t.TempDir()
	mNoEntry := &Manifest{RootDir: epDir, ManifestPath: filepath.Join(epDir, "fml.toml"), Build: BuildConfig{SrcDirs: []string{"src"}}}
	if _, err := mNoEntry.EntryPath(); err == nil {
		t.Errorf("expected error when no main.fml exists")
	}
	if err := os.WriteFile(filepath.Join(epDir, "main.fml"), []byte("1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if got, err := mNoEntry.EntryPath(); err != nil || got != filepath.Join(epDir, "main.fml") {
		t.Errorf("EntryPath root fallback = (%q, %v)", got, err)
	}
	// Bad src_dirs in EntryPath
	mBadSD := &Manifest{RootDir: epDir, Build: BuildConfig{SrcDirs: []string{"../escape"}}}
	if _, err := mBadSD.EntryPath(); err == nil {
		t.Errorf("expected error for escaping src_dirs in EntryPath")
	}
	// OutputPath with bad package name fallback
	mBadName := &Manifest{RootDir: epDir, Package: PackageConfig{Name: "../bad"}}
	if got := mBadName.OutputPath(); got != filepath.Join(epDir, "fml-out") {
		t.Errorf("OutputPath bad name = %q", got)
	}

	// Discover & Load error paths
	if found, err := Discover(""); err != nil || found != nil {
		t.Errorf("Discover(\"\") = (%v, %v)", found, err)
	}
	if _, err := Load(filepath.Join(root, "does-not-exist.toml")); err == nil {
		t.Errorf("expected error for missing Load")
	}
	badTomlPath := filepath.Join(root, "bad.toml")
	if err := os.WriteFile(badTomlPath, []byte("[unclosed"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := Load(badTomlPath); err == nil {
		t.Errorf("expected error for malformed Load")
	}
	// Discover from non-existent file path inside a valid project dir
	projDir := t.TempDir()
	if _, err := InitProject(projDir, "projdemo"); err != nil {
		t.Fatalf("InitProject: %v", err)
	}
	if disc, err := Discover(filepath.Join(projDir, "nonexistent.fml")); err != nil || disc == nil {
		t.Errorf("Discover from missing .fml inside project = (%v, %v)", disc, err)
	}

	// ResolvePaths with symlink escaping workspace root & cyclic transitive deps
	if runtime.GOOS != "windows" {
		ws := t.TempDir()
		outside := t.TempDir()
		appDir := filepath.Join(ws, "app")
		if err := os.MkdirAll(appDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(outside, filepath.Join(appDir, "escaped_dep")); err != nil {
			t.Fatal(err)
		}
		mSym, err := ParseManifest([]byte("[dependencies]\nesc = \"escaped_dep\"\n"), appDir)
		if err != nil {
			t.Fatalf("ParseManifest symlink dep: %v", err)
		}
		if _, err := mSym.ResolvePaths(); err == nil || !strings.Contains(err.Error(), "symlink") {
			t.Errorf("expected symlink escape error in ResolvePaths, got %v", err)
		}

		// Transitive cyclic deps (depA -> depB -> depA) and dep without fml.toml
		depA := filepath.Join(ws, "dep_a")
		depB := filepath.Join(ws, "dep_b")
		depPlain := filepath.Join(ws, "dep_plain")
		_ = os.MkdirAll(filepath.Join(depA, "src"), 0o755)
		_ = os.MkdirAll(filepath.Join(depB, "src"), 0o755)
		_ = os.MkdirAll(depPlain, 0o755)
		_ = os.WriteFile(filepath.Join(depA, "fml.toml"), []byte("[package]\nname = \"dep_a\"\n[dependencies]\ndep_b = \"../dep_b\"\n"), 0o644)
		_ = os.WriteFile(filepath.Join(depB, "fml.toml"), []byte("[package]\nname = \"dep_b\"\n[dependencies]\ndep_a = \"../dep_a\"\n"), 0o644)
		_ = os.WriteFile(filepath.Join(depPlain, "mod_x.fml"), []byte("let x = 1\n"), 0o644)
		appCyclic := filepath.Join(ws, "app_cyclic")
		_ = os.MkdirAll(filepath.Join(appCyclic, "src"), 0o755)
		mCyc, err := ParseManifest([]byte("[package]\nname = \"app_cyclic\"\n[dependencies]\ndep_a = \"../dep_a\"\ndep_plain = \"../dep_plain\"\n"), appCyclic)
		if err != nil {
			t.Fatalf("ParseManifest cyclic: %v", err)
		}
		rp, err := mCyc.ResolvePaths()
		if err != nil {
			t.Fatalf("ResolvePaths cyclic failed: %v", err)
		}
		if _, ok := rp.DepDirs["dep_plain"]; !ok {
			t.Errorf("expected dep_plain in DepDirs")
		}
		if f, ok := ResolveModuleFile("DepPlain.ModX", appCyclic, rp.SearchDirs, rp.DepDirs); !ok || !strings.HasSuffix(f, "mod_x.fml") {
			t.Errorf("ResolveModuleFile(DepPlain.ModX) = (%q, %v)", f, ok)
		}
		if _, ok := ResolveModuleFile("", appCyclic, rp.SearchDirs, rp.DepDirs); ok {
			t.Errorf("expected false for empty module name")
		}
	}
}

// TestWP14_InitProjectAndQuoting covers InitProject error paths, empty name default,
// existing main.fml preservation, and quoteTOMLString/quoteFMLString control escapes.
func TestWP14_InitProjectAndQuoting(t *testing.T) {
	t.Parallel()

	// 1. quoteTOMLString and quoteFMLString with all special & control characters
	special := "a\\b\"c\bd\te\nf\fg\rh\x01\x7fi"
	qToml := quoteTOMLString(special)
	for _, want := range []string{`\\`, `\"`, `\b`, `\t`, `\n`, `\f`, `\r`, `\u0001`, `\u007F`} {
		if !strings.Contains(qToml, want) {
			t.Errorf("quoteTOMLString missing %q in %s", want, qToml)
		}
	}
	qFML := quoteFMLString(special)
	for _, want := range []string{`\\`, `\"`, `\n`, `\r`, `\t`} {
		if !strings.Contains(qFML, want) {
			t.Errorf("quoteFMLString missing %q in %s", want, qFML)
		}
	}

	// 2. InitProject with empty name defaults to dir basename, and second call fails (already exists)
	dir := t.TempDir()
	mp, err := InitProject(dir, "")
	if err != nil {
		t.Fatalf("InitProject empty name failed: %v", err)
	}
	if !strings.HasSuffix(mp, ManifestFilename) {
		t.Errorf("unexpected manifest path: %s", mp)
	}
	if _, err := InitProject(dir, "again"); err == nil {
		t.Errorf("expected error when fml.toml already exists")
	}

	// 3. InitProject when dir is an existing regular file -> MkdirAll error
	blocker := filepath.Join(t.TempDir(), "not_a_dir")
	if err := os.WriteFile(blocker, []byte("x"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := InitProject(blocker, "x"); err == nil {
		t.Errorf("expected error when InitProject target is a file")
	}

	// 4. InitProject preserves pre-existing src/main.fml
	preDir := t.TempDir()
	if err := os.MkdirAll(filepath.Join(preDir, "src"), 0o755); err != nil {
		t.Fatal(err)
	}
	existingMain := filepath.Join(preDir, "src", "main.fml")
	if err := os.WriteFile(existingMain, []byte("// custom\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := InitProject(preDir, "pre%name"); err != nil {
		t.Fatalf("InitProject pre-existing main failed: %v", err)
	}
	b, _ := os.ReadFile(existingMain)
	if string(b) != "// custom\n" {
		t.Errorf("InitProject overwrote existing src/main.fml: %q", string(b))
	}
}
