package project

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFE19RejectsDuplicateTOMLKeysAndTables(t *testing.T) {
	t.Parallel()

	dupCases := []struct {
		name string
		src  string
	}{
		{
			name: "duplicate_key_in_table",
			src:  "[package]\nname = \"a\"\nname = \"b\"\n",
		},
		{
			name: "duplicate_top_level_key",
			src:  "a = 1\na = 2\n",
		},
		{
			name: "duplicate_dotted_key",
			src:  "a.b = 1\na.b = 2\n",
		},
		{
			name: "duplicate_inline_table_key",
			src:  "[dependencies]\nfoo = { path = \"../a\", path = \"../b\" }\n",
		},
		{
			name: "duplicate_table_header",
			src:  "[package]\nname = \"a\"\n[package]\nversion = \"0.2.0\"\n",
		},
		{
			name: "subtable_then_duplicate_key",
			src:  "[dependencies.foo]\npath = \"../foo\"\n[dependencies]\nfoo = \"../bar\"\n",
		},
		{
			name: "unterminated_quoted_key",
			src:  "\"unterminated = 1\n",
		},
		{
			name: "literal_string_inner_quote",
			src:  "a = 'foo' 'bar'\n",
		},
	}

	for _, tc := range dupCases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := parseTOML(tc.src); err == nil {
				t.Fatalf("expected parseTOML error for %s:\n%s", tc.name, tc.src)
			}
		})
	}
}

func TestFE19SurfacesManifestTypeAndParseErrors(t *testing.T) {
	t.Parallel()

	badManifests := []struct {
		name string
		src  string
	}{
		{"package_not_table", "package = \"bad\"\n"},
		{"build_not_table", "build = 123\n"},
		{"dependencies_not_table", "dependencies = \"bad\"\n"},
		{"package_name_not_string", "[package]\nname = 123\n"},
		{"build_output_not_string", "[build]\noutput = 42\n"},
		{"src_dirs_not_array", "[build]\nsrc_dirs = \"src\"\n"},
		{"src_dirs_non_string_element", "[build]\nsrc_dirs = [\"src\", 123]\n"},
		{"authors_non_string_element", "[package]\nauthors = [true]\n"},
		{"dep_path_not_string", "[dependencies]\nfoo = { path = 99 }\n"},
	}

	for _, tc := range badManifests {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseManifest([]byte(tc.src), "/workspace/app"); err == nil {
				t.Fatalf("expected ParseManifest error for %s:\n%s", tc.name, tc.src)
			}
		})
	}

	// Discover must surface manifest parse errors instead of swallowing them.
	tmp := t.TempDir()
	if err := os.WriteFile(filepath.Join(tmp, ManifestFilename), []byte("[unterminated\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := Discover(tmp); err == nil {
		t.Fatalf("expected Discover to return parse error for broken fml.toml")
	}
}

func TestFE19RejectsVersionOnlyDependencies(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name string
		src  string
	}{
		{"version_only_inline", "[dependencies]\nfoo = { version = \"1.2.3\" }\n"},
		{"version_only_subtable", "[dependencies.foo]\nversion = \"1.2.3\"\n"},
		{"empty_dep_table", "[dependencies]\nbar = {}\n"},
		{"empty_dep_string", "[dependencies]\nbaz = \"\"\n"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseManifest([]byte(tc.src), "/workspace/app"); err == nil {
				t.Fatalf("expected ParseManifest error for %s:\n%s", tc.name, tc.src)
			}
		})
	}

	// Direct struct construction must also fail in ResolvePaths (defense in depth).
	m := &Manifest{
		RootDir: "/workspace/app",
		Dependencies: map[string]Dependency{
			"regdep": {Name: "regdep", Version: "1.0.0"},
		},
	}
	if _, err := m.ResolvePaths(); err == nil {
		t.Fatalf("expected ResolvePaths to reject version-only dependency with no path")
	}

	// Valid path + version combination must still succeed.
	validSrc := "[dependencies]\nnetkit = { path = \"../netkit\", version = \"1.0.0\" }\n"
	if _, err := ParseManifest([]byte(validSrc), "/workspace/app"); err != nil {
		t.Fatalf("expected path+version dependency to succeed, got: %v", err)
	}
}

func TestFE19DeterministicDepDirsResolution(t *testing.T) {
	t.Parallel()

	tmp := t.TempDir()
	dirAlpha := filepath.Join(tmp, "alpha_upper")
	dirLower := filepath.Join(tmp, "alpha_lower")
	dirSnake := filepath.Join(tmp, "alpha_snake")
	for _, d := range []string{dirAlpha, dirLower, dirSnake} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(d, "Helper.fml"), []byte("let x = 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	depDirs := map[string][]string{
		"AlphaDep":  {dirAlpha},
		"alphadep":  {dirLower},
		"alpha_dep": {dirSnake},
	}

	// Non-exact query matching multiple keys via case-folding must resolve deterministically
	// every time (sorted key order: "AlphaDep" < "alphadep").
	want := filepath.Join(dirAlpha, "Helper.fml")
	for i := 0; i < 100; i++ {
		got, ok := ResolveModuleFile("ALPHADEP.Helper", "", nil, depDirs)
		if !ok || got != want {
			t.Fatalf("iter %d: expected deterministic match %q, got %q (ok=%v)", i, want, got, ok)
		}
	}

	// Exact key match should win deterministically over case-folded/snake_case matches.
	wantExact := filepath.Join(dirSnake, "Helper.fml")
	for i := 0; i < 50; i++ {
		got, ok := ResolveModuleFile("alpha_dep.Helper", "", nil, depDirs)
		if !ok || got != wantExact {
			t.Fatalf("iter %d: expected exact dep match %q, got %q (ok=%v)", i, wantExact, got, ok)
		}
	}
}

func TestFE19GuardsDepAndManifestPathsAgainstEscapes(t *testing.T) {
	t.Parallel()

	badCases := []struct {
		name string
		src  string
	}{
		{"abs_dep_path", "[dependencies]\nevil = \"/etc\"\n"},
		{"abs_dep_inline", "[dependencies]\nevil = { path = \"/tmp/evil\" }\n"},
		{"two_level_parent_dep", "[dependencies]\nevil = \"../../outside\"\n"},
		{"nested_parent_escape_dep", "[dependencies]\nevil = \"sub/../../../outside\"\n"},
		{"bare_parent_dep", "[dependencies]\nevil = \"..\"\n"},
		{"entry_escape", "[package]\nentry = \"../outside.fml\"\n"},
		{"entry_abs", "[package]\nentry = \"/etc/passwd\"\n"},
		{"output_escape", "[build]\noutput = \"../evil_bin\"\n"},
		{"output_abs", "[build]\noutput = \"/tmp/evil_bin\"\n"},
		{"src_dir_escape", "[build]\nsrc_dirs = [\"../outside\"]\n"},
		{"src_dir_abs", "[build]\nsrc_dirs = [\"/etc\"]\n"},
		{"dep_src_dir_escape", "[dependencies]\nsib = { path = \"../sib\", src_dirs = [\"../escape\"] }\n"},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseManifest([]byte(tc.src), "/workspace/app"); err == nil {
				t.Fatalf("expected ParseManifest to reject %s:\n%s", tc.name, tc.src)
			}
		})
	}

	// Valid bounded sibling dep and local vendor dep must succeed.
	goodSrc := `
[package]
name = "app"
entry = "src/main.fml"

[build]
src_dirs = ["src", "lib"]
output = "bin/app"

[dependencies]
sibling = "../sibling"
vendor = "./vendor/localdep"
`
	if _, err := ParseManifest([]byte(goodSrc), "/workspace/app"); err != nil {
		t.Fatalf("expected valid bounded paths to succeed, got: %v", err)
	}

	// Symlink escape: sibling symlink pointing outside workspace root must be rejected in ResolvePaths.
	tmp := t.TempDir()
	outsideDir := filepath.Join(tmp, "outside_secret")
	wsDir := filepath.Join(tmp, "workspace")
	appDir := filepath.Join(wsDir, "app")
	for _, d := range []string{outsideDir, filepath.Join(appDir, "src")} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Symlink(outsideDir, filepath.Join(wsDir, "sneaky")); err != nil {
		t.Skipf("symlink creation unsupported: %v", err)
	}
	if err := os.WriteFile(filepath.Join(appDir, ManifestFilename), []byte("[package]\nname = \"app\"\n[dependencies]\nsneaky = \"../sneaky\"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	m, err := Load(filepath.Join(appDir, ManifestFilename))
	if err != nil {
		t.Fatalf("Load failed: %v", err)
	}
	if _, err := m.ResolvePaths(); err == nil {
		t.Fatalf("expected ResolvePaths to reject dependency symlink escaping workspace root")
	}
}

func TestFE19InitProjectQuotesSpecialProjectNames(t *testing.T) {
	t.Parallel()

	names := []string{
		`my"quoted\app`,
		"line1\nline2",
		"bell\x07app",
		"100%rocket",
	}

	for _, name := range names {
		dir := t.TempDir()
		manifestPath, err := InitProject(dir, name)
		if err != nil {
			t.Fatalf("InitProject(%q) failed: %v", name, err)
		}

		rawManifest, err := os.ReadFile(manifestPath)
		if err != nil {
			t.Fatal(err)
		}
		if name == "bell\x07app" && !strings.Contains(string(rawManifest), `\u0007`) {
			t.Fatalf("InitProject(%q) expected TOML \\u0007 escape in fml.toml:\n%s", name, string(rawManifest))
		}
		if name == `my"quoted\app` && !strings.Contains(string(rawManifest), `name = "my\"quoted\\app"`) {
			t.Fatalf("InitProject(%q) did not properly quote name in fml.toml:\n%s", name, string(rawManifest))
		}

		loaded, err := Load(manifestPath)
		if err != nil {
			t.Fatalf("Load after InitProject(%q) failed: %v\nmanifest:\n%s", name, err, string(rawManifest))
		}
		if loaded.Package.Name != name {
			t.Fatalf("round-trip name mismatch: want %q, got %q", name, loaded.Package.Name)
		}

		mainSrc, err := os.ReadFile(filepath.Join(dir, "src", "main.fml"))
		if err != nil {
			t.Fatal(err)
		}
		// Ensure src/main.fml is a single valid printfn line with properly escaped string literal.
		lines := strings.Split(strings.TrimSuffix(string(mainSrc), "\n"), "\n")
		if len(lines) != 1 || !strings.HasPrefix(lines[0], `printfn "`) || !strings.HasSuffix(lines[0], `"`) {
			t.Fatalf("InitProject(%q) generated malformed src/main.fml:\n%s", name, string(mainSrc))
		}
	}
}
