package project

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func createDiamondWorkspace(t testing.TB, branches int) (*Manifest, string) {
	t.Helper()
	ws := t.TempDir()

	// Shared leaf dependency `shared` with its own fml.toml and src/
	sharedDir := filepath.Join(ws, "shared")
	sharedSrc := filepath.Join(sharedDir, "src")
	if err := os.MkdirAll(sharedSrc, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sharedDir, "fml.toml"), []byte("[package]\nname = \"shared\"\n[build]\nsrc_dirs = [\"src\"]\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sharedSrc, "lib.fml"), []byte("let sharedVal = 42\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sharedSrc, "snake_mod.fml"), []byte("let snakeVal = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Intermediate branches dep0..dep{branches-1}, each depending on `shared`
	var appDeps strings.Builder
	for i := 0; i < branches; i++ {
		depName := fmt.Sprintf("dep%d", i)
		depDir := filepath.Join(ws, depName)
		depSrc := filepath.Join(depDir, "src")
		if err := os.MkdirAll(depSrc, 0o755); err != nil {
			t.Fatal(err)
		}
		toml := fmt.Sprintf("[package]\nname = %q\n[build]\nsrc_dirs = [\"src\"]\n[dependencies]\nshared = { path = \"../shared\" }\n", depName)
		if err := os.WriteFile(filepath.Join(depDir, "fml.toml"), []byte(toml), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(depSrc, fmt.Sprintf("Mod%d.fml", i)), []byte("let v = 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&appDeps, "%s = { path = \"../%s\" }\n", depName, depName)
	}

	appDir := filepath.Join(ws, "app")
	appSrc := filepath.Join(appDir, "src")
	if err := os.MkdirAll(appSrc, 0o755); err != nil {
		t.Fatal(err)
	}
	appToml := fmt.Sprintf("[package]\nname = \"app\"\n[build]\nsrc_dirs = [\"src\"]\n[dependencies]\n%s", appDeps.String())
	appManifestPath := filepath.Join(appDir, "fml.toml")
	if err := os.WriteFile(appManifestPath, []byte(appToml), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(appSrc, "LocalHelper.fml"), []byte("let h = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	m, err := Load(appManifestPath)
	if err != nil {
		t.Fatalf("Load app manifest: %v", err)
	}
	return m, appSrc
}

func TestM5F03_ResolvePathsDiamondDedupAndModuleResolution(t *testing.T) {
	m, appSrc := createDiamondWorkspace(t, 6)
	paths, err := m.ResolvePaths()
	if err != nil {
		t.Fatalf("ResolvePaths failed: %v", err)
	}

	// Expected manifests: app + 6 branches + 1 shared = 8 unique manifests.
	if len(paths.Manifests) != 8 {
		t.Fatalf("expected 8 unique manifests in diamond graph, got %d: %v", len(paths.Manifests), paths.Manifests)
	}
	if len(paths.DepDirs["shared"]) < 2 {
		t.Fatalf("expected shared dep dirs (src + root), got %v", paths.DepDirs["shared"])
	}
	for i := 0; i < 6; i++ {
		depName := fmt.Sprintf("dep%d", i)
		if len(paths.DepDirs[depName]) < 2 {
			t.Fatalf("expected %s dep dirs, got %v", depName, paths.DepDirs[depName])
		}
	}

	// Verify single-segment exact, snake_case, dependency, and miss module resolution.
	if got, ok := ResolveModuleFile("LocalHelper", appSrc, paths.SearchDirs, paths.DepDirs); !ok || !strings.HasSuffix(got, "LocalHelper.fml") {
		t.Fatalf("expected LocalHelper.fml, got (%q, %v)", got, ok)
	}
	if got, ok := ResolveModuleFile("SnakeMod", appSrc, paths.SearchDirs, paths.DepDirs); !ok || !strings.HasSuffix(got, "snake_mod.fml") {
		t.Fatalf("expected snake_mod.fml, got (%q, %v)", got, ok)
	}
	if got, ok := ResolveModuleFile("shared", appSrc, paths.SearchDirs, paths.DepDirs); !ok || !strings.HasSuffix(got, filepath.Join("shared", "src", "lib.fml")) {
		t.Fatalf("expected shared/src/lib.fml, got (%q, %v)", got, ok)
	}
	if got, ok := ResolveModuleFile("dep0.Mod0", appSrc, paths.SearchDirs, paths.DepDirs); !ok || !strings.HasSuffix(got, "Mod0.fml") {
		t.Fatalf("expected Mod0.fml, got (%q, %v)", got, ok)
	}
	if _, ok := ResolveModuleFile("NonExistentModule", appSrc, paths.SearchDirs, paths.DepDirs); ok {
		t.Fatalf("expected miss for NonExistentModule")
	}
}

func BenchmarkResolvePathsDiamond(b *testing.B) {
	m, _ := createDiamondWorkspace(b, 8)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := m.ResolvePaths(); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkResolveModuleFile(b *testing.B) {
	m, appSrc := createDiamondWorkspace(b, 4)
	paths, err := m.ResolvePaths()
	if err != nil {
		b.Fatal(err)
	}
	b.Run("ExactHit", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, ok := ResolveModuleFile("LocalHelper", appSrc, paths.SearchDirs, paths.DepDirs); !ok {
				b.Fatal("expected hit")
			}
		}
	})
	b.Run("SnakeCaseHit", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, ok := ResolveModuleFile("SnakeMod", appSrc, paths.SearchDirs, paths.DepDirs); !ok {
				b.Fatal("expected hit")
			}
		}
	})
	b.Run("Miss", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, ok := ResolveModuleFile("MissingMod", appSrc, paths.SearchDirs, paths.DepDirs); ok {
				b.Fatal("expected miss")
			}
		}
	})
}
