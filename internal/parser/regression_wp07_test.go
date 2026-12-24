package parser

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFE05_CircularImportErrors(t *testing.T) {
	t.Parallel()

	t.Run("direct_self_import", func(t *testing.T) {
		dir := t.TempDir()
		aPath := filepath.Join(dir, "A.fml")
		if err := os.WriteFile(aPath, []byte("open A\nlet x = 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		_, _, err := ParseFile(aPath, nil)
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), "circular") {
			t.Fatalf("expected circular import error for self-import A -> A, got: %v", err)
		}
	})

	t.Run("mutual_cycle_from_root", func(t *testing.T) {
		dir := t.TempDir()
		aPath := filepath.Join(dir, "A.fml")
		bPath := filepath.Join(dir, "B.fml")
		if err := os.WriteFile(aPath, []byte("open B\nlet a = 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(bPath, []byte("open A\nlet b = 2\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		_, _, err := ParseFile(aPath, nil)
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), "circular") {
			t.Fatalf("expected circular import error for A -> B -> A, got: %v", err)
		}
	})

	t.Run("indirect_cycle_via_main", func(t *testing.T) {
		dir := t.TempDir()
		mainPath := filepath.Join(dir, "main.fml")
		aPath := filepath.Join(dir, "A.fml")
		bPath := filepath.Join(dir, "B.fml")
		if err := os.WriteFile(mainPath, []byte("open A\nlet res = a\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(aPath, []byte("open B\nlet a = 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(bPath, []byte("open A\nlet b = 2\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		_, _, err := ParseFile(mainPath, nil)
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), "circular") {
			t.Fatalf("expected circular import error for main -> A -> B -> A, got: %v", err)
		}
	})

	t.Run("dotted_self_cycle_via_unqualified_name", func(t *testing.T) {
		dir := t.TempDir()
		subDir := filepath.Join(dir, "Sub")
		if err := os.MkdirAll(subDir, 0o755); err != nil {
			t.Fatal(err)
		}
		mainPath := filepath.Join(dir, "main.fml")
		aPath := filepath.Join(subDir, "A.fml")
		if err := os.WriteFile(mainPath, []byte("open Sub.A\nlet x = 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(aPath, []byte("open A\nlet a = 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		_, _, err := ParseFile(mainPath, nil)
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), "circular") {
			t.Fatalf("expected circular import error for main -> Sub.A -> A, got: %v", err)
		}
	})
}

func TestFE05_DiamondAndDottedImportsAllowed(t *testing.T) {
	t.Parallel()

	t.Run("diamond_import", func(t *testing.T) {
		dir := t.TempDir()
		commonPath := filepath.Join(dir, "Common.fml")
		aPath := filepath.Join(dir, "A.fml")
		bPath := filepath.Join(dir, "B.fml")
		mainPath := filepath.Join(dir, "main.fml")
		if err := os.WriteFile(commonPath, []byte("let c = 10\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(aPath, []byte("open Common\nlet a = c + 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(bPath, []byte("open Common\nlet b = c + 2\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(mainPath, []byte("open A\nopen B\nlet res = a + b\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if _, _, err := ParseFile(mainPath, nil); err != nil {
			t.Fatalf("diamond import should succeed, got: %v", err)
		}
	})

	t.Run("dotted_import_from_subdir", func(t *testing.T) {
		dir := t.TempDir()
		subDir := filepath.Join(dir, "Sub")
		if err := os.MkdirAll(subDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(subDir, "B.fml"), []byte("let bv = 2\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(subDir, "A.fml"), []byte("open Sub.B\nlet av = bv + 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		mainPath := filepath.Join(dir, "main.fml")
		if err := os.WriteFile(mainPath, []byte("open Sub.A\nlet res = av\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if _, _, err := ParseFile(mainPath, nil); err != nil {
			t.Fatalf("dotted import from subdir should succeed, got: %v", err)
		}
	})
}
