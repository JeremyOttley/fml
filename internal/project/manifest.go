// Package project implements zero-dependency fml.toml manifest discovery,
// TOML parsing, source-root configuration, and multi-file / path-dependency
// module resolution for FML projects.
package project

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

// ManifestFilename is the canonical project manifest file name.
const ManifestFilename = "fml.toml"

// PackageConfig represents the [package] section of fml.toml.
type PackageConfig struct {
	Name        string
	Version     string
	Entry       string
	Description string
	Authors     []string
}

// BuildConfig represents the [build] section of fml.toml.
type BuildConfig struct {
	Entry   string
	Output  string
	SrcDirs []string
}

// Dependency represents an entry under [dependencies] in fml.toml.
type Dependency struct {
	Name    string
	Path    string
	Version string
	SrcDirs []string
}

// Manifest represents a parsed fml.toml project configuration.
type Manifest struct {
	RootDir      string
	ManifestPath string
	Package      PackageConfig
	Build        BuildConfig
	Dependencies map[string]Dependency
}

// Discover walks upward from startPath (a file or directory) to locate the
// nearest fml.toml manifest. Returns (nil, nil) when no manifest exists.
func Discover(startPath string) (*Manifest, error) {
	if startPath == "" {
		return nil, nil
	}
	abs, err := filepath.Abs(startPath)
	if err != nil {
		return nil, err
	}
	dir := abs
	if info, statErr := os.Stat(abs); statErr == nil && !info.IsDir() {
		dir = filepath.Dir(abs)
	} else if statErr != nil && filepath.Ext(abs) != "" {
		dir = filepath.Dir(abs)
	}

	for {
		cand := filepath.Join(dir, ManifestFilename)
		if info, err := os.Stat(cand); err == nil && !info.IsDir() {
			return Load(cand)
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return nil, nil
		}
		dir = parent
	}
}

// Load reads and parses an fml.toml manifest from disk.
func Load(manifestPath string) (*Manifest, error) {
	raw, err := os.ReadFile(manifestPath)
	if err != nil {
		return nil, err
	}
	absPath, err := filepath.Abs(manifestPath)
	if err != nil {
		absPath = manifestPath
	}
	m, err := ParseManifest(raw, filepath.Dir(absPath))
	if err != nil {
		return nil, fmt.Errorf("%s: %w", manifestPath, err)
	}
	m.ManifestPath = absPath
	return m, nil
}

// ParseManifest parses raw TOML bytes into a Manifest rooted at rootDir.
func ParseManifest(src []byte, rootDir string) (*Manifest, error) {
	doc, err := parseTOML(string(src))
	if err != nil {
		return nil, err
	}
	m := &Manifest{
		RootDir:      rootDir,
		Dependencies: make(map[string]Dependency),
	}

	if pkgTbl, ok := doc["package"].(map[string]any); ok {
		m.Package.Name = tomlString(pkgTbl["name"])
		m.Package.Version = tomlString(pkgTbl["version"])
		m.Package.Entry = tomlString(pkgTbl["entry"])
		m.Package.Description = tomlString(pkgTbl["description"])
		m.Package.Authors = tomlStringSlice(pkgTbl["authors"])
		if dirs := tomlStringSlice(pkgTbl["src_dirs"]); len(dirs) > 0 {
			m.Build.SrcDirs = append(m.Build.SrcDirs, dirs...)
		}
	}

	if buildTbl, ok := doc["build"].(map[string]any); ok {
		if e := tomlString(buildTbl["entry"]); e != "" {
			m.Build.Entry = e
		}
		if o := tomlString(buildTbl["output"]); o != "" {
			m.Build.Output = o
		}
		if dirs := tomlStringSlice(buildTbl["src_dirs"]); len(dirs) > 0 {
			m.Build.SrcDirs = dirs
		}
	}

	if topDirs := tomlStringSlice(doc["src_dirs"]); len(topDirs) > 0 && len(m.Build.SrcDirs) == 0 {
		m.Build.SrcDirs = topDirs
	}
	if len(m.Build.SrcDirs) == 0 {
		m.Build.SrcDirs = []string{"src"}
	}
	if m.Package.Name == "" && rootDir != "" {
		m.Package.Name = filepath.Base(rootDir)
	}
	if m.Package.Version == "" {
		m.Package.Version = "0.1.0"
	}

	if depsTbl, ok := doc["dependencies"].(map[string]any); ok {
		for depName, rawVal := range depsTbl {
			dep := Dependency{Name: depName}
			switch v := rawVal.(type) {
			case string:
				dep.Path = v
			case map[string]any:
				dep.Path = tomlString(v["path"])
				dep.Version = tomlString(v["version"])
				if dirs := tomlStringSlice(v["src_dirs"]); len(dirs) > 0 {
					dep.SrcDirs = dirs
				} else if s := tomlString(v["src"]); s != "" {
					dep.SrcDirs = []string{s}
				}
			default:
				return nil, fmt.Errorf("invalid dependency %q definition", depName)
			}
			m.Dependencies[depName] = dep
		}
	}

	return m, nil
}

// EntryPath returns the resolved absolute path to the project's entry .fml file.
func (m *Manifest) EntryPath() (string, error) {
	if m == nil {
		return "", fmt.Errorf("nil manifest")
	}
	entry := m.Build.Entry
	if entry == "" {
		entry = m.Package.Entry
	}
	if entry != "" {
		if filepath.IsAbs(entry) {
			return entry, nil
		}
		return filepath.Join(m.RootDir, filepath.FromSlash(entry)), nil
	}
	// Fallback conventions: <src_dir>/main.fml, then main.fml
	for _, sd := range m.Build.SrcDirs {
		cand := filepath.Join(m.RootDir, filepath.FromSlash(sd), "main.fml")
		if _, err := os.Stat(cand); err == nil {
			return cand, nil
		}
	}
	cand := filepath.Join(m.RootDir, "main.fml")
	if _, err := os.Stat(cand); err == nil {
		return cand, nil
	}
	return "", fmt.Errorf("no entry point configured in %s (set [package].entry or create src/main.fml)", m.ManifestPath)
}

// OutputPath returns the default build output binary path for the manifest.
func (m *Manifest) OutputPath() string {
	if m == nil {
		return "fml-out"
	}
	if m.Build.Output != "" {
		if filepath.IsAbs(m.Build.Output) {
			return m.Build.Output
		}
		return filepath.Join(m.RootDir, filepath.FromSlash(m.Build.Output))
	}
	name := m.Package.Name
	if name == "" {
		name = "fml-out"
	}
	return filepath.Join(m.RootDir, name)
}

// ResolutionPaths holds ordered search directories and named package roots
// derived from an fml.toml manifest and its transitive path dependencies.
type ResolutionPaths struct {
	SearchDirs  []string
	DepDirs     map[string][]string
	TrackedDirs []string
	Manifests   []string
}

// ResolvePaths computes all source root directories and dependency module roots
// for m, recursively loading transitive fml.toml manifests with cycle detection.
func (m *Manifest) ResolvePaths() (*ResolutionPaths, error) {
	if m == nil {
		return &ResolutionPaths{DepDirs: map[string][]string{}}, nil
	}
	res := &ResolutionPaths{
		DepDirs: make(map[string][]string),
	}
	seenDirs := make(map[string]bool)
	seenTracked := make(map[string]bool)
	seenManifests := make(map[string]bool)

	addSearch := func(d string) {
		if d == "" {
			return
		}
		clean := filepath.Clean(d)
		if !seenDirs[clean] {
			seenDirs[clean] = true
			res.SearchDirs = append(res.SearchDirs, clean)
		}
		if !seenTracked[clean] {
			seenTracked[clean] = true
			res.TrackedDirs = append(res.TrackedDirs, clean)
		}
	}

	var walk func(cur *Manifest) error
	walk = func(cur *Manifest) error {
		key := filepath.Clean(cur.RootDir)
		if seenManifests[key] {
			return nil
		}
		seenManifests[key] = true
		if cur.ManifestPath != "" {
			res.Manifests = append(res.Manifests, cur.ManifestPath)
		}
		for _, sd := range cur.Build.SrcDirs {
			d := sd
			if !filepath.IsAbs(d) {
				d = filepath.Join(cur.RootDir, filepath.FromSlash(sd))
			}
			addSearch(d)
		}
		addSearch(cur.RootDir)

		depNames := make([]string, 0, len(cur.Dependencies))
		for name := range cur.Dependencies {
			depNames = append(depNames, name)
		}
		sort.Strings(depNames)

		for _, name := range depNames {
			dep := cur.Dependencies[name]
			if dep.Path == "" {
				continue
			}
			depRoot := dep.Path
			if !filepath.IsAbs(depRoot) {
				depRoot = filepath.Join(cur.RootDir, filepath.FromSlash(dep.Path))
			}
			depRoot = filepath.Clean(depRoot)

			var depDirs []string
			addDepDir := func(d string) {
				clean := filepath.Clean(d)
				for _, existing := range depDirs {
					if existing == clean {
						return
					}
				}
				depDirs = append(depDirs, clean)
				addSearch(clean)
			}

			// If dependency has its own fml.toml, honor its src_dirs and transitive deps.
			depManifestPath := filepath.Join(depRoot, ManifestFilename)
			if info, err := os.Stat(depManifestPath); err == nil && !info.IsDir() {
				depManifest, err := Load(depManifestPath)
				if err != nil {
					return fmt.Errorf("loading dependency %q manifest: %w", name, err)
				}
				for _, sd := range depManifest.Build.SrcDirs {
					d := sd
					if !filepath.IsAbs(d) {
						d = filepath.Join(depRoot, filepath.FromSlash(sd))
					}
					addDepDir(d)
				}
				addDepDir(depRoot)
				res.DepDirs[name] = append(res.DepDirs[name], depDirs...)
				if err := walk(depManifest); err != nil {
					return err
				}
				continue
			}

			if len(dep.SrcDirs) > 0 {
				for _, sd := range dep.SrcDirs {
					d := sd
					if !filepath.IsAbs(d) {
						d = filepath.Join(depRoot, filepath.FromSlash(sd))
					}
					addDepDir(d)
				}
			} else {
				srcSub := filepath.Join(depRoot, "src")
				if info, err := os.Stat(srcSub); err == nil && info.IsDir() {
					addDepDir(srcSub)
				}
			}
			addDepDir(depRoot)
			res.DepDirs[name] = append(res.DepDirs[name], depDirs...)
		}
		return nil
	}

	if err := walk(m); err != nil {
		return nil, err
	}
	return res, nil
}

// ResolveModuleFile locates the .fml source file for modName across baseDir,
// searchDirs, and named package depDirs.
func ResolveModuleFile(modName, baseDir string, searchDirs []string, depDirs map[string][]string) (string, bool) {
	if modName == "" {
		return "", false
	}
	// 1. Try current file's baseDir first (relative-directory open).
	if baseDir != "" {
		if path, ok := findModuleInDir(modName, baseDir); ok {
			return path, true
		}
	}
	// 2. Try named dependency package prefix: `open DepPkg.SubMod` or `open DepPkg`.
	if len(depDirs) > 0 {
		firstSeg := modName
		rest := ""
		if idx := strings.IndexByte(modName, '.'); idx >= 0 {
			firstSeg = modName[:idx]
			rest = modName[idx+1:]
		}
		for depName, dirs := range depDirs {
			if depName == firstSeg || strings.EqualFold(depName, firstSeg) || toSnakeCase(depName) == toSnakeCase(firstSeg) {
				for _, dir := range dirs {
					if rest != "" {
						if path, ok := findModuleInDir(rest, dir); ok {
							return path, true
						}
					} else {
						if path, ok := findModuleInDir(depName, dir); ok {
							return path, true
						}
						for _, entryName := range []string{"lib", "mod", "index"} {
							cand := filepath.Join(dir, entryName+".fml")
							if info, err := os.Stat(cand); err == nil && !info.IsDir() {
								return cand, true
							}
						}
					}
				}
			}
		}
	}
	// 3. Try project source roots and dependency search directories.
	for _, dir := range searchDirs {
		if dir == "" || dir == baseDir {
			continue
		}
		if path, ok := findModuleInDir(modName, dir); ok {
			return path, true
		}
	}
	return "", false
}

func findModuleInDir(modName, dir string) (string, bool) {
	cands := moduleFileCandidates(modName)
	for _, rel := range cands {
		cand := filepath.Join(dir, rel+".fml")
		if info, err := os.Stat(cand); err == nil && !info.IsDir() {
			return cand, true
		}
	}
	return "", false
}

func moduleFileCandidates(modName string) []string {
	cands := make([]string, 0, 8)
	addCand := func(rel string) {
		for _, existing := range cands {
			if existing == rel {
				return
			}
		}
		cands = append(cands, rel)
	}
	if strings.Contains(modName, ".") {
		parts := strings.Split(modName, ".")
		lowerParts := make([]string, len(parts))
		snakeParts := make([]string, len(parts))
		for i, seg := range parts {
			lowerParts[i] = strings.ToLower(seg)
			snakeParts[i] = toSnakeCase(seg)
		}
		addCand(filepath.Join(parts...))
		addCand(filepath.Join(lowerParts...))
		addCand(filepath.Join(snakeParts...))
	}
	addCand(modName)
	addCand(strings.ToLower(modName))
	addCand(toSnakeCase(modName))
	return cands
}

func toSnakeCase(s string) string {
	var b strings.Builder
	for i, r := range s {
		if r >= 'A' && r <= 'Z' {
			if i > 0 {
				b.WriteByte('_')
			}
			b.WriteRune(r + ('a' - 'A'))
		} else {
			b.WriteRune(r)
		}
	}
	return b.String()
}

// InitProject scaffolds a starter fml.toml and src/main.fml inside dir.
func InitProject(dir, name string) (string, error) {
	if dir == "" {
		dir = "."
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return "", err
	}
	if name == "" {
		name = filepath.Base(absDir)
	}
	manifestPath := filepath.Join(absDir, ManifestFilename)
	if _, err := os.Stat(manifestPath); err == nil {
		return "", fmt.Errorf("%s already exists in %s", ManifestFilename, absDir)
	}
	srcDir := filepath.Join(absDir, "src")
	if err := os.MkdirAll(srcDir, 0o755); err != nil {
		return "", err
	}
	manifestContent := fmt.Sprintf(`[package]
name = %q
version = "0.1.0"
entry = "src/main.fml"

[build]
src_dirs = ["src"]

[dependencies]
`, name)
	if err := os.WriteFile(manifestPath, []byte(manifestContent), 0o644); err != nil {
		return "", err
	}
	mainPath := filepath.Join(srcDir, "main.fml")
	if _, err := os.Stat(mainPath); os.IsNotExist(err) {
		mainSrc := fmt.Sprintf("printfn \"Hello from %s!\"\n", name)
		if err := os.WriteFile(mainPath, []byte(mainSrc), 0o644); err != nil {
			return "", err
		}
	}
	return manifestPath, nil
}

// --- Zero-dependency TOML parser ---

func tomlString(v any) string {
	if s, ok := v.(string); ok {
		return s
	}
	return ""
}

func tomlStringSlice(v any) []string {
	arr, ok := v.([]any)
	if !ok {
		return nil
	}
	out := make([]string, 0, len(arr))
	for _, elem := range arr {
		if s, ok := elem.(string); ok {
			out = append(out, s)
		}
	}
	return out
}

func parseTOML(src string) (map[string]any, error) {
	root := make(map[string]any)
	current := root
	lines := strings.Split(strings.ReplaceAll(src, "\r\n", "\n"), "\n")

	for i := 0; i < len(lines); i++ {
		lineNum := i + 1
		line := strings.TrimSpace(stripTOMLComment(lines[i]))
		if line == "" {
			continue
		}

		// Table header: [section] or [dependencies.foo]
		if strings.HasPrefix(line, "[") {
			if !strings.HasSuffix(line, "]") {
				return nil, fmt.Errorf("line %d: unterminated table header", lineNum)
			}
			header := strings.TrimSpace(line[1 : len(line)-1])
			if header == "" {
				return nil, fmt.Errorf("line %d: empty table header", lineNum)
			}
			parts, err := splitTOMLKey(header)
			if err != nil {
				return nil, fmt.Errorf("line %d: %w", lineNum, err)
			}
			tbl, err := ensureTOMLTable(root, parts)
			if err != nil {
				return nil, fmt.Errorf("line %d: %w", lineNum, err)
			}
			current = tbl
			continue
		}

		// Key = Value (support multi-line arrays and inline tables).
		eqIdx := findTOMLEquals(line)
		if eqIdx < 0 {
			return nil, fmt.Errorf("line %d: expected '=' in key-value pair", lineNum)
		}
		keyStr := strings.TrimSpace(line[:eqIdx])
		valStr := strings.TrimSpace(line[eqIdx+1:])

		// Accumulate subsequent lines if brackets/braces are unclosed.
		for !tomlBracketsBalanced(valStr) && i+1 < len(lines) {
			i++
			nextPart := strings.TrimSpace(stripTOMLComment(lines[i]))
			if nextPart != "" {
				valStr += " " + nextPart
			}
		}
		if !tomlBracketsBalanced(valStr) {
			return nil, fmt.Errorf("line %d: unclosed array or inline table", lineNum)
		}

		parts, err := splitTOMLKey(keyStr)
		if err != nil {
			return nil, fmt.Errorf("line %d: %w", lineNum, err)
		}
		val, err := parseTOMLValue(valStr)
		if err != nil {
			return nil, fmt.Errorf("line %d: %w", lineNum, err)
		}
		target := current
		if len(parts) > 1 {
			target, err = ensureTOMLTable(current, parts[:len(parts)-1])
			if err != nil {
				return nil, fmt.Errorf("line %d: %w", lineNum, err)
			}
		}
		target[parts[len(parts)-1]] = val
	}

	return root, nil
}

func stripTOMLComment(line string) string {
	inBasic := false
	inLit := false
	escaped := false
	for i := 0; i < len(line); i++ {
		ch := line[i]
		if escaped {
			escaped = false
			continue
		}
		if inBasic {
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inBasic = false
			}
			continue
		}
		if inLit {
			if ch == '\'' {
				inLit = false
			}
			continue
		}
		switch ch {
		case '"':
			inBasic = true
		case '\'':
			inLit = true
		case '#':
			return line[:i]
		}
	}
	return line
}

func findTOMLEquals(line string) int {
	inBasic := false
	inLit := false
	escaped := false
	for i := 0; i < len(line); i++ {
		ch := line[i]
		if escaped {
			escaped = false
			continue
		}
		if inBasic {
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inBasic = false
			}
			continue
		}
		if inLit {
			if ch == '\'' {
				inLit = false
			}
			continue
		}
		switch ch {
		case '"':
			inBasic = true
		case '\'':
			inLit = true
		case '=':
			return i
		}
	}
	return -1
}

func tomlBracketsBalanced(s string) bool {
	inBasic := false
	inLit := false
	escaped := false
	sq := 0
	curly := 0
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if escaped {
			escaped = false
			continue
		}
		if inBasic {
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inBasic = false
			}
			continue
		}
		if inLit {
			if ch == '\'' {
				inLit = false
			}
			continue
		}
		switch ch {
		case '"':
			inBasic = true
		case '\'':
			inLit = true
		case '[':
			sq++
		case ']':
			sq--
		case '{':
			curly++
		case '}':
			curly--
		}
	}
	return !inBasic && !inLit && sq <= 0 && curly <= 0
}

func splitTOMLKey(key string) ([]string, error) {
	var parts []string
	var cur strings.Builder
	inBasic := false
	inLit := false
	escaped := false
	for i := 0; i < len(key); i++ {
		ch := key[i]
		if escaped {
			cur.WriteByte(ch)
			escaped = false
			continue
		}
		if inBasic {
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inBasic = false
			} else {
				cur.WriteByte(ch)
			}
			continue
		}
		if inLit {
			if ch == '\'' {
				inLit = false
			} else {
				cur.WriteByte(ch)
			}
			continue
		}
		switch ch {
		case '"':
			inBasic = true
		case '\'':
			inLit = true
		case '.':
			p := strings.TrimSpace(cur.String())
			if p == "" {
				return nil, fmt.Errorf("empty segment in key %q", key)
			}
			parts = append(parts, p)
			cur.Reset()
		default:
			cur.WriteByte(ch)
		}
	}
	p := strings.TrimSpace(cur.String())
	if p == "" {
		return nil, fmt.Errorf("empty key %q", key)
	}
	parts = append(parts, p)
	return parts, nil
}

func ensureTOMLTable(root map[string]any, parts []string) (map[string]any, error) {
	cur := root
	for _, p := range parts {
		existing, ok := cur[p]
		if !ok {
			next := make(map[string]any)
			cur[p] = next
			cur = next
			continue
		}
		next, ok := existing.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("key %q is already defined as a non-table value", p)
		}
		cur = next
	}
	return cur, nil
}

func parseTOMLValue(raw string) (any, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return nil, fmt.Errorf("empty value")
	}
	if strings.HasPrefix(s, "\"") {
		if len(s) < 2 || !strings.HasSuffix(s, "\"") {
			return nil, fmt.Errorf("unterminated string literal %q", s)
		}
		unq, err := strconv.Unquote(s)
		if err != nil {
			return nil, fmt.Errorf("invalid string literal %q: %w", s, err)
		}
		return unq, nil
	}
	if strings.HasPrefix(s, "'") {
		if len(s) < 2 || !strings.HasSuffix(s, "'") {
			return nil, fmt.Errorf("unterminated literal string %q", s)
		}
		return s[1 : len(s)-1], nil
	}
	if strings.HasPrefix(s, "[") {
		if !strings.HasSuffix(s, "]") {
			return nil, fmt.Errorf("unterminated array")
		}
		inner := strings.TrimSpace(s[1 : len(s)-1])
		if inner == "" {
			return []any{}, nil
		}
		elems := splitTOMLComma(inner)
		out := make([]any, 0, len(elems))
		for _, el := range elems {
			el = strings.TrimSpace(el)
			if el == "" {
				continue
			}
			v, err := parseTOMLValue(el)
			if err != nil {
				return nil, err
			}
			out = append(out, v)
		}
		return out, nil
	}
	if strings.HasPrefix(s, "{") {
		if !strings.HasSuffix(s, "}") {
			return nil, fmt.Errorf("unterminated inline table")
		}
		inner := strings.TrimSpace(s[1 : len(s)-1])
		tbl := make(map[string]any)
		if inner == "" {
			return tbl, nil
		}
		entries := splitTOMLComma(inner)
		for _, ent := range entries {
			ent = strings.TrimSpace(ent)
			if ent == "" {
				continue
			}
			eq := findTOMLEquals(ent)
			if eq < 0 {
				return nil, fmt.Errorf("expected '=' in inline table entry %q", ent)
			}
			kParts, err := splitTOMLKey(strings.TrimSpace(ent[:eq]))
			if err != nil {
				return nil, err
			}
			v, err := parseTOMLValue(strings.TrimSpace(ent[eq+1:]))
			if err != nil {
				return nil, err
			}
			target := tbl
			if len(kParts) > 1 {
				target, err = ensureTOMLTable(tbl, kParts[:len(kParts)-1])
				if err != nil {
					return nil, err
				}
			}
			target[kParts[len(kParts)-1]] = v
		}
		return tbl, nil
	}
	if s == "true" {
		return true, nil
	}
	if s == "false" {
		return false, nil
	}
	if n, err := strconv.ParseInt(strings.ReplaceAll(s, "_", ""), 10, 64); err == nil {
		return n, nil
	}
	if f, err := strconv.ParseFloat(strings.ReplaceAll(s, "_", ""), 64); err == nil {
		return f, nil
	}
	return nil, fmt.Errorf("invalid TOML value %q", s)
}

func splitTOMLComma(s string) []string {
	var parts []string
	var cur strings.Builder
	inBasic := false
	inLit := false
	escaped := false
	sq := 0
	curly := 0
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if escaped {
			cur.WriteByte(ch)
			escaped = false
			continue
		}
		if inBasic {
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inBasic = false
			}
			cur.WriteByte(ch)
			continue
		}
		if inLit {
			if ch == '\'' {
				inLit = false
			}
			cur.WriteByte(ch)
			continue
		}
		switch ch {
		case '"':
			inBasic = true
			cur.WriteByte(ch)
		case '\'':
			inLit = true
			cur.WriteByte(ch)
		case '[':
			sq++
			cur.WriteByte(ch)
		case ']':
			sq--
			cur.WriteByte(ch)
		case '{':
			curly++
			cur.WriteByte(ch)
		case '}':
			curly--
			cur.WriteByte(ch)
		case ',':
			if sq == 0 && curly == 0 {
				parts = append(parts, cur.String())
				cur.Reset()
			} else {
				cur.WriteByte(ch)
			}
		default:
			cur.WriteByte(ch)
		}
	}
	if cur.Len() > 0 {
		parts = append(parts, cur.String())
	}
	return parts
}
