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

// MaxDepParentDepth is the maximum number of parent directory levels ("..")
// a relative dependency path in fml.toml may traverse above the declaring
// manifest's root directory. A bound of 1 permits standard sibling workspace
// layouts (e.g. "../mathlib") while blocking arbitrary parent escapes
// ("../../...") and absolute filesystem paths.
const MaxDepParentDepth = 1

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

// DiscoverPath walks upward from startPath (a file or directory) to locate the
// nearest fml.toml manifest file path without reading or parsing it. Returns
// ("", nil) when no manifest exists.
func DiscoverPath(startPath string) (string, error) {
	if startPath == "" {
		return "", nil
	}
	abs, err := filepath.Abs(startPath)
	if err != nil {
		return "", err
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
			return cand, nil
		} else if err != nil && !os.IsNotExist(err) {
			return "", err
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", nil
		}
		dir = parent
	}
}

// Discover walks upward from startPath (a file or directory) to locate the
// nearest fml.toml manifest. Returns (nil, nil) when no manifest exists.
func Discover(startPath string) (*Manifest, error) {
	cand, err := DiscoverPath(startPath)
	if err != nil || cand == "" {
		return nil, err
	}
	return Load(cand)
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

	if rawPkg, exists := doc["package"]; exists {
		pkgTbl, ok := rawPkg.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("[package] must be a table")
		}
		var fieldErr error
		if m.Package.Name, fieldErr = expectTOMLString(pkgTbl, "name"); fieldErr != nil {
			return nil, fieldErr
		}
		if m.Package.Version, fieldErr = expectTOMLString(pkgTbl, "version"); fieldErr != nil {
			return nil, fieldErr
		}
		if m.Package.Entry, fieldErr = expectTOMLString(pkgTbl, "entry"); fieldErr != nil {
			return nil, fieldErr
		}
		if m.Package.Description, fieldErr = expectTOMLString(pkgTbl, "description"); fieldErr != nil {
			return nil, fieldErr
		}
		if m.Package.Authors, fieldErr = expectTOMLStringSlice(pkgTbl, "authors"); fieldErr != nil {
			return nil, fieldErr
		}
		dirs, fieldErr := expectTOMLStringSlice(pkgTbl, "src_dirs")
		if fieldErr != nil {
			return nil, fieldErr
		}
		if len(dirs) > 0 {
			m.Build.SrcDirs = append(m.Build.SrcDirs, dirs...)
		}
	}

	if rawBuild, exists := doc["build"]; exists {
		buildTbl, ok := rawBuild.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("[build] must be a table")
		}
		e, fieldErr := expectTOMLString(buildTbl, "entry")
		if fieldErr != nil {
			return nil, fieldErr
		}
		if e != "" {
			m.Build.Entry = e
		}
		o, fieldErr := expectTOMLString(buildTbl, "output")
		if fieldErr != nil {
			return nil, fieldErr
		}
		if o != "" {
			m.Build.Output = o
		}
		dirs, fieldErr := expectTOMLStringSlice(buildTbl, "src_dirs")
		if fieldErr != nil {
			return nil, fieldErr
		}
		if len(dirs) > 0 {
			m.Build.SrcDirs = dirs
		}
	}

	topDirs, fieldErr := expectTOMLStringSlice(doc, "src_dirs")
	if fieldErr != nil {
		return nil, fieldErr
	}
	if len(topDirs) > 0 && len(m.Build.SrcDirs) == 0 {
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

	// Validate project-internal paths remain within rootDir.
	if m.Package.Entry != "" {
		if _, err := validateWithinRoot(rootDir, m.Package.Entry, "package.entry"); err != nil {
			return nil, err
		}
	}
	if m.Build.Entry != "" {
		if _, err := validateWithinRoot(rootDir, m.Build.Entry, "build.entry"); err != nil {
			return nil, err
		}
	}
	if m.Build.Output != "" {
		if _, err := validateWithinRoot(rootDir, m.Build.Output, "build.output"); err != nil {
			return nil, err
		}
	}
	for _, sd := range m.Build.SrcDirs {
		if _, err := validateWithinRoot(rootDir, sd, "src_dirs"); err != nil {
			return nil, err
		}
	}

	if rawDeps, exists := doc["dependencies"]; exists {
		depsTbl, ok := rawDeps.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("[dependencies] must be a table")
		}
		depNames := make([]string, 0, len(depsTbl))
		for depName := range depsTbl {
			depNames = append(depNames, depName)
		}
		sort.Strings(depNames)
		wsRoot := workspaceRootFor(rootDir)
		for _, depName := range depNames {
			rawVal := depsTbl[depName]
			dep := Dependency{Name: depName}
			switch v := rawVal.(type) {
			case string:
				dep.Path = v
			case map[string]any:
				var err error
				if dep.Path, err = expectTOMLString(v, "path"); err != nil {
					return nil, fmt.Errorf("dependency %q: %w", depName, err)
				}
				if dep.Version, err = expectTOMLString(v, "version"); err != nil {
					return nil, fmt.Errorf("dependency %q: %w", depName, err)
				}
				dirs, err := expectTOMLStringSlice(v, "src_dirs")
				if err != nil {
					return nil, fmt.Errorf("dependency %q: %w", depName, err)
				}
				if len(dirs) > 0 {
					dep.SrcDirs = dirs
				} else {
					s, err := expectTOMLString(v, "src")
					if err != nil {
						return nil, fmt.Errorf("dependency %q: %w", depName, err)
					}
					if s != "" {
						dep.SrcDirs = []string{s}
					}
				}
			default:
				return nil, fmt.Errorf("invalid dependency %q definition", depName)
			}
			if strings.TrimSpace(dep.Path) == "" {
				if dep.Version != "" {
					return nil, fmt.Errorf("dependency %q specifies version %q without a local path (registry dependencies are not supported; specify path = \"...\")", depName, dep.Version)
				}
				return nil, fmt.Errorf("dependency %q must specify a non-empty path", depName)
			}
			depRoot, err := validateDepPath(rootDir, wsRoot, dep.Path, depName, false)
			if err != nil {
				return nil, err
			}
			for _, sd := range dep.SrcDirs {
				if _, err := validateWithinRoot(depRoot, sd, fmt.Sprintf("dependency %q src_dirs", depName)); err != nil {
					return nil, err
				}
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
		return validateWithinRoot(m.RootDir, entry, "entry")
	}
	// Fallback conventions: <src_dir>/main.fml, then main.fml
	for _, sd := range m.Build.SrcDirs {
		sdPath, err := validateWithinRoot(m.RootDir, sd, "src_dirs")
		if err != nil {
			return "", err
		}
		cand := filepath.Join(sdPath, "main.fml")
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
		if p, err := validateWithinRoot(m.RootDir, m.Build.Output, "build.output"); err == nil {
			return p
		}
	}
	name := m.Package.Name
	if name == "" || name == "." || name == ".." || strings.ContainsAny(name, `/\`) {
		name = "fml-out"
	}
	return filepath.Join(m.RootDir, name)
}

func workspaceRootFor(rootDir string) string {
	if rootDir == "" {
		return ""
	}
	cleanRoot := filepath.Clean(rootDir)
	parent := filepath.Dir(cleanRoot)
	if parent == cleanRoot {
		return cleanRoot
	}
	return parent
}

func validateWithinRoot(rootDir, rawPath, fieldName string) (string, error) {
	if strings.ContainsRune(rawPath, 0) {
		return "", fmt.Errorf("%s %q contains NUL byte", fieldName, rawPath)
	}
	slashPath := strings.ReplaceAll(rawPath, "\\", "/")
	if filepath.IsAbs(rawPath) || strings.HasPrefix(slashPath, "/") || filepath.VolumeName(rawPath) != "" {
		return "", fmt.Errorf("%s %q must be a relative path within the project root", fieldName, rawPath)
	}
	cleanRel := filepath.Clean(filepath.FromSlash(slashPath))
	if cleanRel == ".." || strings.HasPrefix(cleanRel, ".."+string(filepath.Separator)) {
		return "", fmt.Errorf("%s %q escapes project root", fieldName, rawPath)
	}
	if rootDir == "" {
		return cleanRel, nil
	}
	cleanRoot := filepath.Clean(rootDir)
	joined := filepath.Join(cleanRoot, cleanRel)
	rel, err := filepath.Rel(cleanRoot, joined)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return "", fmt.Errorf("%s %q escapes project root", fieldName, rawPath)
	}
	return joined, nil
}

func validateDepPath(baseRoot, workspaceRoot, rawPath, depName string, checkSymlinks bool) (string, error) {
	var realWS string
	var hasRealWS bool
	if checkSymlinks && workspaceRoot != "" {
		if rw, err := filepath.EvalSymlinks(filepath.Clean(workspaceRoot)); err == nil {
			realWS = rw
			hasRealWS = true
		}
	}
	return validateDepPathWithRealWS(baseRoot, workspaceRoot, realWS, hasRealWS, rawPath, depName, checkSymlinks, nil)
}

func validateDepPathWithRealWS(baseRoot, workspaceRoot, realWS string, hasRealWS bool, rawPath, depName string, checkSymlinks bool, checkedSymlinks map[string]bool) (string, error) {
	if strings.ContainsRune(rawPath, 0) {
		return "", fmt.Errorf("dependency %q path %q contains NUL byte", depName, rawPath)
	}
	slashPath := strings.ReplaceAll(rawPath, "\\", "/")
	if filepath.IsAbs(rawPath) || strings.HasPrefix(slashPath, "/") || filepath.VolumeName(rawPath) != "" {
		return "", fmt.Errorf("dependency %q path %q must be relative (absolute paths are not allowed)", depName, rawPath)
	}
	cleanRel := filepath.Clean(filepath.FromSlash(slashPath))
	segs := strings.Split(cleanRel, string(filepath.Separator))
	upCount := 0
	for _, seg := range segs {
		if seg == ".." {
			upCount++
		} else {
			break
		}
	}
	if upCount > MaxDepParentDepth {
		return "", fmt.Errorf("dependency %q path %q traverses more than %d parent directory above project root", depName, rawPath, MaxDepParentDepth)
	}
	if cleanRel == ".." {
		return "", fmt.Errorf("dependency %q path %q cannot reference the parent workspace directory directly", depName, rawPath)
	}
	if baseRoot == "" {
		return cleanRel, nil
	}
	resolved := filepath.Clean(filepath.Join(baseRoot, cleanRel))
	if workspaceRoot != "" {
		wsClean := filepath.Clean(workspaceRoot)
		relWS, err := filepath.Rel(wsClean, resolved)
		if err != nil || relWS == "." || relWS == ".." || strings.HasPrefix(relWS, ".."+string(filepath.Separator)) {
			return "", fmt.Errorf("dependency %q path %q escapes workspace root %q", depName, rawPath, wsClean)
		}
		if checkSymlinks && hasRealWS && !checkedSymlinks[resolved] {
			if realResolved, err := filepath.EvalSymlinks(resolved); err == nil {
				relReal, relErr := filepath.Rel(realWS, realResolved)
				if relErr != nil || relReal == "." || relReal == ".." || strings.HasPrefix(relReal, ".."+string(filepath.Separator)) {
					return "", fmt.Errorf("dependency %q path %q resolves via symlink outside workspace root", depName, rawPath)
				}
				if checkedSymlinks != nil {
					checkedSymlinks[resolved] = true
				}
			}
		}
	}
	return resolved, nil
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

	wsRoot := workspaceRootFor(m.RootDir)
	var realWS string
	var hasRealWS bool
	if wsRoot != "" {
		if rw, err := filepath.EvalSymlinks(filepath.Clean(wsRoot)); err == nil {
			realWS = rw
			hasRealWS = true
		}
	}
	checkedSymlinks := make(map[string]bool)
	manifestDepDirs := make(map[string][]string)
	noManifestRoots := make(map[string]bool)

	appendUniqueDir := func(dst []string, d string) []string {
		clean := filepath.Clean(d)
		for _, ex := range dst {
			if ex == clean {
				return dst
			}
		}
		return append(dst, clean)
	}
	appendDepDirs := func(name string, dirs []string) {
		existing := res.DepDirs[name]
		for _, d := range dirs {
			existing = appendUniqueDir(existing, d)
		}
		res.DepDirs[name] = existing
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
		var curDirs []string
		for _, sd := range cur.Build.SrcDirs {
			d, err := validateWithinRoot(cur.RootDir, sd, "src_dirs")
			if err != nil {
				return err
			}
			addSearch(d)
			if cur.ManifestPath != "" {
				curDirs = appendUniqueDir(curDirs, d)
			}
		}
		addSearch(cur.RootDir)
		if cur.ManifestPath != "" {
			curDirs = appendUniqueDir(curDirs, cur.RootDir)
			manifestDepDirs[key] = curDirs
		}

		depNames := make([]string, 0, len(cur.Dependencies))
		for name := range cur.Dependencies {
			depNames = append(depNames, name)
		}
		sort.Strings(depNames)

		for _, name := range depNames {
			dep := cur.Dependencies[name]
			if strings.TrimSpace(dep.Path) == "" {
				if dep.Version != "" {
					return fmt.Errorf("dependency %q specifies version %q without a local path (registry dependencies are not supported; specify path = \"...\")", name, dep.Version)
				}
				return fmt.Errorf("dependency %q must specify a non-empty path", name)
			}
			depRoot, err := validateDepPathWithRealWS(cur.RootDir, wsRoot, realWS, hasRealWS, dep.Path, name, true, checkedSymlinks)
			if err != nil {
				return err
			}

			depKey := filepath.Clean(depRoot)
			// Reuse already-loaded diamond/cyclic dependency manifests without re-stat'ing or re-parsing fml.toml.
			if cachedDirs, ok := manifestDepDirs[depKey]; ok {
				appendDepDirs(name, cachedDirs)
				continue
			}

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
			if !noManifestRoots[depKey] {
				depManifestPath := filepath.Join(depRoot, ManifestFilename)
				if info, err := os.Stat(depManifestPath); err == nil && !info.IsDir() {
					depManifest, err := Load(depManifestPath)
					if err != nil {
						return fmt.Errorf("loading dependency %q manifest: %w", name, err)
					}
					for _, sd := range depManifest.Build.SrcDirs {
						d, err := validateWithinRoot(depRoot, sd, fmt.Sprintf("dependency %q src_dirs", name))
						if err != nil {
							return err
						}
						addDepDir(d)
					}
					addDepDir(depRoot)
					manifestDepDirs[depKey] = depDirs
					appendDepDirs(name, depDirs)
					if err := walk(depManifest); err != nil {
						return err
					}
					continue
				}
				noManifestRoots[depKey] = true
			}

			if len(dep.SrcDirs) > 0 {
				for _, sd := range dep.SrcDirs {
					d, err := validateWithinRoot(depRoot, sd, fmt.Sprintf("dependency %q src_dirs", name))
					if err != nil {
						return err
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
			appendDepDirs(name, depDirs)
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
	// Iterate dependency keys in deterministic sorted order (exact match first).
	if len(depDirs) > 0 {
		firstSeg := modName
		rest := ""
		if idx := strings.IndexByte(modName, '.'); idx >= 0 {
			firstSeg = modName[:idx]
			rest = modName[idx+1:]
		}
		searchDep := func(depName string, dirs []string) (string, bool) {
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
			return "", false
		}
		if dirs, ok := depDirs[firstSeg]; ok {
			if path, found := searchDep(firstSeg, dirs); found {
				return path, true
			}
		}
		var matchedDeps []string
		firstSnake := toSnakeCase(firstSeg)
		for depName := range depDirs {
			if depName != firstSeg && (strings.EqualFold(depName, firstSeg) || toSnakeCase(depName) == firstSnake) {
				matchedDeps = append(matchedDeps, depName)
			}
		}
		if len(matchedDeps) > 1 {
			sort.Strings(matchedDeps)
		}
		for _, depName := range matchedDeps {
			if path, found := searchDep(depName, depDirs[depName]); found {
				return path, true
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
	if !strings.Contains(modName, ".") {
		cand := filepath.Join(dir, modName+".fml")
		if info, err := os.Stat(cand); err == nil && !info.IsDir() {
			return cand, true
		}
		lower := strings.ToLower(modName)
		if lower != modName {
			cand = filepath.Join(dir, lower+".fml")
			if info, err := os.Stat(cand); err == nil && !info.IsDir() {
				return cand, true
			}
		}
		snake := toSnakeCase(modName)
		if snake != modName && snake != lower {
			cand = filepath.Join(dir, snake+".fml")
			if info, err := os.Stat(cand); err == nil && !info.IsDir() {
				return cand, true
			}
		}
		return "", false
	}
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
name = %s
version = "0.1.0"
entry = "src/main.fml"

[build]
src_dirs = ["src"]

[dependencies]
`, quoteTOMLString(name))
	if err := os.WriteFile(manifestPath, []byte(manifestContent), 0o644); err != nil {
		return "", err
	}
	mainPath := filepath.Join(srcDir, "main.fml")
	if _, err := os.Stat(mainPath); os.IsNotExist(err) {
		greeting := "Hello from " + strings.ReplaceAll(name, "%", "%%") + "!"
		mainSrc := fmt.Sprintf("printfn %s\n", quoteFMLString(greeting))
		if err := os.WriteFile(mainPath, []byte(mainSrc), 0o644); err != nil {
			return "", err
		}
	}
	return manifestPath, nil
}

// quoteTOMLString encodes s as a TOML v1.0 basic string, escaping quotes,
// backslashes, and control characters using valid TOML escape sequences.
func quoteTOMLString(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for _, r := range s {
		switch r {
		case '\\':
			b.WriteString(`\\`)
		case '"':
			b.WriteString(`\"`)
		case '\b':
			b.WriteString(`\b`)
		case '\t':
			b.WriteString(`\t`)
		case '\n':
			b.WriteString(`\n`)
		case '\f':
			b.WriteString(`\f`)
		case '\r':
			b.WriteString(`\r`)
		default:
			if r < 0x20 || r == 0x7f {
				fmt.Fprintf(&b, `\u%04X`, r)
			} else {
				b.WriteRune(r)
			}
		}
	}
	b.WriteByte('"')
	return b.String()
}

func quoteFMLString(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for _, r := range s {
		switch r {
		case '\\':
			b.WriteString(`\\`)
		case '"':
			b.WriteString(`\"`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		default:
			if r < 0x20 || r == 0x7f {
				b.WriteRune(' ')
			} else {
				b.WriteRune(r)
			}
		}
	}
	b.WriteByte('"')
	return b.String()
}

// --- Zero-dependency TOML parser ---

func expectTOMLString(tbl map[string]any, key string) (string, error) {
	v, exists := tbl[key]
	if !exists {
		return "", nil
	}
	s, ok := v.(string)
	if !ok {
		return "", fmt.Errorf("expected string for key %q", key)
	}
	return s, nil
}

func expectTOMLStringSlice(tbl map[string]any, key string) ([]string, error) {
	v, exists := tbl[key]
	if !exists {
		return nil, nil
	}
	arr, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("expected array of strings for key %q", key)
	}
	out := make([]string, 0, len(arr))
	for i, elem := range arr {
		s, ok := elem.(string)
		if !ok {
			return nil, fmt.Errorf("expected string at %s[%d]", key, i)
		}
		out = append(out, s)
	}
	return out, nil
}

func parseTOML(src string) (map[string]any, error) {
	root := make(map[string]any)
	current := root
	definedTables := make(map[string]bool)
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
			tableID := strings.Join(parts, "\x00")
			if definedTables[tableID] {
				return nil, fmt.Errorf("line %d: duplicate table [%s]", lineNum, header)
			}
			definedTables[tableID] = true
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
		leaf := parts[len(parts)-1]
		if _, exists := target[leaf]; exists {
			return nil, fmt.Errorf("line %d: duplicate key %q", lineNum, keyStr)
		}
		target[leaf] = val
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
	if inBasic || inLit || escaped {
		return nil, fmt.Errorf("unterminated quoted key %q", key)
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
		inner := s[1 : len(s)-1]
		if strings.ContainsRune(inner, '\'') {
			return nil, fmt.Errorf("invalid literal string %q", s)
		}
		return inner, nil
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
			leaf := kParts[len(kParts)-1]
			if _, exists := target[leaf]; exists {
				return nil, fmt.Errorf("duplicate key %q in inline table", strings.TrimSpace(ent[:eq]))
			}
			target[leaf] = v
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
