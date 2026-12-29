package codegen

import (
	"crypto/sha256"
	"fml/internal/ir"
	"fml/internal/project"
	"fml/internal/token"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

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
