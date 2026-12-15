package bench

import (
	"archive/zip"
	"encoding/json"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
)

// SourceFile is one ArkTS source file from a corpus project.
type SourceFile struct {
	Abs string
	Rel string
}

// HAPFile is one candidate archive from a corpus case.
type HAPFile struct {
	Path   string
	Bundle string
}

// Case is one source project plus the signed HAP compiled from it.
type Case struct {
	Name          string
	Dir           string
	SourceRoot    string
	Bundle        string
	Sources       []SourceFile
	HAPs          []HAPFile
	HAP           string
	HAPBundle     string
	BundleMatched bool
}

var skipDirs = map[string]bool{
	"node_modules": true,
	"oh_modules":   true,
	"build":        true,
	"dist":         true,
	".git":         true,
	".hvigor":      true,
	".preview":     true,
	".idea":        true,
}

// Discover finds cases under root. A case is a directory with an ArkTS source
// project (usually hap/) and at least one .hap under artifact/, hap/, or the
// case root. Cases without both halves are skipped. It also returns unpaired
// projects whose bundleName does not occur in any HAP; comparing those would
// measure a different program.
func Discover(root string) ([]*Case, []string, error) {
	entries, err := os.ReadDir(root)
	if err != nil {
		return nil, nil, err
	}
	cases := make([]*Case, 0, len(entries))
	var skipped []string
	for _, ent := range entries {
		if !ent.IsDir() || strings.HasPrefix(ent.Name(), ".") {
			continue
		}
		dir := filepath.Join(root, ent.Name())
		haps := findHAPs(dir)
		if len(haps) == 0 {
			continue
		}
		for _, sr := range findSourceRoots(dir) {
			sources, err := walkSources(sr)
			if err != nil || len(sources) == 0 {
				continue
			}
			name := ent.Name()
			if sr != dir && sr != filepath.Join(dir, "hap") {
				if rel, err := filepath.Rel(dir, sr); err == nil {
					name += "/" + filepath.ToSlash(rel)
				}
			}
			c := &Case{
				Name:       name,
				Dir:        dir,
				SourceRoot: sr,
				Bundle:     readProjectBundle(sr),
				Sources:    sources,
				HAPs:       haps,
			}
			selectHAP(c)
			if c.Bundle != "" && !c.BundleMatched {
				skipped = append(skipped, c.Name+" (bundle "+c.Bundle+" not found in any HAP)")
				continue
			}
			cases = append(cases, c)
		}
	}
	sort.Slice(cases, func(i, j int) bool { return cases[i].Name < cases[j].Name })
	sort.Strings(skipped)
	return cases, skipped, nil
}

// findSourceRoots handles both layouts:
//
//	case/hap/                 one project
//	case/hap/{attacker,...}/  several projects, each with its own bundle
//
// A project root is identified by AppScope/, or by a single-module src/main
// layout at its root.
func findSourceRoots(dir string) []string {
	hapDir := filepath.Join(dir, "hap")
	if isDir(hapDir) {
		if isProjectRoot(hapDir) {
			return []string{hapDir}
		}
		entries, err := os.ReadDir(hapDir)
		if err == nil {
			var roots []string
			for _, ent := range entries {
				if !ent.IsDir() || strings.HasPrefix(ent.Name(), ".") {
					continue
				}
				p := filepath.Join(hapDir, ent.Name())
				if isProjectRoot(p) {
					roots = append(roots, p)
				}
			}
			if len(roots) > 0 {
				sort.Strings(roots)
				return roots
			}
		}
	}
	if isProjectRoot(dir) {
		return []string{dir}
	}
	return nil
}

func isProjectRoot(dir string) bool {
	if isDir(filepath.Join(dir, "AppScope")) {
		return true
	}
	return isDir(filepath.Join(dir, "src", "main", "ets"))
}

func isDir(p string) bool {
	st, err := os.Stat(p)
	return err == nil && st.IsDir()
}

func walkSources(root string) ([]SourceFile, error) {
	var out []SourceFile
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			if p != root && skipDirs[d.Name()] {
				return filepath.SkipDir
			}
			return nil
		}
		rel, err := filepath.Rel(root, p)
		if err != nil {
			return nil
		}
		slash := filepath.ToSlash(rel)
		if !strings.Contains(slash, "/src/main/ets/") {
			return nil
		}
		low := strings.ToLower(slash)
		if strings.HasSuffix(low, ".d.ts") || strings.HasSuffix(low, ".d.ets") {
			return nil
		}
		switch filepath.Ext(low) {
		case ".ets", ".ts":
		default:
			return nil
		}
		out = append(out, SourceFile{Abs: p, Rel: slash})
		return nil
	})
	sort.Slice(out, func(i, j int) bool { return out[i].Rel < out[j].Rel })
	return out, err
}

func findHAPs(dir string) []HAPFile {
	seen := map[string]bool{}
	var out []HAPFile
	for _, d := range []string{filepath.Join(dir, "artifact"), filepath.Join(dir, "hap"), dir} {
		entries, err := os.ReadDir(d)
		if err != nil {
			continue
		}
		for _, ent := range entries {
			if ent.IsDir() || !strings.EqualFold(filepath.Ext(ent.Name()), ".hap") {
				continue
			}
			p := filepath.Join(d, ent.Name())
			if seen[p] {
				continue
			}
			seen[p] = true
			out = append(out, HAPFile{Path: p, Bundle: readHAPBundle(p)})
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Path < out[j].Path })
	return out
}

func selectHAP(c *Case) {
	candidates := c.HAPs
	if c.Bundle != "" {
		var matches []HAPFile
		for _, h := range c.HAPs {
			if strings.EqualFold(h.Bundle, c.Bundle) {
				matches = append(matches, h)
			}
		}
		if len(matches) > 0 {
			candidates = matches
			c.BundleMatched = true
		}
	}
	sort.Slice(candidates, func(i, j int) bool {
		ri, rj := hapRank(candidates[i].Path), hapRank(candidates[j].Path)
		if ri != rj {
			return ri > rj
		}
		return candidates[i].Path < candidates[j].Path
	})
	if len(candidates) == 0 {
		return
	}
	c.HAP = candidates[0].Path
	c.HAPBundle = candidates[0].Bundle
}

// hapRank prefers a signed, non-system archive when several variants were
// built from the same source tree.
func hapRank(p string) int {
	base := strings.ToLower(filepath.Base(p))
	rank := 0
	if strings.Contains(base, "signed") {
		rank += 4
	}
	if strings.Contains(base, "normal") {
		rank += 2
	}
	if !strings.Contains(base, "sys") {
		rank++
	}
	return rank
}

var bundleRE = regexp.MustCompile(`"bundleName"\s*:\s*"([^"]+)"`)

func readProjectBundle(sourceRoot string) string {
	p := filepath.Join(sourceRoot, "AppScope", "app.json5")
	data, err := os.ReadFile(p)
	if err != nil {
		return ""
	}
	m := bundleRE.FindSubmatch(data)
	if len(m) != 2 {
		return ""
	}
	return string(m[1])
}

func readHAPBundle(p string) string {
	zr, err := zip.OpenReader(p)
	if err != nil {
		return ""
	}
	defer zr.Close()
	for _, f := range zr.File {
		if filepath.ToSlash(f.Name) != "module.json" {
			continue
		}
		rc, err := f.Open()
		if err != nil {
			return ""
		}
		data, err := io.ReadAll(io.LimitReader(rc, 8<<20))
		rc.Close()
		if err != nil {
			return ""
		}
		var doc struct {
			App struct {
				BundleName string `json:"bundleName"`
			} `json:"app"`
		}
		if json.Unmarshal(data, &doc) == nil {
			return doc.App.BundleName
		}
		return ""
	}
	return ""
}
