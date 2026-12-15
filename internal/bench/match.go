package bench

import (
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"strings"
)

// scanOutputs indexes decompiled source files by their slash-separated path
// relative to root.
func scanOutputs(root string) (map[string]bool, error) {
	out := map[string]bool{}
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			return nil
		}
		low := strings.ToLower(p)
		if !strings.HasSuffix(low, ".ets") && !strings.HasSuffix(low, ".ts") {
			return nil
		}
		rel, err := filepath.Rel(root, p)
		if err != nil {
			return nil
		}
		out[filepath.ToSlash(rel)] = true
		return nil
	})
	return out, err
}

// matchOutput maps a source path (entry/src/main/ets/pages/Index.ets) to the
// decompiled path. SOURCE_FILE usually preserves the path exactly, but the
// decompiler normalizes .ts to .ets and a HAP module may be named differently
// from the project directory, so fall back to a basename + directory match.
func matchOutput(rel string, outputs map[string]bool) (string, bool) {
	rel = strings.TrimPrefix(filepath.ToSlash(rel), "./")
	for _, cand := range []string{rel, swapExt(rel)} {
		if outputs[cand] {
			return cand, true
		}
	}
	base := strings.TrimSuffix(path.Base(rel), path.Ext(rel))
	best := ""
	bestScore := -1
	ties := 0
	for out := range outputs {
		if strings.TrimSuffix(path.Base(out), path.Ext(out)) != base {
			continue
		}
		score := commonDirSuffix(rel, out)
		switch {
		case score > bestScore:
			best = out
			bestScore = score
			ties = 1
		case score == bestScore:
			ties++
			if out < best {
				best = out
			}
		}
	}
	if best == "" || bestScore == 0 && ties > 1 {
		return "", false
	}
	return best, true
}

func swapExt(p string) string {
	ext := path.Ext(p)
	switch ext {
	case ".ets":
		return strings.TrimSuffix(p, ext) + ".ts"
	case ".ts":
		return strings.TrimSuffix(p, ext) + ".ets"
	}
	return p
}

func commonDirSuffix(a, b string) int {
	as := strings.Split(path.Dir(a), "/")
	bs := strings.Split(path.Dir(b), "/")
	n := 0
	for i, j := len(as)-1, len(bs)-1; i >= 0 && j >= 0; i, j = i-1, j-1 {
		if as[i] != bs[j] {
			break
		}
		n++
	}
	return n
}

func readSource(p string) (string, error) {
	data, err := os.ReadFile(p)
	if err != nil {
		return "", err
	}
	return string(data), nil
}
