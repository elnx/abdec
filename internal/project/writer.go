// Package project writes decompiled source files into a project-shaped tree.
package project

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/decomp"
)

// Writer merges generated files into an output directory.
type Writer struct {
	Root    string
	written map[string]bool
	Files   []string
}

// New creates a writer rooted at dir.
func New(dir string) *Writer {
	return &Writer{Root: dir, written: map[string]bool{}}
}

// Add writes one ABC's source files. Existing paths are merged with a marker
// comment so that multi-ABC archives do not silently lose code.
func (w *Writer) Add(files []decomp.SourceFile, source string) error {
	for _, f := range files {
		p, ok := safeJoin(f.Path)
		if !ok {
			continue
		}
		dst := filepath.Join(w.Root, filepath.FromSlash(p))
		if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
			return err
		}
		if w.written[p] {
			existing, err := os.ReadFile(dst)
			if err != nil {
				return err
			}
			f.Content = append(existing, append([]byte(fmt.Sprintf("\n// ---- merged from %s ----\n", source)), f.Content...)...)
		}
		if err := os.WriteFile(dst, f.Content, 0644); err != nil {
			return err
		}
		if !w.written[p] {
			w.written[p] = true
			w.Files = append(w.Files, p)
		}
	}
	return nil
}

// WriteRaw writes a single file (used for reports).
func (w *Writer) WriteRaw(rel string, data []byte) error {
	p, ok := safeJoin(rel)
	if !ok {
		return fmt.Errorf("unsafe output path %q", rel)
	}
	dst := filepath.Join(w.Root, filepath.FromSlash(p))
	if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
		return err
	}
	if err := os.WriteFile(dst, data, 0644); err != nil {
		return err
	}
	if !w.written[p] {
		w.written[p] = true
		w.Files = append(w.Files, p)
	}
	return nil
}

// Written returns a sorted list of output paths relative to Root.
func (w *Writer) Written() []string {
	out := append([]string(nil), w.Files...)
	sort.Strings(out)
	return out
}

func safeJoin(p string) (string, bool) {
	p = strings.ReplaceAll(p, "\\", "/")
	p = strings.TrimPrefix(p, "/")
	clean := filepath.ToSlash(filepath.Clean(p))
	if clean == "." || clean == ".." || clean == "" || strings.HasPrefix(clean, "../") || strings.Contains(clean, "/../") {
		return "", false
	}
	return clean, true
}
