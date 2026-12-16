// Package project writes decompiled source files into a project-shaped tree.
package project

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"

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
type writeJob struct {
	path    string
	dst     string
	content []byte
	merge   bool
	first   bool
	err     error
}

func (w *Writer) Add(files []decomp.SourceFile, source string) error {
	if len(files) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(files))
	jobs := make([]writeJob, 0, len(files))
	dirs := map[string]bool{}
	for _, f := range files {
		p, ok := safeJoin(f.Path)
		if !ok {
			continue
		}
		if seen[p] {
			// Preserve precise ordering semantics for duplicate paths supplied
			// in one Add call by falling back to the sequential writer.
			return w.addSequential(files, source)
		}
		seen[p] = true
		dst := filepath.Join(w.Root, filepath.FromSlash(p))
		jobs = append(jobs, writeJob{
			path:    p,
			dst:     dst,
			content: f.Content,
			merge:   w.written[p],
			first:   !w.written[p],
		})
		dirs[filepath.Dir(dst)] = true
	}
	for dir := range dirs {
		if err := os.MkdirAll(dir, 0755); err != nil {
			return err
		}
	}
	workers := min(runtime.GOMAXPROCS(0), 32, len(jobs))
	if workers <= 1 {
		for i := range jobs {
			w.writeJob(&jobs[i], source)
		}
	} else {
		next := make(chan int)
		var wg sync.WaitGroup
		for range workers {
			wg.Go(func() {
				for i := range next {
					w.writeJob(&jobs[i], source)
				}
			})
		}
		for i := range jobs {
			next <- i
		}
		close(next)
		wg.Wait()
	}
	for i := range jobs {
		j := &jobs[i]
		if j.err != nil {
			return j.err
		}
		if j.first {
			w.written[j.path] = true
			w.Files = append(w.Files, j.path)
		}
	}
	return nil
}

func (w *Writer) writeJob(j *writeJob, source string) {
	content := j.content
	if j.merge {
		existing, err := os.ReadFile(j.dst)
		if err != nil {
			j.err = err
			return
		}
		marker := []byte(fmt.Sprintf("\n// ---- merged from %s ----\n", source))
		merged := make([]byte, 0, len(existing)+len(marker)+len(content))
		merged = append(merged, existing...)
		merged = append(merged, marker...)
		merged = append(merged, content...)
		content = merged
	}
	if err := os.WriteFile(j.dst, content, 0644); err != nil {
		j.err = err
	}
}

func (w *Writer) addSequential(files []decomp.SourceFile, source string) error {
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
