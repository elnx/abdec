// Package hap reads OpenHarmony HAP/HSP archives and lays their contents out
// in an ArkTS project-shaped directory tree.
package hap

import (
	"archive/zip"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
)

// ABC is one bytecode file inside the archive.
type ABC struct {
	Name string
	Data []byte
}

// Entry is a non-ABC archive member.
type Entry struct {
	Name string
	Data []byte
	Mode os.FileMode
}

// Archive is a parsed HAP/HSP.
type Archive struct {
	Path       string
	ModuleName string
	ABCs       []ABC
	Files      []Entry
}

// IsHAP reports whether data looks like a ZIP archive.
func IsHAP(data []byte) bool {
	return len(data) >= 4 && bytes.Equal(data[:4], []byte{'P', 'K', 3, 4})
}

// Open reads a HAP/HSP file. Archive members are decompressed with a bounded
// worker pool; the resulting order is preserved.
func Open(p string) (*Archive, error) {
	zr, err := zip.OpenReader(p)
	if err != nil {
		return nil, err
	}
	defer zr.Close()
	a := &Archive{Path: p, ModuleName: "entry"}
	type item struct {
		file  *zip.File
		name  string
		isABC bool
		idx   int
		mode  os.FileMode
	}
	var items []item
	for _, f := range zr.File {
		name := filepath.ToSlash(f.Name)
		if strings.HasSuffix(name, "/") {
			continue
		}
		clean, ok := safePath(name)
		if !ok {
			continue
		}
		if strings.HasSuffix(strings.ToLower(clean), ".abc") {
			items = append(items, item{file: f, name: clean, isABC: true, idx: len(a.ABCs)})
			a.ABCs = append(a.ABCs, ABC{Name: clean})
			continue
		}
		mode := f.Mode()
		if mode == 0 {
			mode = 0644
		}
		items = append(items, item{file: f, name: clean, idx: len(a.Files), mode: mode})
		a.Files = append(a.Files, Entry{Name: clean, Mode: mode})
	}
	if len(items) == 0 {
		return a, nil
	}
	workers := max(min(runtime.GOMAXPROCS(0), 16), 1)
	jobs := make(chan int)
	var wg sync.WaitGroup
	var mu sync.Mutex
	var firstErr error
	for range workers {
		wg.Go(func() {
			for i := range jobs {
				it := items[i]
				rc, err := it.file.Open()
				var data []byte
				if err == nil {
					if size := it.file.UncompressedSize64; size > 0 && size <= uint64(^uint(0)>>1) {
						buf := bytes.NewBuffer(make([]byte, 0, int(size)))
						_, err = buf.ReadFrom(rc)
						data = buf.Bytes()
					} else {
						data, err = io.ReadAll(rc)
					}
					rc.Close()
				}
				if err != nil {
					mu.Lock()
					if firstErr == nil {
						firstErr = err
					}
					mu.Unlock()
					continue
				}
				if it.isABC {
					a.ABCs[it.idx].Data = data
				} else {
					a.Files[it.idx].Data = data
				}
			}
		})
	}
	for i := range items {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	if firstErr != nil {
		return nil, firstErr
	}
	for _, f := range a.Files {
		if strings.EqualFold(path.Base(f.Name), "module.json") && path.Dir(f.Name) == "." {
			var doc struct {
				Module struct {
					Name string `json:"name"`
				} `json:"module"`
			}
			if err := json.Unmarshal(f.Data, &doc); err == nil && doc.Module.Name != "" {
				a.ModuleName = doc.Module.Name
			}
			break
		}
	}
	return a, nil
}

func safePath(name string) (string, bool) {
	name = strings.TrimPrefix(filepath.ToSlash(name), "/")
	name = path.Clean(name)
	if name == "." || name == "" || strings.HasPrefix(name, "../") || strings.Contains(name, "/../") {
		return "", false
	}
	return name, true
}

// Extract lays the archive's non-ABC files out as an ArkTS project:
//
//	<module>/src/main/module.json5
//	<module>/src/main/resources/...
//	<module>/src/main/ets/*.abc
//	<module>/libs/...
func (a *Archive) Extract(root string) error {
	return a.ExtractWithWorkers(root, 8)
}

// ExtractWithWorkers lays the archive out with a bounded file-write pool.
func (a *Archive) ExtractWithWorkers(root string, workers int) error {
	module := a.ModuleName
	if module == "" {
		module = "entry"
	}
	type task struct {
		path string
		data []byte
		mode os.FileMode
	}
	var tasks []task
	for _, abc := range a.ABCs {
		tasks = append(tasks, task{path: filepath.Join(root, module, "src", "main", abc.Name), data: abc.Data, mode: 0644})
	}
	for _, f := range a.Files {
		rel := f.Name
		switch {
		case rel == "module.json" || rel == "module.json5":
			p := filepath.Join(root, module, "src", "main")
			tasks = append(tasks,
				task{path: filepath.Join(p, "module.json5"), data: f.Data, mode: 0644},
				task{path: filepath.Join(p, "module.json"), data: f.Data, mode: 0644})
		case strings.HasPrefix(rel, "resources/"):
			tasks = append(tasks, task{path: filepath.Join(root, module, "src", "main", rel), data: f.Data, mode: f.Mode})
		case rel == "resources.index":
			tasks = append(tasks, task{path: filepath.Join(root, module, "src", "main", rel), data: f.Data, mode: 0644})
		case strings.HasPrefix(rel, "libs/"):
			tasks = append(tasks, task{path: filepath.Join(root, module, rel), data: f.Data, mode: f.Mode})
		case strings.HasPrefix(rel, "ets/"):
			tasks = append(tasks, task{path: filepath.Join(root, module, "src", "main", rel), data: f.Data, mode: f.Mode})
		case rel == "pack.info" || rel == "pkgSdkInfo.json" || rel == ".pages.info":
			tasks = append(tasks, task{path: filepath.Join(root, module, "src", "main", rel), data: f.Data, mode: 0644})
		default:
			tasks = append(tasks, task{path: filepath.Join(root, module, "src", "main", rel), data: f.Data, mode: f.Mode})
		}
	}
	if workers < 1 {
		workers = 1
	}
	if workers > len(tasks) {
		workers = len(tasks)
	}
	jobs := make(chan int)
	var wg sync.WaitGroup
	var mu sync.Mutex
	var firstErr error
	for range workers {
		wg.Go(func() {
			for i := range jobs {
				t := tasks[i]
				if err := writeFile(t.path, t.data, t.mode); err != nil {
					mu.Lock()
					if firstErr == nil {
						firstErr = err
					}
					mu.Unlock()
				}
			}
		})
	}
	for i := range tasks {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	return firstErr
}

func writeFile(p string, data []byte, mode os.FileMode) error {
	if err := os.MkdirAll(filepath.Dir(p), 0755); err != nil {
		return err
	}
	return os.WriteFile(p, data, mode)
}

// Describe returns a short human-readable archive summary.
func (a *Archive) Describe() string {
	return fmt.Sprintf("hap module=%s abc=%d files=%d", a.ModuleName, len(a.ABCs), len(a.Files))
}
