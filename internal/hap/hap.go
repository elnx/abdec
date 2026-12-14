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
	"strings"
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

// Open reads a HAP/HSP file.
func Open(p string) (*Archive, error) {
	zr, err := zip.OpenReader(p)
	if err != nil {
		return nil, err
	}
	defer zr.Close()
	a := &Archive{Path: p, ModuleName: "entry"}
	var moduleJSON []byte
	for _, f := range zr.File {
		name := filepath.ToSlash(f.Name)
		if strings.HasSuffix(name, "/") {
			continue
		}
		clean, ok := safePath(name)
		if !ok {
			continue
		}
		rc, err := f.Open()
		if err != nil {
			return nil, err
		}
		data, err := io.ReadAll(rc)
		rc.Close()
		if err != nil {
			return nil, err
		}
		if strings.EqualFold(path.Base(clean), "module.json") && path.Dir(clean) == "." {
			moduleJSON = data
		}
		if strings.HasSuffix(strings.ToLower(clean), ".abc") {
			a.ABCs = append(a.ABCs, ABC{Name: clean, Data: data})
			continue
		}
		mode := f.Mode()
		if mode == 0 {
			mode = 0644
		}
		a.Files = append(a.Files, Entry{Name: clean, Data: data, Mode: mode})
	}
	if moduleJSON != nil {
		var doc struct {
			Module struct {
				Name string `json:"name"`
			} `json:"module"`
		}
		if err := json.Unmarshal(moduleJSON, &doc); err == nil && doc.Module.Name != "" {
			a.ModuleName = doc.Module.Name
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
	module := a.ModuleName
	if module == "" {
		module = "entry"
	}
	for _, abc := range a.ABCs {
		if err := writeFile(filepath.Join(root, module, "src", "main", abc.Name), abc.Data, 0644); err != nil {
			return err
		}
	}
	for _, f := range a.Files {
		rel := f.Name
		switch {
		case rel == "module.json" || rel == "module.json5":
			if err := writeFile(filepath.Join(root, module, "src", "main", "module.json5"), f.Data, 0644); err != nil {
				return err
			}
			if err := writeFile(filepath.Join(root, module, "src", "main", "module.json"), f.Data, 0644); err != nil {
				return err
			}
		case strings.HasPrefix(rel, "resources/"):
			if err := writeFile(filepath.Join(root, module, "src", "main", rel), f.Data, f.Mode); err != nil {
				return err
			}
		case rel == "resources.index":
			if err := writeFile(filepath.Join(root, module, "src", "main", rel), f.Data, 0644); err != nil {
				return err
			}
		case strings.HasPrefix(rel, "libs/"):
			if err := writeFile(filepath.Join(root, module, rel), f.Data, f.Mode); err != nil {
				return err
			}
		case strings.HasPrefix(rel, "ets/"):
			if err := writeFile(filepath.Join(root, module, "src", "main", rel), f.Data, f.Mode); err != nil {
				return err
			}
		case rel == "pack.info" || rel == "pkgSdkInfo.json" || rel == ".pages.info":
			if err := writeFile(filepath.Join(root, module, "src", "main", rel), f.Data, 0644); err != nil {
				return err
			}
		default:
			if err := writeFile(filepath.Join(root, module, "src", "main", rel), f.Data, f.Mode); err != nil {
				return err
			}
		}
	}
	return nil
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
