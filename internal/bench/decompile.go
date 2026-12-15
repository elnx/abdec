package bench

import (
	"archive/zip"
	"encoding/json"
	"fmt"
	"io"
	"path"
	"path/filepath"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/decomp"
	"github.com/elnx/abdec/internal/project"
)

type hapABC struct {
	name string
	data []byte
}

// DecompileHAP decompiles only the ABC files of a HAP. Resources and native
// libraries are not needed for source comparison and would add significant I/O
// to a corpus run.
func DecompileHAP(hapPath, outDir string, workers int) ([]string, error) {
	if workers < 1 {
		workers = 1
	}
	module, abcs, err := openHAP(hapPath)
	if err != nil {
		return nil, err
	}
	w := project.New(outDir)
	built := 0
	var failures []string
	compiled := map[string]bool{}
	for _, a := range abcs {
		f, err := abc.Open(a.data)
		if err != nil {
			failures = append(failures, fmt.Sprintf("%s: %v", a.name, err))
			continue
		}
		for _, c := range f.Classes {
			if strings.HasPrefix(c.Descriptor, "L@") || strings.HasPrefix(c.Descriptor, "[") ||
				strings.HasPrefix(c.Name, "_ES") {
				continue
			}
			if p := decomp.SourcePath(c, module); p != "" {
				compiled[p] = true
			}
		}
		files, _, _ := decomp.BuildProjectWithWorkers(f, a.name, module, workers)
		if err := w.Add(files, a.name); err != nil {
			return nil, err
		}
		built++
	}
	if built == 0 {
		return nil, fmt.Errorf("no abc decompiled in %s: %s", hapPath, strings.Join(failures, "; "))
	}
	sources := make([]string, 0, len(compiled))
	for p := range compiled {
		sources = append(sources, p)
	}
	sort.Strings(sources)
	return sources, nil
}

func openHAP(p string) (string, []hapABC, error) {
	zr, err := zip.OpenReader(p)
	if err != nil {
		return "", nil, err
	}
	defer zr.Close()
	module := "entry"
	var abcs []hapABC
	for _, f := range zr.File {
		if f.FileInfo().IsDir() {
			continue
		}
		name := path.Clean(strings.TrimPrefix(filepath.ToSlash(f.Name), "/"))
		if name == "." || name == "" || strings.HasPrefix(name, "../") || strings.Contains(name, "/../") {
			continue
		}
		lower := strings.ToLower(name)
		switch {
		case name == "module.json":
			data, err := readZipFile(f, 8<<20)
			if err != nil {
				continue
			}
			var doc struct {
				Module struct {
					Name string `json:"name"`
				} `json:"module"`
			}
			if json.Unmarshal(data, &doc) == nil && doc.Module.Name != "" {
				module = doc.Module.Name
			}
		case strings.HasSuffix(lower, ".abc"):
			data, err := readZipFile(f, 1<<30)
			if err != nil {
				return "", nil, fmt.Errorf("%s: %w", name, err)
			}
			abcs = append(abcs, hapABC{name: name, data: data})
		}
	}
	if len(abcs) == 0 {
		return "", nil, fmt.Errorf("no .abc file in %s", p)
	}
	sort.Slice(abcs, func(i, j int) bool { return abcs[i].name < abcs[j].name })
	return module, abcs, nil
}

func readZipFile(f *zip.File, limit int64) ([]byte, error) {
	rc, err := f.Open()
	if err != nil {
		return nil, err
	}
	defer rc.Close()
	return io.ReadAll(io.LimitReader(rc, limit))
}
