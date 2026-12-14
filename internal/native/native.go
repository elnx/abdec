// Package native inspects native shared libraries bundled in a HAP.
package native

import (
	"bytes"
	"debug/elf"
	"path"
	"strings"
)

// Info describes a native library and whether it looks like a NAPI module.
type Info struct {
	Path   string `json:"path"`
	NAPI   bool   `json:"napi"`
	Module string `json:"module,omitempty"`
}

// Inspect parses an ELF shared library. NAPI modules import
// napi_module_register and/or napi_define_properties from libace_napi.z.so.
func Inspect(name string, data []byte) Info {
	info := Info{Path: name}
	base := path.Base(name)
	base = strings.TrimSuffix(base, path.Ext(base))
	base = strings.TrimPrefix(base, "lib")
	info.Module = base
	f, err := elf.NewFile(bytes.NewReader(data))
	if err != nil {
		return info
	}
	defer f.Close()
	imports, _ := f.ImportedSymbols()
	for _, imp := range imports {
		if imp.Name == "napi_module_register" || imp.Name == "napi_define_properties" {
			info.NAPI = true
			break
		}
	}
	return info
}
