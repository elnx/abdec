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
	Path    string   `json:"path"`
	NAPI    bool     `json:"napi"`
	Module  string   `json:"module,omitempty"`
	Class   string   `json:"class,omitempty"`
	Machine string   `json:"machine,omitempty"`
	SOName  string   `json:"soname,omitempty"`
	Needed  []string `json:"needed,omitempty"`
	Imports int      `json:"imports,omitempty"`
	Exports int      `json:"exports,omitempty"`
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
	switch f.Class {
	case elf.ELFCLASS32:
		info.Class = "ELF32"
	case elf.ELFCLASS64:
		info.Class = "ELF64"
	}
	info.Machine = f.Machine.String()
	if soname, err := f.DynString(elf.DT_SONAME); err == nil && len(soname) > 0 {
		info.SOName = soname[0]
	}
	if needed, err := f.ImportedLibraries(); err == nil && len(needed) > 0 {
		info.Needed = needed
	}
	imports, _ := f.ImportedSymbols()
	info.Imports = len(imports)
	for _, imp := range imports {
		if imp.Name == "napi_module_register" || imp.Name == "napi_define_properties" {
			info.NAPI = true
			break
		}
	}
	if syms, err := f.DynamicSymbols(); err == nil {
		for _, sym := range syms {
			if sym.Section != elf.SHN_UNDEF {
				info.Exports++
			}
		}
	}
	return info
}
