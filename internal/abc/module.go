package abc

import "strings"

// ModuleImport is one regular or namespace import from a module record.
type ModuleImport struct {
	Namespace    bool
	LocalName    string
	ImportName   string
	Request      string
	RequestIndex uint16
}

// ModuleExport is one local, indirect, or star export.
type ModuleExport struct {
	Kind       string // local, indirect, star
	LocalName  string
	ExportName string
	ImportName string
	Request    string
	RequestIdx uint16
}

// ModuleData is the decoded module record referenced by a class's
// moduleRecordIdx field. It describes imports/exports and module requests.
type ModuleData struct {
	Offset   uint32
	Requests []string
	Imports  []ModuleImport
	Exports  []ModuleExport

	externalNames map[uint8]string
}

// ModuleDataForClass returns the module record of a class, or nil.
func (f *File) ModuleDataForClass(c *Class) *ModuleData {
	if c == nil {
		return nil
	}
	for _, fl := range c.Fields {
		if !strings.Contains(fl.Name, "moduleRecordIdx") || fl.Value == nil {
			continue
		}
		off := uint32(fl.Value.Uint)
		if fl.Value.Kind == "int" {
			off = uint32(fl.Value.Int)
		}
		if !f.IsValidEntity(off) {
			return nil
		}
		if md, err := f.ParseModuleData(off); err == nil {
			return md
		}
	}
	return nil
}

// ParseModuleData decodes a module record literal array.
func (f *File) ParseModuleData(off uint32) (md *ModuleData, err error) {
	if v, ok := f.moduleCache.Load(off); ok {
		return v.(*ModuleData), nil
	}
	defer func() {
		if r := recover(); r != nil {
			if pe, ok := r.(*parseError); ok {
				err = pe
				return
			}
			panic(r)
		}
	}()
	if !f.IsValidEntity(off) {
		return nil, &parseError{off: off, msg: "invalid module record offset"}
	}
	r := &reader{data: f.Data, off: off}
	_ = r.u32() // literal count
	n := r.u32()
	if n > 1_000_000 {
		return nil, &parseError{off: off, msg: "module request count out of range"}
	}
	md = &ModuleData{Offset: off}
	for range n {
		md.Requests = append(md.Requests, NormalizeModuleRequest(f.String(r.u32())))
	}
	regularStart := len(md.Imports)
	n = r.u32()
	for range n {
		imp := ModuleImport{}
		imp.LocalName = f.String(r.u32())
		imp.ImportName = f.String(r.u32())
		imp.RequestIndex = r.u16()
		imp.Request = md.request(imp.RequestIndex)
		md.Imports = append(md.Imports, imp)
	}
	regularCount := len(md.Imports) - regularStart
	n = r.u32()
	for range n {
		imp := ModuleImport{Namespace: true}
		imp.LocalName = f.String(r.u32())
		imp.RequestIndex = r.u16()
		imp.Request = md.request(imp.RequestIndex)
		md.Imports = append(md.Imports, imp)
	}
	_ = regularCount
	n = r.u32()
	for range n {
		ex := ModuleExport{Kind: "local"}
		ex.LocalName = f.String(r.u32())
		ex.ExportName = f.String(r.u32())
		md.Exports = append(md.Exports, ex)
	}
	n = r.u32()
	for range n {
		ex := ModuleExport{Kind: "indirect"}
		ex.ExportName = f.String(r.u32())
		ex.ImportName = f.String(r.u32())
		ex.RequestIdx = r.u16()
		ex.Request = md.request(ex.RequestIdx)
		md.Exports = append(md.Exports, ex)
	}
	n = r.u32()
	for range n {
		ex := ModuleExport{Kind: "star"}
		ex.RequestIdx = r.u16()
		ex.Request = md.request(ex.RequestIdx)
		md.Exports = append(md.Exports, ex)
	}
	md.externalNames = md.buildExternalModuleNames()
	f.moduleCache.Store(off, md)
	return md, nil
}

func (md *ModuleData) request(i uint16) string {
	if int(i) < len(md.Requests) {
		return md.Requests[i]
	}
	return ""
}

// NormalizeModuleRequest strips compiler-internal prefixes from a module
// request string, e.g. "@normalized:Y&&&libnfcprobe.so&" -> "libnfcprobe.so".
func NormalizeModuleRequest(s string) string {
	s = strings.TrimPrefix(s, "@normalized:")
	if i := strings.Index(s, "&&&"); i >= 0 {
		s = s[i+3:]
	}
	s = strings.TrimSuffix(s, "&")
	return s
}

// ExternalModuleNames maps ldexternalmodulevar slots to local import names.
// The slot is the import table index (0-based), matching the module
// environment prepared by the runtime; this holds for both legacy and current
// ABC versions.
func (md *ModuleData) ExternalModuleNames() map[uint8]string {
	if md == nil {
		return map[uint8]string{}
	}
	if md.externalNames != nil {
		return md.externalNames
	}
	return md.buildExternalModuleNames()
}

func (md *ModuleData) buildExternalModuleNames() map[uint8]string {
	out := map[uint8]string{}
	if md == nil {
		return out
	}
	for i, imp := range md.Imports {
		if i > 255 || imp.LocalName == "" {
			continue
		}
		out[uint8(i)] = imp.LocalName
	}
	return out
}

// LocalExportNames maps ldlocalmodulevar/stmodulevar slots to names.
func (md *ModuleData) LocalExportNames() map[uint8]string {
	out := map[uint8]string{}
	if md == nil {
		return out
	}
	for i, ex := range md.Exports {
		if i > 255 {
			break
		}
		name := ex.LocalName
		if name == "" {
			name = ex.ExportName
		}
		if name != "" {
			out[uint8(i)] = name
		}
	}
	return out
}

// NativeImports returns imports whose request is a native shared library.
func (md *ModuleData) NativeImports() []ModuleImport {
	if md == nil {
		return nil
	}
	var out []ModuleImport
	for _, imp := range md.Imports {
		low := strings.ToLower(imp.Request)
		if strings.HasSuffix(low, ".so") || strings.HasSuffix(low, ".dylib") || strings.HasSuffix(low, ".dll") {
			out = append(out, imp)
		}
	}
	return out
}
