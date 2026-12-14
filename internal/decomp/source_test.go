package decomp

import (
	"bytes"
	"encoding/binary"
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const fixturePath = "../../testdata/structure_default_api.abc"

func openFixture(t *testing.T) *abc.File {
	t.Helper()
	data, err := os.ReadFile(fixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

func TestClassSourcePath(t *testing.T) {
	cases := []struct {
		name   string
		desc   string
		src    string
		module string
		want   string
	}{
		{
			name: "source info",
			desc: "Lcom/example/ets/pages/Index;",
			src:  "entry|entry|1.0.0|src/main/ets/pages/Index.ts",
			want: "entry/src/main/ets/pages/Index.ets",
		},
		{
			name: "windows separators",
			desc: "Lcom/example/ets/pages/Index;",
			src:  `entry|entry|1.0.0|src\main\ets\pages\Index.ts`,
			want: "entry/src/main/ets/pages/Index.ets",
		},
		{
			name:   "ets prefix",
			desc:   "Lcom/example/ets/pages/Index;",
			src:    "ets/pages/Index.ts",
			module: "entry",
			want:   "entry/src/main/ets/pages/Index.ets",
		},
		{
			name:   "descriptor fallback",
			desc:   "Lcom/example/ets/pages/Index;",
			module: "entry",
			want:   "entry/src/main/ets/pages/Index.ets",
		},
		{
			name:   "traversal is ignored",
			desc:   "Lfoo/Bar;",
			src:    "../../outside/Evil.ts",
			module: "entry",
			want:   "entry/src/main/ets/Bar.ets",
		},
		{
			name:   "global record",
			desc:   "L_GLOBAL;",
			module: "entry",
			want:   "entry/src/main/ets/_GLOBAL.ets",
		},
		{
			name:   "pkg_modules",
			desc:   "Lpkg_modules/foo/bar;",
			module: "entry",
			want:   "pkg_modules/foo/bar.ets",
		},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			got := classSourcePath(&abc.Class{Descriptor: c.desc, SourceFile: c.src}, c.module)
			if got != c.want {
				t.Fatalf("classSourcePath(%q, %q) = %q, want %q", c.src, c.module, got, c.want)
			}
		})
	}
}

func TestBuildProjectFixture(t *testing.T) {
	f := openFixture(t)
	files, stats, warnings := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 1)
	if len(warnings) != 0 {
		t.Fatalf("warnings: %v", warnings)
	}
	if len(files) != 1 || files[0].Path != "entry/src/main/ets/_GLOBAL.ets" {
		t.Fatalf("unexpected files: %+v", files)
	}
	if stats.Classes != 1 || stats.Methods != 9 || stats.Files != 1 {
		t.Fatalf("unexpected stats: %+v", stats)
	}
	want, err := os.ReadFile("../../testdata/structure_default_api.ets")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(files[0].Content, want) {
		t.Fatalf("output mismatch:\n--- got ---\n%s\n--- want ---\n%s", files[0].Content, want)
	}
}

func TestBuildProjectWorkerCountDoesNotChangeOutput(t *testing.T) {
	f := openFixture(t)
	one, _, _ := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 1)
	many, _, _ := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 8)
	if len(one) != len(many) {
		t.Fatalf("file counts differ: %d vs %d", len(one), len(many))
	}
	for i := range one {
		if one[i].Path != many[i].Path || !bytes.Equal(one[i].Content, many[i].Content) {
			t.Fatalf("file %d differs between worker counts", i)
		}
	}
}

func TestRenderMethodBodyBindsArgs(t *testing.T) {
	m := &abc.Method{Code: &abc.Code{NumArgs: 2}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: &Result{Decls: []string{"a0", "a1", "v0"}}}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a0 = args[0], a1 = args[1];\n    let v0: any;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestRenderMethodBodyArgsOnlyDecls(t *testing.T) {
	m := &abc.Method{Code: &abc.Code{NumArgs: 2}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: &Result{Decls: []string{"a0", "a1"}}}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a0 = args[0], a1 = args[1];\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestRenderMethodBodyNoArgs(t *testing.T) {
	m := &abc.Method{Code: &abc.Code{}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: &Result{Decls: []string{"v0", "a0"}}}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let v0: any, a0: any;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestModuleImportRendering(t *testing.T) {
	imports := []abc.ModuleImport{
		{LocalName: "def", ImportName: "default", Request: "./a"},
		{LocalName: "renamed", ImportName: "orig", Request: "./b"},
		{LocalName: "same", ImportName: "same", Request: "./c"},
		{Namespace: true, LocalName: "ns", Request: "./d"},
		{LocalName: "", ImportName: "ignored", Request: "./e"},
	}
	var b strings.Builder
	for _, imp := range appendUniqueModuleImports(nil, imports) {
		if line := moduleImportLine(imp); line != "" {
			b.WriteString(line)
			b.WriteByte('\n')
		}
	}
	want := "import def from './a';\n" +
		"import { orig as renamed } from './b';\n" +
		"import { same } from './c';\n" +
		"import * as ns from './d';\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestModuleImportDedupAndNativeFilter(t *testing.T) {
	md := &abc.ModuleData{Imports: []abc.ModuleImport{
		{LocalName: "a", ImportName: "default", Request: "./x"},
		{LocalName: "b", ImportName: "default", Request: "libfoo.so"},
		{LocalName: "c", ImportName: "default", Request: "libfoo.dylib"},
		{LocalName: "d", ImportName: "default", Request: "libfoo.dll"},
	}}
	regular := regularModuleImports(md)
	if len(regular) != 1 || regular[0].LocalName != "a" {
		t.Fatalf("unexpected regular imports: %+v", regular)
	}
	got := appendUniqueModuleImports(nil, regular)
	got = appendUniqueModuleImports(got, regular)
	if len(got) != 1 || got[0] != regular[0] {
		t.Fatalf("got %+v, want %+v", got, regular)
	}
}

func TestModuleExportRendering(t *testing.T) {
	cases := []struct {
		name string
		ex   abc.ModuleExport
		want string
	}{
		{"local", abc.ModuleExport{Kind: "local", LocalName: "foo", ExportName: "foo"}, "export { foo };\n"},
		{"local renamed", abc.ModuleExport{Kind: "local", LocalName: "foo", ExportName: "bar"}, "export { foo as bar };\n"},
		{"indirect", abc.ModuleExport{Kind: "indirect", ImportName: "baz", ExportName: "baz", Request: "./x"}, "export { baz } from './x';\n"},
		{"indirect renamed", abc.ModuleExport{Kind: "indirect", ImportName: "baz", ExportName: "qux", Request: "./x"}, "export { baz as qux } from './x';\n"},
		{"star", abc.ModuleExport{Kind: "star", Request: "./y"}, "export * from './y';\n"},
		{"empty local", abc.ModuleExport{Kind: "local"}, ""},
		{"empty star", abc.ModuleExport{Kind: "star"}, ""},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			got := moduleExportLine(c.ex)
			if got != "" {
				got += "\n"
			}
			if got != c.want {
				t.Fatalf("got %q, want %q", got, c.want)
			}
		})
	}
}

func TestModuleExportDedup(t *testing.T) {
	exports := []abc.ModuleExport{
		{Kind: "local", LocalName: "foo", ExportName: "foo"},
		{Kind: "local", LocalName: "foo", ExportName: ""},
		{Kind: "star", Request: "./x"},
		{Kind: "star", Request: "./x"},
	}
	got := appendUniqueModuleExports(nil, exports)
	if len(got) != 2 {
		t.Fatalf("got %d exports, want 2: %+v", len(got), got)
	}
}

func TestCollectModuleDataFromRecord(t *testing.T) {
	data := make([]byte, 0x400)
	putString := func(off uint32, s string) uint32 {
		data[off] = byte(len(s)<<1 | 1)
		copy(data[off+1:], s)
		return off
	}
	const (
		libOff     = 0x40
		reqAOff    = 0x50
		nameXOff   = 0x60
		nameX2Off  = 0x70
		defNameOff = 0x80
		nameYOff   = 0x90
		nameZOff   = 0xa0
		recordOff  = 0x200
	)
	putString(libOff, "libfoo.so")
	putString(reqAOff, "./a")
	putString(nameXOff, "x")
	putString(nameX2Off, "x2")
	putString(defNameOff, "default")
	putString(nameYOff, "y")
	putString(nameZOff, "z")
	pos := uint32(recordOff)
	u32 := func(v uint32) { binary.LittleEndian.PutUint32(data[pos:], v); pos += 4 }
	u16 := func(v uint16) { binary.LittleEndian.PutUint16(data[pos:], v); pos += 2 }
	u32(0) // literal count
	u32(2) // requests
	u32(libOff)
	u32(reqAOff)
	u32(2) // regular imports
	u32(nameXOff)
	u32(defNameOff)
	u16(1)
	u32(nameX2Off)
	u32(nameYOff)
	u16(0)
	u32(0) // namespace imports
	u32(1) // local exports
	u32(nameXOff)
	u32(nameXOff)
	u32(1) // indirect exports
	u32(nameZOff)
	u32(nameYOff)
	u16(1)
	u32(1) // star exports
	u16(0)

	f := &abc.File{Data: data, Header: abc.Header{FileSize: uint32(len(data))}}
	c := &abc.Class{
		ID:     1,
		Name:   "Widget",
		Fields: []*abc.Field{{Name: "moduleRecordIdx", Value: &abc.FieldValue{Kind: "u32", Uint: recordOff}}},
	}
	imports, exports := collectModuleData(f, []*abc.Class{c, c})
	if len(imports) != 1 || moduleImportLine(imports[0]) != "import x from './a';" {
		t.Fatalf("unexpected imports: %+v", imports)
	}
	want := []string{
		"export { x };",
		"export { y as z } from './a';",
		"export * from 'libfoo.so';",
	}
	if len(exports) != len(want) {
		t.Fatalf("got %d exports, want %d: %+v", len(exports), len(want), exports)
	}
	for i := range want {
		if got := moduleExportLine(exports[i]); got != want[i] {
			t.Fatalf("export %d = %q, want %q", i, got, want[i])
		}
	}
}

func TestRenderClassModifiers(t *testing.T) {
	f := &abc.File{Frozen: true}
	c := &abc.Class{
		ID:          7,
		Descriptor:  "Lcom/example/Widget;",
		Name:        "Widget",
		AccessFlags: accessAbstract,
		Fields: []*abc.Field{
			{Name: "count", TypeText: "number", AccessFlags: accessPrivate | accessStatic | accessFinal},
			{Name: "label", TypeText: "string", AccessFlags: accessProtected},
		},
		Methods: []*abc.Method{
			{Name: "build", AccessFlags: accessPrivate | accessStatic, Code: &abc.Code{NumArgs: 1}},
			{Name: "compute", AccessFlags: accessProtected | accessAbstract},
		},
	}
	cache := newMethodCache()
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	want := "// record: Lcom/example/Widget; (0x7)\n" +
		"export abstract class Widget {\n" +
		"  private static readonly count: number;\n" +
		"  protected label: string;\n\n" +
		"  private static build(...args: any[]): any {\n" +
		"    let a0 = args[0];\n" +
		"  }\n\n" +
		"  protected abstract compute(...args: any[]): any;\n\n" +
		"}\n\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}
