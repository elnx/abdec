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
	if stats.UnsupportedComments != 0 || stats.UnknownOpcodeComments != 0 {
		t.Fatalf("unexpected diagnostics: %+v", stats)
	}
	want, err := os.ReadFile("../../testdata/structure_default_api.ets")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(files[0].Content, want) {
		t.Fatalf("output mismatch:\n--- got ---\n%s\n--- want ---\n%s", files[0].Content, want)
	}
}

func TestCountGeneratedDiagnostics(t *testing.T) {
	text := "  // unsupported callruntime.callinit at 0x1\n" +
		"    // unknown opcode 0xff\n" +
		"let s = \"unsupported protocol\";\n" +
		"this.unsupported = 1;\n"
	unsupported, unknown := countGeneratedDiagnostics(text)
	if unsupported != 1 || unknown != 1 {
		t.Fatalf("counts = %d, %d, want 1, 1", unsupported, unknown)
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
	cache.m[m] = &methodEntry{res: &Result{
		Decls: []string{"a0", "a1", "v0"},
		Stmts: []Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a0"), R: varExpr("a1")}}},
	}}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a0 = args[0], a1 = args[1];\n    let v0: any;\n    return a0 + a1;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

// TestRenderMethodBodySynthesizesParamsWithoutDebugNames checks that a method
// with no debug parameter names renders deterministic parameter names instead
// of binding the argument alias prologue.
func TestRenderMethodBodyOmitsUnusedArgAliases(t *testing.T) {
	m := &abc.Method{Code: &abc.Code{NumArgs: 4}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: &Result{
		Stmts: []Stmt{&Return{Value: &Bin{Op: "*", L: varExpr("a3"), R: intExpr(2)}}},
	}}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    return arg0 * 2;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestRenderMethodBodyArgsOnlyDecls(t *testing.T) {
	m := &abc.Method{Code: &abc.Code{NumArgs: 2}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: &Result{
		Decls: []string{"a0", "a1"},
		Stmts: []Stmt{&Return{Value: varExpr("a1")}},
	}}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	// a0 is an argument alias, so it is never declared as a local, and it is
	// not bound either because the body does not read it.
	want := "    let a1 = args[1];\n    return a1;\n"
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

// TestClassMethodNamesShareDefinitionAndReference checks that method
// references reuse the names renderClass emits, including compiler-generated
// lambda names and the per-class duplicate numbering.
func TestClassMethodNamesShareDefinitionAndReference(t *testing.T) {
	c := &abc.Class{ID: 0x20, Name: "Widget", Methods: []*abc.Method{
		{ID: 0x21, ClassID: 0x20, Name: "#*#run"},
		{ID: 0x22, ClassID: 0x20, Name: "#*#makeAdder"},
		{ID: 0x23, ClassID: 0x20, Name: "nickname"},
		{ID: 0x24, ClassID: 0x20, Name: "nickname"},
		{ID: 0x25, ClassID: 0x20, Name: "func_main_0"},
	}}
	f := &abc.File{Frozen: true, ClassByID: map[uint32]*abc.Class{c.ID: c}}
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	out := b.String()
	wantNames := []string{"run", "makeAdder", "nickname", "nickname_2"}
	for _, n := range wantNames {
		decl := "  " + n + "(...args: any[]): any {"
		if !strings.Contains(out, decl) {
			t.Fatalf("missing definition %q:\n%s", decl, out)
		}
	}
	if strings.Contains(out, "func_main_0(") {
		t.Fatalf("module initializer rendered as a method:\n%s", out)
	}
	// MethodAt parses fresh methods for the same entity ids, so references
	// must resolve by id as well as by pointer.
	for i, want := range wantNames {
		ref := &abc.Method{ID: c.Methods[i].ID, ClassID: c.ID, Name: c.Methods[i].Name}
		if got := methodRefName(f, ref); got != want {
			t.Fatalf("reference to %q = %q, want %q", ref.Name, got, want)
		}
		if got := methodRefName(f, c.Methods[i]); got != want {
			t.Fatalf("definition reference to %q = %q, want %q", ref.Name, got, want)
		}
	}
}

// TestMethodReferenceMatchesDefinition renders a fixture whose module
// initializer exposes named compiler functions. The definition and reference
// must both preserve the source-level suffix (#*#run -> run), not collapse the
// function to $lambda.
func TestMethodReferenceMatchesDefinition(t *testing.T) {
	data, err := os.ReadFile("../../testdata/closure.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	files, _, warnings := BuildProjectWithWorkers(f, "closure.abc", "entry", 1)
	if len(warnings) != 0 {
		t.Fatalf("warnings: %v", warnings)
	}
	if len(files) != 1 {
		t.Fatalf("files = %d, want 1", len(files))
	}
	src := string(files[0].Content)
	if !strings.Contains(src, "export function run(): any {") {
		t.Fatalf("named function definition missing:\n%s", src)
	}
	if !strings.Contains(src, "function makeAdder(base: any): any {") {
		t.Fatalf("top-level helper definition missing:\n%s", src)
	}
	if !strings.Contains(src, "let add = (x: any): number => {") {
		t.Fatalf("nested local arrow missing:\n%s", src)
	}
	if strings.Contains(src, "class closure") {
		t.Fatalf("pure function module emitted a synthetic class wrapper:\n%s", src)
	}
	// The pure module wiring (including exports.run = run) is suppressed; the
	// inline `export function run` above carries the export instead.
	if strings.Contains(src, "$moduleMain") || strings.Contains(src, "exports.run = run;") {
		t.Fatalf("pure module wiring was not suppressed:\n%s", src)
	}
	if strings.Contains(src, "$lambda") {
		t.Fatalf("named function collapsed to a synthetic lambda name:\n%s", src)
	}
}

// TestMethodRefNameFallsBackSafely covers references whose owning class is not
// part of the parsed file: they keep the previous sanitized name instead of
// guessing a definition name.
func TestMethodRefNameFallsBackSafely(t *testing.T) {
	c := &abc.Class{ID: 0x30, Name: "Other", Methods: []*abc.Method{
		{ID: 0x31, ClassID: 0x30, Name: "helper"},
	}}
	f := &abc.File{Frozen: true, ClassByID: map[uint32]*abc.Class{c.ID: c}}
	orphan := &abc.Method{ID: 0x99, ClassID: 0x99, Name: "#*#lost"}
	if got := methodRefName(f, orphan); got != "lost" {
		t.Fatalf("orphan reference = %q, want %q", got, "lost")
	}
	if got := methodRefName(nil, orphan); got != "lost" {
		t.Fatalf("reference without a file = %q, want %q", got, "lost")
	}
	if got := methodRefName(f, &abc.Method{Name: "#*#"}); got != "$" {
		t.Fatalf("unnamed lambda reference = %q, want %q", got, "$")
	}
	// A method of another parsed class uses that class's rendered names.
	if got := methodRefName(f, &abc.Method{ID: 0x31, ClassID: 0x30, Name: "helper"}); got != "helper" {
		t.Fatalf("cross-class reference = %q, want %q", got, "helper")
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
		"  private build(...args: any[]): any {\n" +
		"  }\n\n" +
		"  protected abstract compute(...args: any[]): any;\n\n" +
		"}\n\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

// propExpr builds obj.name for receiver-inference tests.
func propExpr(obj, name string) Expr { return &Prop{Obj: varExpr(obj), Name: name} }

func TestInferReceiverIgnoresUserArgumentPropertyAccess(t *testing.T) {
	// a3 is a user parameter in the fixed three-hidden layout, even when it
	// is used as a property object. The hidden receiver slot a2 is unused
	// here, so no receiver is inferred.
	m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 4}}
	stmts := []Stmt{
		&ExprStmt{Value: &Bin{Op: "+", L: varExpr("a1"), R: varExpr("a0")}},
		&Assign{Target: propExpr("a3", "title"), Value: varExpr("a1")},
	}
	if recv, ok := inferReceiver(m, stmts, 4, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none for user argument a3", recv)
	}
}

func TestInferReceiverClassMethodUsesHiddenSlotA2(t *testing.T) {
	m := &abc.Method{Name: "#~@0>#run", Code: &abc.Code{NumArgs: 5}}
	stmts := []Stmt{
		&ExprStmt{Value: propExpr("a2", "x")},
		&ExprStmt{Value: propExpr("a3", "left")},
		&ExprStmt{Value: propExpr("a4", "right")},
	}
	recv, ok := inferReceiver(m, stmts, 5, rawIdentRefs(stmts))
	if !ok || recv != 2 {
		t.Fatalf("receiver = %d, %v; want 2, true", recv, ok)
	}
}

func TestInferReceiverFollowsCaptureAlias(t *testing.T) {
	m := &abc.Method{Name: "beginRun", Code: &abc.Code{NumArgs: 3}}
	stmts := []Stmt{
		&Let{Name: "$capture_a2", Decl: true},
		&Assign{Target: varExpr("$capture_a2"), Value: varExpr("a2")},
		&ExprStmt{Value: propExpr("$capture_a2", "running")},
	}
	recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts))
	if !ok || recv != 2 {
		t.Fatalf("receiver = %d, %v; want 2, true", recv, ok)
	}
	w := planBodyRewrite(m, &Result{Stmts: stmts})
	if w.skipArg != 2 || w.renames["$capture_a2"] != "this" || !w.aliases["$capture_a2"] {
		t.Fatalf("rewrite = %+v; want skipArg=2 and capture alias -> this", w)
	}
	out := dropReceiverAliasStmts(stmts, w.aliases)
	if len(out) != 1 {
		t.Fatalf("alias init/decl not dropped: %s", StmtsToString(out))
	}
}

func TestInferReceiverTiePrefersHigherIndex(t *testing.T) {
	m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 3}}
	stmts := []Stmt{
		&ExprStmt{Value: propExpr("a1", "x")},
		&ExprStmt{Value: propExpr("a2", "y")},
	}
	recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts))
	if !ok || recv != 2 {
		t.Fatalf("receiver = %d, %v; want 2, true", recv, ok)
	}
}

func TestInferReceiverCountsIndexAccess(t *testing.T) {
	m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 2}}
	stmts := []Stmt{&ExprStmt{Value: &Index{Obj: varExpr("a1"), Idx: intExpr(0)}}}
	recv, ok := inferReceiver(m, stmts, 2, rawIdentRefs(stmts))
	if !ok || recv != 1 {
		t.Fatalf("receiver = %d, %v; want 1, true", recv, ok)
	}
}

func TestInferReceiverRejectsDirectCallCallee(t *testing.T) {
	m := &abc.Method{Name: "$lambda", Code: &abc.Code{NumArgs: 3}}
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: propExpr("a2", "enable")},
		&If{Cond: propExpr("a2", "settings"), Then: []Stmt{
			&Try{
				Body: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("a2"), Args: []Expr{boolExpr(true)}}}},
				Catches: []Catch{{Param: "$e", Body: []Stmt{
					&While{Cond: boolExpr(true), Body: []Stmt{&ExprStmt{Value: propExpr("a2", "other")}}},
				}}},
			},
		}},
	}
	if recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none when argument is called directly", recv)
	}
}

func TestInferReceiverRejectsCalledDebugThis(t *testing.T) {
	m := &abc.Method{
		Name: "run",
		Code: &abc.Code{NumArgs: 3},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "this", Register: 2},
		}},
	}
	stmts := []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("a2"), Args: []Expr{boolExpr(true)}}}}
	if recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none for directly called debug this", recv)
	}
}

func TestRenderMethodBodyDoesNotRewriteCalledArg(t *testing.T) {
	m := &abc.Method{Name: "$lambda", Code: &abc.Code{NumArgs: 3}}
	res := &Result{Stmts: []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("a2"), Args: []Expr{boolExpr(true)}}},
		&ExprStmt{Value: propExpr("a2", "enable")},
	}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	got := b.String()
	want := "    let a2 = args[2];\n" +
		"    let $t0 = a2(true);\n" +
		"    a2.enable;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestInferReceiverNoCandidate(t *testing.T) {
	m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 3}}
	stmts := []Stmt{
		&Return{Value: &Bin{Op: "*", L: intExpr(7), R: varExpr("a0")}},
		&ExprStmt{Value: &Call{Callee: varExpr("a1"), Args: []Expr{varExpr("a0")}}},
	}
	if recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none", recv)
	}
}

func TestInferReceiverSkipsModuleMain(t *testing.T) {
	m := &abc.Method{Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	stmts := []Stmt{&ExprStmt{Value: propExpr("a2", "running")}}
	if recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none for module main", recv)
	}
}

func TestInferReceiverSkipsConstructorUsingThis(t *testing.T) {
	m := &abc.Method{Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	stmts := []Stmt{
		&Assign{Target: propExpr("this", "ready"), Value: boolExpr(true)},
		&ExprStmt{Value: propExpr("a2", "other")},
	}
	if recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none for constructor using this", recv)
	}
}

func TestInferReceiverUsesDebugThisLocal(t *testing.T) {
	// No property access names a receiver, but the local table does.
	m := &abc.Method{
		Name: "run",
		Code: &abc.Code{NumArgs: 3},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "funcObj", Register: 0},
			{Name: "newTarget", Register: 1},
			{Name: "this", Register: 2},
		}},
	}
	stmts := []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("a1"), Args: []Expr{varExpr("a2")}}}}
	recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts))
	if !ok || recv != 2 {
		t.Fatalf("receiver = %d, %v; want 2, true", recv, ok)
	}
}

func TestInferReceiverIgnoresAmbiguousDebugThis(t *testing.T) {
	m := &abc.Method{
		Name: "run",
		Code: &abc.Code{NumArgs: 4},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "this", Register: 2},
			{Name: "this", Register: 3},
		}},
	}
	stmts := []Stmt{&ExprStmt{Value: &Bin{Op: "+", L: varExpr("a0"), R: varExpr("a1")}}}
	if recv, ok := inferReceiver(m, stmts, 4, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none for ambiguous this local", recv)
	}
}

func TestInferReceiverVetoedByRawText(t *testing.T) {
	m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 3}}
	stmts := []Stmt{
		&ExprStmt{Value: propExpr("a2", "running")},
		&ExprStmt{Value: &Raw{Text: "callrest(`${a2}`, 0)"}},
	}
	if recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none when raw text mentions a2", recv)
	}
}

func TestRenderMethodBodyRewritesReceiver(t *testing.T) {
	m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 3}}
	res := &Result{
		Decls: []string{"$t0"},
		Stmts: []Stmt{
			&If{Cond: propExpr("a2", "running"), Then: []Stmt{&Return{}}},
			&Assign{Target: propExpr("a2", "running"), Value: boolExpr(true)},
			&Let{Name: "$t1", Decl: true, Value: &Call{Callee: propExpr("a1", "info"), Args: []Expr{varExpr("a1")}}},
		},
	}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	got := b.String()
	want := "    let a1 = args[1];\n" +
		"    let $t0: any;\n" +
		"    if (this.running) {\n" +
		"      return;\n" +
		"    }\n" +
		"    this.running = true;\n" +
		"    let $t1 = a1.info(a1);\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	if orig := StmtsToString(res.Stmts); !strings.Contains(orig, "a2.running") {
		t.Fatalf("cached statements were mutated:\n%s", orig)
	}
	// Rendering again must not bind a2 or rewrite twice.
	b.Reset()
	renderMethodBody(&b, nil, m, cache)
	if b.String() != got {
		t.Fatalf("second render differs:\n%s\nfirst:\n%s", b.String(), got)
	}
}

func TestRenderMethodBodyModuleMainKeepsArgs(t *testing.T) {
	m := &abc.Method{Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	res := &Result{Stmts: []Stmt{&ExprStmt{Value: propExpr("a2", "running")}}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a2 = args[2];\n    a2.running;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestRenderMethodBodyUsesDebugParamNames(t *testing.T) {
	m := &abc.Method{
		Name: "measure",
		Code: &abc.Code{NumArgs: 2},
		DebugInfo: &abc.DebugInfo{
			SourceFile: "demo.ets",
			LineStart:  12,
			Params:     []string{"count", "name"},
		},
	}
	res := &Result{
		Decls: []string{"v0"},
		Stmts: []Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a0"), R: varExpr("a1")}}},
	}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    // source: demo.ets:12\n" +
		"    let count = args[0], name = args[1];\n" +
		"    let v0: any;\n" +
		"    return count + name;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestRenderMethodBodyRejectsUnsafeParamNames(t *testing.T) {
	cases := []struct {
		name   string
		params []string
	}{
		{"duplicate", []string{"x", "x"}},
		{"reserved", []string{"class", "name"}},
		{"empty", []string{"", "name"}},
		{"shadows args", []string{"args", "name"}},
		{"placeholder", []string{"###", "name"}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			m := &abc.Method{
				Name:      "measure",
				Code:      &abc.Code{NumArgs: 2},
				DebugInfo: &abc.DebugInfo{Params: c.params},
			}
			res := &Result{Stmts: []Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a0"), R: varExpr("a1")}}}}
			cache := newMethodCache()
			cache.m[m] = &methodEntry{res: res}
			var b strings.Builder
			renderMethodBody(&b, nil, m, cache)
			want := "    let a0 = args[0], a1 = args[1];\n    return a0 + a1;\n"
			if b.String() != want {
				t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
			}
		})
	}
}

func TestRenderMethodBodySanitizesParamNames(t *testing.T) {
	m := &abc.Method{
		Name:      "measure",
		Code:      &abc.Code{NumArgs: 2},
		DebugInfo: &abc.DebugInfo{Params: []string{"a-b", "c.d"}},
	}
	res := &Result{Stmts: []Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a0"), R: varExpr("a1")}}}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a_b = args[0], c_d = args[1];\n    return a_b + c_d;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestRenderMethodBodyRewritesParamRenameMentionedByRaw(t *testing.T) {
	m := &abc.Method{
		Name:      "measure",
		Code:      &abc.Code{NumArgs: 2},
		DebugInfo: &abc.DebugInfo{Params: []string{"count", "name"}},
	}
	res := &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Raw{Text: "helper(a0)"}},
		&Return{Value: varExpr("a1")},
	}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let count = args[0], name = args[1];\n    helper(count);\n    return name;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

// TestRenderMethodBodyKeepsArgAliasMentionedByRaw checks that an argument
// alias read only through raw text is still bound: raw text is rendered
// verbatim, so the alias cannot be treated as unused.
func TestRenderMethodBodyKeepsArgAliasMentionedByRaw(t *testing.T) {
	m := &abc.Method{Code: &abc.Code{NumArgs: 3}}
	res := &Result{Stmts: []Stmt{&ExprStmt{Value: &Raw{Text: "Runtime.call(a1)"}}}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a1 = args[1];\n    Runtime.call(a1);\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestDebugSourceComment(t *testing.T) {
	cases := []struct {
		name string
		di   *abc.DebugInfo
		want string
	}{
		{"none", nil, ""},
		{"no file", &abc.DebugInfo{LineStart: 12}, ""},
		{"negative line", &abc.DebugInfo{SourceFile: "demo.ets", LineStart: -1}, ""},
		{"zero line", &abc.DebugInfo{SourceFile: "demo.ets"}, ""},
		{"simple", &abc.DebugInfo{SourceFile: "demo.ets", LineStart: 12}, "// source: demo.ets:12"},
		{"record path", &abc.DebugInfo{SourceFile: "entry|entry|1.0.0|src/main/ets/pages/Index.ts", LineStart: 27}, "// source: Index.ts:27"},
		{"windows path", &abc.DebugInfo{SourceFile: `src\pages\Demo.ets`, LineStart: 3}, "// source: Demo.ets:3"},
		{"control chars", &abc.DebugInfo{SourceFile: "a\nb.ets", LineStart: 1}, "// source: a b.ets:1"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			if got := debugSourceComment(c.di); got != c.want {
				t.Fatalf("got %q, want %q", got, c.want)
			}
		})
	}
}

func TestRenameStmtsTraversesDoWhileAndTry(t *testing.T) {
	stmts := []Stmt{
		&DoWhile{
			Cond: varExpr("a0"),
			Body: []Stmt{
				&Assign{Target: &Prop{Obj: varExpr("a1"), Name: "value"}, Value: varExpr("a0")},
			},
		},
		&Try{
			Body: []Stmt{&ExprStmt{Value: varExpr("a0")}},
			Catches: []Catch{{Body: []Stmt{
				&Assign{Target: &Prop{Obj: varExpr("a1"), Name: "error"}, Value: varExpr("a0")},
			}}},
		},
	}
	out := renameStmts(stmts, map[string]string{"a0": "this", "a1": "this"})
	got := StmtsToString(out)
	for _, want := range []string{"while (this)", "this.value = this", "this.error = this"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if counts := argPropertyUses(stmts, 2); counts[0] != 0 || counts[1] != 2 {
		t.Fatalf("argPropertyUses = %v, want a1 counted twice", counts)
	}
}

// TestMethodRefNameConstructorUsesClass covers a constructor reference: the
// definition renders as "constructor", but constructing the class must use the
// class name, not the pseudo-name "constructor".
func TestMethodRefNameConstructorUsesClass(t *testing.T) {
	c := &abc.Class{ID: 0x40, Name: "ProbeRunner", Methods: []*abc.Method{
		{ID: 0x41, ClassID: 0x40, Name: "#~@0=#ProbeRunner"},
	}}
	f := &abc.File{Frozen: true, ClassByID: map[uint32]*abc.Class{c.ID: c}}
	for _, m := range []*abc.Method{
		c.Methods[0],
		{ID: 0x41, ClassID: 0x40, Name: "#~@0=#ProbeRunner"},
	} {
		if got := methodRefName(f, m); got != "ProbeRunner" {
			t.Fatalf("constructor reference = %q, want %q", got, "ProbeRunner")
		}
	}
}

func TestInferReceiverTopLevelFunctionPropertyParams(t *testing.T) {
	m := &abc.Method{
		Name: "#*#textResponse",
		Code: &abc.Code{NumArgs: 5},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0},
			{Name: "0newTarget", Register: 1},
			{Name: "0this", Register: 2},
			{Name: "d", Register: 3},
			{Name: "e", Register: 4},
		}},
	}
	stmts := []Stmt{
		&Return{Value: &Bin{Op: "+", L: propExpr("a3", "x"), R: propExpr("a4", "length")}},
	}
	if recv, ok := inferReceiver(m, stmts, 5, rawIdentRefs(stmts)); ok {
		t.Fatalf("receiver = %d; want none for top-level function user params", recv)
	}
	w := planBodyRewrite(m, &Result{Stmts: stmts})
	if w.skipArg != -1 || w.renames["a3"] != "d" || w.renames["a4"] != "e" {
		t.Fatalf("rewrite = %+v; want d/e params and no receiver", w)
	}
	if w.renames["a3"] == "this" || w.renames["a4"] == "this" {
		t.Fatalf("user parameters were renamed to this: %+v", w.renames)
	}
}

func TestInferReceiverSkipsTopLevelAndLambdaMethods(t *testing.T) {
	names := []string{"#*#textResponse", "#*@1**#", "$lambda", "$lambda_3", "func_main_0", "#~@0>#static_initializer"}
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			m := &abc.Method{Name: name, Code: &abc.Code{NumArgs: 4}}
			stmts := []Stmt{
				&ExprStmt{Value: propExpr("a2", "x")},
				&ExprStmt{Value: propExpr("a3", "y")},
			}
			if recv, ok := inferReceiver(m, stmts, 4, rawIdentRefs(stmts)); ok {
				t.Fatalf("receiver = %d; want none for %s", recv, name)
			}
		})
	}
}

func TestInferReceiverConstructorUsesHiddenA2(t *testing.T) {
	m := &abc.Method{Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 4}}
	stmts := []Stmt{&Assign{Target: propExpr("a2", "ready"), Value: boolExpr(true)}}
	recv, ok := inferReceiver(m, stmts, 4, rawIdentRefs(stmts))
	if !ok || recv != 2 {
		t.Fatalf("receiver = %d, %v; want 2, true", recv, ok)
	}
}

func TestRenderTopLevelFunctionUsesDebugParamNames(t *testing.T) {
	m := &abc.Method{
		ID:   0x61,
		Name: "#*#textResponse",
		Code: &abc.Code{NumVRegs: 12, NumArgs: 5},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0, StartPC: 10},
			{Name: "0newTarget", Register: 1, StartPC: 10},
			{Name: "0this", Register: 2, StartPC: 10},
			{Name: "contentType", Type: "string", Register: 3, StartPC: 10},
			{Name: "body", Type: "", Register: 4, StartPC: 10},
		}},
	}
	for _, ir := range []bool{false, true} {
		t.Run(map[bool]string{false: "legacy", true: "ir"}[ir], func(t *testing.T) {
			cache := newMethodCache()
			cache.m[m] = &methodEntry{res: &Result{IR: ir, Stmts: []Stmt{
				&Return{Value: &Bin{Op: "+", L: propExpr("a3", "type"), R: propExpr("a4", "length")}},
			}}}
			var b strings.Builder
			renderModuleFunction(&b, nil, m, "textResponse", false, cache, &groupBuild{})
			got := b.String()
			for _, want := range []string{
				"function textResponse(contentType: string, body: any): number {\n",
				"    return contentType.type + body.length;\n",
			} {
				if !strings.Contains(got, want) {
					t.Fatalf("missing %q:\n%s", want, got)
				}
			}
			for _, dropped := range []string{"let a3", "let a4", "this"} {
				if strings.Contains(got, dropped) {
					t.Fatalf("unexpected %q in rendered output:\n%s", dropped, got)
				}
			}
		})
	}
}

func TestRenderClassConstructorUsesDebugParamNames(t *testing.T) {
	c := &abc.Class{ID: 0x50, Name: "Widget"}
	m := &abc.Method{
		ID:      0x51,
		ClassID: 0x50,
		Name:    "#~@0=#Widget",
		Code:    &abc.Code{NumVRegs: 8, NumArgs: 4},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0},
			{Name: "4newTarget", Register: 1},
			{Name: "this", Register: 2},
			{Name: "value", Type: "number", Register: 3},
		}},
	}
	c.Methods = []*abc.Method{m}
	f := &abc.File{Frozen: true, Classes: []*abc.Class{c}, ClassByID: map[uint32]*abc.Class{c.ID: c}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{Target: propExpr("this", "value"), Value: varExpr("a3")},
		&Return{Value: varExpr("this")},
	}}}
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	got := b.String()
	for _, want := range []string{
		"  constructor(value: number) {\n",
		"    this.value = value;\n",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q:\n%s", want, got)
		}
	}
	if strings.Contains(got, "let a3") {
		t.Fatalf("constructor kept argument alias:\n%s", got)
	}
}

func TestRenderMethodBodyFallsBackOnPartialParamNames(t *testing.T) {
	m := &abc.Method{
		Name: "run",
		Code: &abc.Code{NumVRegs: 10, NumArgs: 5},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0},
			{Name: "4newTarget", Register: 1},
			{Name: "this", Register: 2},
			{Name: "data", Register: 3},
		}},
	}
	res := &Result{Stmts: []Stmt{
		&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: varExpr("a4")}},
	}}
	w := planBodyRewrite(m, res)
	if w.realParams || w.params != nil {
		t.Fatalf("partial debug params must fall back: %+v", w)
	}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a3 = args[3], a4 = args[4];\n    return a3 + a4;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestRenderMethodBodyFallsBackOnParamNameCollision(t *testing.T) {
	m := &abc.Method{
		Name: "#*#textResponse",
		Code: &abc.Code{NumVRegs: 10, NumArgs: 4},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0},
			{Name: "4newTarget", Register: 1},
			{Name: "this", Register: 2},
			{Name: "data", Register: 3},
		}},
	}
	res := &Result{Stmts: []Stmt{
		&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: varExpr("data")}},
	}}
	w := planBodyRewrite(m, res)
	if w.realParams {
		t.Fatalf("parameter colliding with body binding must fall back: %+v", w)
	}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a3 = args[3];\n    return a3 + data;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

func TestPlanBodyRewriteIgnoresSyntheticArkUIParams(t *testing.T) {
	ctor := &abc.Method{
		Name: "#~@0=#Index",
		Code: &abc.Code{NumVRegs: 20, NumArgs: 9},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0},
			{Name: "4newTarget", Register: 1},
			{Name: "this", Register: 2},
			{Name: "parent", Register: 3},
			{Name: "params", Register: 4},
			{Name: "__localStorage", Register: 5},
			{Name: "elmtId", Register: 6},
			{Name: "paramsLambda", Register: 7},
			{Name: "extraInfo", Register: 8},
		}},
	}
	if w := planBodyRewrite(ctor, &Result{Stmts: []Stmt{&Return{Value: varExpr("this")}}}); w.realParams {
		t.Fatalf("synthetic ArkUI constructor params were rendered as source params: %+v", w)
	}
	builder := &abc.Method{
		Name: "#~@0>@2*#",
		Code: &abc.Code{NumVRegs: 10, NumArgs: 5},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0},
			{Name: "0newTarget", Register: 1},
			{Name: "0this", Register: 2},
			{Name: "elmtId", Register: 3},
			{Name: "isInitialRender", Register: 4},
		}},
	}
	if w := planBodyRewrite(builder, &Result{Stmts: []Stmt{&Return{}}}); w.realParams {
		t.Fatalf("ArkUI builder hidden params were rendered as source params: %+v", w)
	}
}

func TestRenameRawTextPreservesStringsAndProperties(t *testing.T) {
	in := `helper(a3, obj.a3, "a3", a3 /* a3 */)`
	got, ok := renameRawText(in, map[string]string{"a3": "arg0"})
	if !ok {
		t.Fatal("renameRawText refused a supported expression")
	}
	want := `helper(arg0, obj.a3, "a3", arg0 /* a3 */)`
	if got != want {
		t.Fatalf("renameRawText = %q, want %q", got, want)
	}
}
