package decomp

import (
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// debugMethod builds a method with a local register file of nv registers and
// na argument registers, plus the given debug locals.
func debugMethod(nv, na uint32, params []string, locals ...abc.LocalVariable) *abc.Method {
	return &abc.Method{
		Code:      &abc.Code{NumVRegs: nv, NumArgs: na},
		DebugInfo: &abc.DebugInfo{Params: params, Locals: locals},
	}
}

func local(name, typ string, reg int32, start, end uint32) abc.LocalVariable {
	return abc.LocalVariable{Name: name, Type: typ, Register: reg, StartPC: start, EndPC: end}
}

func TestBuildDebugLocalsStableName(t *testing.T) {
	m := debugMethod(4, 1, nil,
		local("total", "number", 2, 0, 20),
		local("total", "number", 2, 20, 40), // split live range, same binding
	)
	dl := buildDebugLocals(m, nil)
	if got := dl.name(2); got != "total" {
		t.Fatalf("name(2) = %q, want total", got)
	}
	if got := dl.typ(2); got != "number" {
		t.Fatalf("typ(2) = %q, want number", got)
	}
}

func TestBuildDebugLocalsRejectsUnstableNames(t *testing.T) {
	cases := []struct {
		name   string
		m      *abc.Method
		res    map[string]bool
		reg    uint32
		reason string
	}{
		{
			name: "register reuse",
			m: debugMethod(4, 1, nil,
				local("a", "any", 2, 0, 10),
				local("b", "any", 2, 10, 20),
			),
			reg:    2,
			reason: "a register holding two names is reused",
		},
		{
			name: "scope switch with identical name is ambiguous",
			m: debugMethod(4, 1, nil,
				local("x", "any", 2, 0, 10),
				local("y", "any", 2, 10, 20),
				local("x", "any", 2, 20, 30),
			),
			reg:    2,
			reason: "one disagreeing range is enough to make the register unstable",
		},
		{
			name: "cross-register collision",
			m: debugMethod(4, 1, nil,
				local("value", "any", 1, 0, 10),
				local("value", "any", 2, 0, 10),
			),
			reg:    1,
			reason: "two registers cannot both be declared as value",
		},
		{
			name:   "collision falls back on both registers",
			m:      debugMethod(4, 1, nil, local("value", "any", 1, 0, 10), local("value", "any", 2, 0, 10)),
			reg:    2,
			reason: "the second register of a collision must also fall back",
		},
		{
			name:   "reserved word",
			m:      debugMethod(4, 1, nil, local("for", "any", 2, 0, 10)),
			reg:    2,
			reason: "reserved words cannot name a binding",
		},
		{
			name:   "this",
			m:      debugMethod(4, 1, nil, local("this", "any", 2, 0, 10)),
			reg:    2,
			reason: "this is the receiver binding",
		},
		{
			name:   "arguments",
			m:      debugMethod(4, 1, nil, local("arguments", "any", 2, 0, 10)),
			reg:    2,
			reason: "arguments is a reserved binding",
		},
		{
			name:   "compiler internal",
			m:      debugMethod(4, 1, nil, local("4funcObj", "any", 2, 0, 10)),
			reg:    2,
			reason: "the compiler mangles its hidden registers with a leading $",
		},
		{
			name:   "decompiler namespace",
			m:      debugMethod(4, 1, nil, local("$t0", "any", 2, 0, 10)),
			reg:    2,
			reason: "a name in the $ namespace would shadow a temporary",
		},
		{
			name:   "register name",
			m:      debugMethod(4, 1, nil, local("v1", "any", 2, 0, 10)),
			reg:    2,
			reason: "a register placeholder is not a source name",
		},
		{
			name:   "argument register name",
			m:      debugMethod(4, 1, nil, local("a0", "any", 2, 0, 10)),
			reg:    2,
			reason: "an argument binding must not be shadowed",
		},
		{
			name:   "exports",
			m:      debugMethod(4, 1, nil, local("exports", "any", 2, 0, 10)),
			reg:    2,
			reason: "the renderer binds exports itself",
		},
		{
			name:   "parameter collision",
			m:      debugMethod(4, 1, []string{"x"}, local("x", "any", 2, 0, 10)),
			reg:    2,
			reason: "a parameter is rendered as a binding of the same body",
		},
		{
			name:   "module binding collision",
			m:      debugMethod(4, 1, nil, local("console", "any", 2, 0, 10)),
			res:    map[string]bool{"console": true},
			reg:    2,
			reason: "a hoisted local would shadow the module binding",
		},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			dl := buildDebugLocals(c.m, c.res)
			if got := dl.name(c.reg); got != "" {
				t.Fatalf("name(%d) = %q, want no name (%s)", c.reg, got, c.reason)
			}
			if got := dl.typ(c.reg); got != "" {
				t.Fatalf("typ(%d) = %q, want no type", c.reg, got)
			}
		})
	}
}

func TestBuildDebugLocalsSkipsArgumentsAndUnnamedRanges(t *testing.T) {
	m := debugMethod(2, 3, nil,
		// Register 2 is the first argument register, not a local.
		local("argName", "number", 2, 0, 10),
		local("", "any", 1, 0, 10),
		local("kept", "string", 1, 0, 10),
		local("negative", "any", -1, 0, 10),
	)
	dl := buildDebugLocals(m, nil)
	if got := dl.name(2); got != "" {
		t.Fatalf("argument register was named %q", got)
	}
	if got := dl.name(1); got != "kept" {
		t.Fatalf("name(1) = %q, want kept", got)
	}
	if got := dl.typ(1); got != "string" {
		t.Fatalf("typ(1) = %q, want string", got)
	}
}

func TestBuildDebugLocalsTypeSelection(t *testing.T) {
	cases := []struct {
		name  string
		typed string
		want  string
	}{
		{"agrees", "number", "number"},
		{"qualified", "std.core.String", "std.core.String"},
		{"array", "string[]", "string[]"},
		{"generic", "Record<string, any>", "Record<string, any>"},
		{"descriptor", "Lstd/core/String;", ""},
		{"primitive descriptor", "[I", ""},
		{"void", "void", ""},
		{"empty", "", ""},
		{"garbage", "number; drop table", ""},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			m := debugMethod(4, 1, nil,
				local("value", c.typed, 2, 0, 10),
				local("value", c.typed, 2, 10, 20),
			)
			if got := buildDebugLocals(m, nil).typ(2); got != c.want {
				t.Fatalf("typ(2) = %q, want %q", got, c.want)
			}
		})
	}
	// Disagreeing types keep the stable name but drop the annotation.
	m := debugMethod(4, 1, nil,
		local("value", "number", 2, 0, 10),
		local("value", "string", 2, 10, 20),
	)
	dl := buildDebugLocals(m, nil)
	if got := dl.name(2); got != "value" {
		t.Fatalf("name(2) = %q, want value", got)
	}
	if got := dl.typ(2); got != "" {
		t.Fatalf("typ(2) = %q, want no type", got)
	}
}

func TestRegNameUsesStableDebugName(t *testing.T) {
	m := debugMethod(4, 1, nil, local("count", "any", 2, 0, 10))
	d := &dctx{m: m, debug: buildDebugLocals(m, nil)}
	if got := d.regName(2); got != "count" {
		t.Fatalf("regName(2) = %q, want count", got)
	}
	// A register without debug info keeps its placeholder.
	if got := d.regName(3); got != "v3" {
		t.Fatalf("regName(3) = %q, want v3", got)
	}
	// Argument registers are never renamed by debug locals.
	if got := d.regName(4); got != "a0" {
		t.Fatalf("regName(4) = %q, want a0", got)
	}
	// The package-level helper stays the register-name fallback.
	if got := regName(m, 2); got != "v2" {
		t.Fatalf("regName(m, 2) = %q, want v2", got)
	}
}

func TestResultDeclsCarryDebugTypes(t *testing.T) {
	m := debugMethod(4, 1, nil,
		local("total", "number", 2, 0, 10),
		local("value", "number", 3, 0, 10),
		local("other", "string", 3, 10, 20), // unstable name
	)
	d := &dctx{
		m:     m,
		decls: map[string]bool{},
		need:  map[string]bool{"$module": true},
		used:  map[uint32]bool{2: true, 3: true},
		debug: buildDebugLocals(m, nil),
	}
	decls, types := d.resultDecls()
	want := []string{"$module", "total", "v3"}
	if strings.Join(decls, ",") != strings.Join(want, ",") {
		t.Fatalf("decls = %v, want %v", decls, want)
	}
	if got := types["total"]; got != "number" {
		t.Fatalf("type of total = %q, want number", got)
	}
	if _, ok := types["v3"]; ok {
		t.Fatalf("unstable register v3 got a type: %v", types)
	}
	if _, ok := types["$module"]; ok {
		t.Fatalf("a needed binding got a register type: %v", types)
	}
	// A register that declared itself in the body is not listed again.
	d.decls["total"] = true
	decls, types = d.resultDecls()
	if strings.Join(decls, ",") != "$module,v3" {
		t.Fatalf("decls after body declaration = %v, want [$module v3]", decls)
	}
	if _, ok := types["total"]; ok {
		t.Fatalf("type kept for an already-declared register: %v", types)
	}
}

func TestResultDeclsSkipsUnreferencedHoistedRegister(t *testing.T) {
	m := &abc.Method{Code: &abc.Code{NumVRegs: 4, NumArgs: 1}}
	d := &dctx{
		m:     m,
		decls: map[string]bool{"v2": true},
		need:  map[string]bool{},
		used:  map[uint32]bool{},
		debug: buildDebugLocals(m, nil),
		stmts: []Stmt{&Return{Value: varExpr("a0")}},
	}
	decls, _ := d.resultDecls()
	if slices.Contains(decls, "v2") {
		t.Fatalf("unreferenced hoisted register declared: %v", decls)
	}
	d.stmts = []Stmt{&Assign{Target: varExpr("v2"), Value: intExpr(1)}}
	decls, _ = d.resultDecls()
	if !slices.Contains(decls, "v2") {
		t.Fatalf("referenced missing register was not declared: %v", decls)
	}
}

func TestRenderMethodBodyUsesDeclTypes(t *testing.T) {
	m := &abc.Method{Code: &abc.Code{NumArgs: 1}}
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: &Result{
		Decls:     []string{"total", "other"},
		DeclTypes: map[string]string{"total": "number"},
		Stmts:     []Stmt{&Return{Value: varExpr("a0")}},
	}}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	want := "    let a0 = args[0];\n    let total: number, other: any;\n    return a0;\n"
	if b.String() != want {
		t.Fatalf("got:\n%s\nwant:\n%s", b.String(), want)
	}
}

// TestDebugNamesInFixtureOutput renders a real fixture whose debug table names
// its locals: the source names must replace the vN placeholders in the emitted
// declarations.
func TestDebugNamesInFixtureOutput(t *testing.T) {
	f, m := openControlFlowForMethod(t, "#*#each")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	// v4 is the accumulator named s and v13 the element named v.
	if !strings.Contains(got, "let s: number = 0;") {
		t.Fatalf("debug local name missing from output:\n%s", got)
	}
	if strings.Contains(got, "v4") {
		t.Fatalf("placeholder kept for a named register:\n%s", got)
	}

	data, err := os.ReadFile("../../testdata/control_flow.abc")
	if err != nil {
		t.Fatal(err)
	}
	proj, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	files, _, _ := BuildProjectWithWorkers(proj, "control_flow.abc", "entry", 2)
	if len(files) != 1 {
		t.Fatalf("files = %d, want 1", len(files))
	}
	src := string(files[0].Content)
	for _, want := range []string{"function sum(a: any, n: any): number {", "let s: number = 0;", "for (i = 0; i < n; i = Number(i) + 1) {", "return s;"} {
		if !strings.Contains(src, want) {
			t.Fatalf("rendered output missing %q:\n%s", want, src)
		}
	}
	if strings.Contains(src, "return v5;") {
		t.Fatalf("renderer kept a placeholder for a named register:\n%s", src)
	}
}

func TestReadArgLocalsRecoversNamesAndTypes(t *testing.T) {
	m := debugMethod(8, 5, nil,
		local("4funcObj", "any", 0, 10, 50),
		local("0newTarget", "any", 1, 10, 50),
		local("0this", "any", 2, 10, 50),
		local("count", "number", 3, 10, 20),
		local("count", "number", 3, 20, 50),
		local("name", "", 4, 10, 50),
	)
	got, ok := readArgLocals(m, 3, nil)
	if !ok || len(got) != 2 {
		t.Fatalf("readArgLocals = %+v, %v; want 2 params", got, ok)
	}
	if got[0].name != "count" || got[0].typ != "number" {
		t.Fatalf("param 0 = %+v; want count:number", got[0])
	}
	if got[1].name != "name" || got[1].typ != "" {
		t.Fatalf("param 1 = %+v; want name with absent type", got[1])
	}
}

func TestReadArgLocalsRejectsUnsafeArguments(t *testing.T) {
	cases := []struct {
		name   string
		locals []abc.LocalVariable
		res    map[string]bool
	}{
		{"hidden name in arg slot", []abc.LocalVariable{local("4funcObj", "any", 3, 0, 10)}, nil},
		{"digit prefix", []abc.LocalVariable{local("4data", "any", 3, 0, 10)}, nil},
		{"disjoint register reuse", []abc.LocalVariable{local("data", "any", 3, 0, 10), local("other", "any", 3, 10, 20)}, nil},
		{"invalid identifier", []abc.LocalVariable{local("a-b", "any", 3, 0, 10)}, nil},
		{"reserved word", []abc.LocalVariable{local("class", "any", 3, 0, 10)}, nil},
		{"internal args name", []abc.LocalVariable{local("args", "any", 3, 0, 10)}, nil},
		{"duplicate parameter name", []abc.LocalVariable{local("x", "any", 3, 0, 10), local("x", "any", 4, 0, 10)}, nil},
		{"module collision", []abc.LocalVariable{local("moduleName", "any", 3, 0, 10)}, map[string]bool{"moduleName": true}},
		{"register placeholder", []abc.LocalVariable{local("a3", "any", 3, 0, 10)}, nil},
		{"missing register", []abc.LocalVariable{local("x", "any", 3, 0, 10)}, nil},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			m := debugMethod(8, 5, nil, c.locals...)
			if got, ok := readArgLocals(m, 3, c.res); ok {
				t.Fatalf("readArgLocals = %+v, true; want fallback", got)
			}
		})
	}
}

func TestInferReceiverRecognizesDigitPrefixedDebugThis(t *testing.T) {
	m := &abc.Method{
		Name: "run",
		Code: &abc.Code{NumArgs: 3},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0},
			{Name: "0newTarget", Register: 1},
			{Name: "0this", Register: 2},
		}},
	}
	stmts := []Stmt{&ExprStmt{Value: propExpr("a2", "running")}}
	recv, ok := inferReceiver(m, stmts, 3, rawIdentRefs(stmts))
	if !ok || recv != 2 {
		t.Fatalf("receiver = %d, %v; want 2, true", recv, ok)
	}
}

func TestBuildDebugLocalsAllowsDisjointCrossRegisterName(t *testing.T) {
	m := debugMethod(8, 1, nil,
		local("reply", "any", 4, 0, 20),
		local("reply", "any", 6, 30, 60),
	)
	dl := buildDebugLocals(m, nil)
	if dl == nil {
		t.Fatal("debug locals rejected")
	}
	if got := dl.nameAt(4, 10); got != "reply" {
		t.Fatalf("nameAt(4, 10) = %q, want reply", got)
	}
	if got := dl.nameAt(6, 40); got != "reply" {
		t.Fatalf("nameAt(6, 40) = %q, want reply", got)
	}
}

func TestBuildDebugLocalsRejectsOverlappingCrossRegisterName(t *testing.T) {
	m := debugMethod(8, 1, nil,
		local("reply", "any", 4, 0, 30),
		local("reply", "any", 6, 20, 60),
	)
	dl := buildDebugLocals(m, nil)
	if dl != nil {
		if got := dl.nameAt(4, 10); got != "" {
			t.Fatalf("nameAt(4, 10) = %q, want none", got)
		}
		if got := dl.nameAt(6, 40); got != "" {
			t.Fatalf("nameAt(6, 40) = %q, want none", got)
		}
	}
}
