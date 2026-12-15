package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func scaffoldFixture(c *abc.Class, results map[*abc.Method][]Stmt) (*abc.File, *methodCache) {
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{c},
		ClassByID: map[uint32]*abc.Class{c.ID: c},
	}
	cache := newMethodCache()
	for m, stmts := range results {
		cache.m[m] = &methodEntry{res: &Result{Stmts: stmts}}
	}
	return f, cache
}

func renderScaffoldClass(c *abc.Class, results map[*abc.Method][]Stmt) string {
	f, cache := scaffoldFixture(c, results)
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	return b.String()
}

func TestScaffoldStaticFieldInitializers(t *testing.T) {
	c := &abc.Class{ID: 1, Name: "Widget"}
	si := &abc.Method{ID: 2, ClassID: 1, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	ctor := &abc.Method{ID: 3, ClassID: 1, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{si, ctor}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		si: {
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "status"}, Value: &Const{Text: `"INIT"`}},
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "count"}, Value: intExpr(5)},
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "flag"}, Value: boolExpr(true)},
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "items"}, Value: &ArrayLit{Elems: []Expr{&Const{Text: `"a"`}, &Const{Text: `"b"`}}}},
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "opts"}, Value: &ObjectLit{Fields: []ObjectField{{Key: "enabled", Value: boolExpr(true)}}}},
			&Return{Value: varExpr("undefined")},
		},
		ctor: {&Return{Value: varExpr("this")}},
	})
	for _, want := range []string{
		`  static status: string = "INIT";`,
		"  static count: number = 5;",
		"  static flag: boolean = true;",
		`  static items: any[] = ["a", "b"];`,
		"  static opts: Record<string, any> = { enabled: true };",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "constructor(") {
		t.Fatalf("synthetic constructor not suppressed:\n%s", out)
	}
}

func TestScaffoldStaticInitializerLambdaField(t *testing.T) {
	c := &abc.Class{ID: 10, Name: "PocControl"}
	si := &abc.Method{ID: 11, ClassID: 10, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	lambda := &abc.Method{ID: 12, ClassID: 10, Name: "#~@0>@1*#restart", Code: &abc.Code{NumArgs: 3}}
	ctor := &abc.Method{ID: 13, ClassID: 10, Name: "#~@0=#PocControl", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{si, lambda, ctor}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		si:     {&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "restart"}, Value: varExpr("restart")}, &Return{Value: varExpr("undefined")}},
		lambda: {&Return{Value: varExpr("undefined")}},
		ctor:   {&Return{Value: varExpr("this")}},
	})
	if !strings.Contains(out, "  static restart: any = ") || !strings.Contains(out, "() => {};") {
		t.Fatalf("static lambda field initializer missing:\n%s", out)
	}
	if strings.Contains(out, "  restart(") {
		t.Fatalf("consumed lambda method was also emitted:\n%s", out)
	}
	if strings.Contains(out, "constructor(") {
		t.Fatalf("synthetic constructor not suppressed:\n%s", out)
	}
}

func TestScaffoldInstanceFieldReceiverRewrite(t *testing.T) {
	c := &abc.Class{ID: 20, Name: "Widget"}
	run := &abc.Method{ID: 21, ClassID: 20, Name: "#~@0>#run", Code: &abc.Code{NumArgs: 4}}
	c.Methods = []*abc.Method{run}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		run: {&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "value"}, Value: intExpr(42)}},
	})
	if !strings.Contains(out, "  value: number;\n") {
		t.Fatalf("receiver-rewritten instance field missing:\n%s", out)
	}
	if strings.Contains(out, "a2.") {
		t.Fatalf("receiver alias was not rewritten:\n%s", out)
	}
}

func TestScaffoldConstructorFieldInitPreservedWhenNeeded(t *testing.T) {
	c := &abc.Class{ID: 30, Name: "Widget"}
	ctor := &abc.Method{
		ID: 31, ClassID: 30, Name: "#~@0=#Widget",
		Code: &abc.Code{NumVRegs: 8, NumArgs: 4},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "4funcObj", Register: 0},
			{Name: "4newTarget", Register: 1},
			{Name: "this", Register: 2},
			{Name: "value", Type: "number", Register: 3},
		}},
	}
	c.Methods = []*abc.Method{ctor}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		ctor: {
			&Assign{Target: &Prop{Obj: varExpr("this"), Name: "value"}, Value: varExpr("a3")},
			&Return{Value: varExpr("this")},
		},
	})
	for _, want := range []string{
		"  value: number;\n",
		"  constructor(value: number) {\n",
		"    this.value = value;\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "value: number = ") {
		t.Fatalf("field initializer duplicated constructor assignment:\n%s", out)
	}
}

func TestScaffoldConstructorWithSideEffectsKeepsInit(t *testing.T) {
	c := &abc.Class{ID: 35, Name: "Widget"}
	ctor := &abc.Method{ID: 36, ClassID: 35, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		ctor: {
			&Assign{Target: &Prop{Obj: varExpr("this"), Name: "a"}, Value: intExpr(1)},
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect")}},
			&Return{Value: varExpr("this")},
		},
	})
	if !strings.Contains(out, "  a: number;\n") {
		t.Fatalf("field declaration missing:\n%s", out)
	}
	if strings.Contains(out, "a: number = 1;") {
		t.Fatalf("initializer hoisted despite constructor side effect:\n%s", out)
	}
	if !strings.Contains(out, "this.a = 1;") || !strings.Contains(out, "sideEffect();") {
		t.Fatalf("constructor statements were dropped:\n%s", out)
	}
}

func TestScaffoldSyntheticConstructorArgAliasSuppressed(t *testing.T) {
	c := &abc.Class{ID: 40, Name: "Widget"}
	ctor := &abc.Method{ID: 41, ClassID: 40, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		ctor: {
			&Let{Name: "a2", Decl: true, Value: &Index{Obj: varExpr("args"), Idx: intExpr(2)}},
			&Return{Value: varExpr("a2")},
		},
	})
	if strings.Contains(out, "constructor(") {
		t.Fatalf("synthetic arg-alias constructor was preserved:\n%s", out)
	}
	if !strings.Contains(out, "export class Widget {") {
		t.Fatalf("class declaration missing:\n%s", out)
	}
}

func TestScaffoldEmptyClassOutput(t *testing.T) {
	c := &abc.Class{ID: 50, Name: "Empty"}
	ctor := &abc.Method{ID: 51, ClassID: 50, Name: "#~@0=#Empty", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		ctor: {&Return{Value: varExpr("this")}},
	})
	if !strings.Contains(out, "export class Empty {\n}\n\n") {
		t.Fatalf("empty class body missing:\n%s", out)
	}
	if strings.Contains(out, "constructor(") {
		t.Fatalf("synthetic constructor not suppressed:\n%s", out)
	}
}

func TestModuleMainSideEffectRetained(t *testing.T) {
	c := &abc.Class{ID: 60, Name: "Widget"}
	main := &abc.Method{ID: 61, ClassID: 60, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		main: {&ExprStmt{Value: &Call{Callee: varExpr("sideEffect")}}, &Return{Value: varExpr("undefined")}},
	})
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain with a user call was suppressed")
	}
}

func TestModuleMainPureStaticInitSuppressed(t *testing.T) {
	c := &abc.Class{ID: 70, Name: "Widget"}
	ctor := &abc.Method{ID: 71, ClassID: 70, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	si := &abc.Method{ID: 72, ClassID: 70, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 73, ClassID: 70, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor, si, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		ctor: {&Return{Value: varExpr("this")}},
		si: {
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "status"}, Value: &Const{Text: `"INIT"`}},
			&Return{Value: varExpr("undefined")},
		},
		main: {
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"},
				Args:   []Expr{varExpr("Widget")},
			}},
			&Return{Value: varExpr("undefined")},
		},
	})
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("pure static-initializer module wiring was not suppressed")
	}
}

func TestModuleMainUnrecoveredStaticInitRetained(t *testing.T) {
	c := &abc.Class{ID: 80, Name: "Widget"}
	ctor := &abc.Method{ID: 81, ClassID: 80, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	si := &abc.Method{ID: 82, ClassID: 80, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 83, ClassID: 80, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor, si, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		ctor: {&Return{Value: varExpr("this")}},
		si: {
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "status"}, Value: &Const{Text: `"INIT"`}},
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect")}},
			&Return{Value: varExpr("undefined")},
		},
		main: {
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"},
				Args:   []Expr{varExpr("Widget")},
			}},
			&Return{Value: varExpr("undefined")},
		},
	})
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain with unrecovered static-initializer side effect was suppressed")
	}
	var b strings.Builder
	renderClassFields(&b, f, c, cache, classMethodNames(c))
	fields := b.String()
	if strings.Contains(fields, `= "INIT"`) {
		t.Fatalf("unrecovered static initializer was duplicated as a field init:\n%s", fields)
	}
	if !strings.Contains(fields, "static status:") {
		t.Fatalf("static field declaration missing:\n%s", fields)
	}
}

func TestModuleMainPureBoilerplateExportsPreserved(t *testing.T) {
	data, err := os.ReadFile("../../testdata/closure.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	files, _, warnings := BuildProjectWithWorkers(f, "closure.abc", "entry", 1)
	if len(warnings) != 0 || len(files) != 1 {
		t.Fatalf("warnings=%v files=%d", warnings, len(files))
	}
	src := string(files[0].Content)
	if strings.Contains(src, "$moduleMain") {
		t.Fatalf("pure moduleMain boilerplate was rendered:\n%s", src)
	}
	if !strings.Contains(src, "export function run(): any {") {
		t.Fatalf("module export was lost:\n%s", src)
	}
}

func TestModuleMainUserStatementsRetainedInFixture(t *testing.T) {
	f := openFixture(t)
	files, _, _ := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 1)
	found := false
	for _, file := range files {
		src := string(file.Content)
		if strings.Contains(src, "function $moduleMain(") && strings.Contains(src, "$module[") {
			found = true
		}
	}
	if !found {
		t.Fatal("fixture moduleMain with user module wiring was not retained")
	}
}

func TestModuleMainPureStaticWrapperSuppressedWithExportedClass(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#~@0=#Widget", numVRegs: 0, numArgs: 3},
		lexSlotFixtureMethod{name: "#~@0>#static_initializer", numVRegs: 0, numArgs: 3},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 2, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x170, "widget", "L&entry/src/main/ets/util/widget&;")
	attachModuleExports(t, b, "Widget")
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	cache.m[c.Methods[0]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Return{Value: varExpr("this")},
	}}}
	cache.m[c.Methods[1]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "status"}, Value: stringExpr("INIT")},
		&Return{Value: undefinedExpr()},
	}}}
	cache.m[c.Methods[2]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"},
			Args:   []Expr{varExpr("Widget")},
		}},
		&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "Widget"}, Value: varExpr("Widget")},
		&Return{Value: undefinedExpr()},
	}}}
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("pure static-initializer wrapper with class export was not suppressed")
	}
	layout := buildModuleLayout(c, nil)
	if layout.failSafe {
		t.Fatal("module layout unexpectedly fell back")
	}
	var out strings.Builder
	inline := map[string]bool{}
	renderModuleLayout(&out, f, c, layout, map[string]int{}, cache, &groupBuild{},
		map[string]bool{"Widget": true}, inline)
	text := out.String()
	for _, want := range []string{
		"export class Widget {\n",
		"  static status: string = \"INIT\";\n",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("missing %q in:\n%s", want, text)
		}
	}
	if !inline["Widget"] {
		t.Fatalf("exported class was not marked inline: %v", inline)
	}
}

func TestModuleMainSuppressedByRecoveredOpaqueBinding(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#*#run", numVRegs: 2},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x180, "probe", "L&entry/src/main/ets/util/probe&;")
	attachModuleExports(t, b, "run")
	scope := b.literalID(scopeNamesLit(map[int]string{0: "START"}))
	dateID := b.stringID("Date")
	nowID := b.stringID("now")
	code := modConcat(
		modNewLexWithName(1, scope),
		modTryLdGlobal(dateID),
		modSta(1),
		modLda(1),
		lexLdObjByName(int(nowID)),
		modSta(0),
		modLda(0),
		modCallThis0(1),
		modSta(0),
		modLda(0),
		modStLex(0, 0),
		modRet(),
	)
	c.Methods[1].Code.Bytes = code
	c.Methods[1].Code.CodeSize = uint32(len(code))
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	cache.m[c.Methods[1]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Let{Name: "START", Decl: true},
		&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "run"}, Value: varExpr("run")},
		&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("Date"), Name: "now"}}},
		&Return{Value: undefinedExpr()},
	}}}
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain represented by recovered opaque binding was not suppressed")
	}
	out := renderModuleVars(f, []*abc.Class{c}, cache)
	if out != "const START: number = Date.now();\n\n" {
		t.Fatalf("recovered opaque binding:\n%q", out)
	}
}

func TestModuleMainPureStaticWrapperRemovedWhenRetained(t *testing.T) {
	c := &abc.Class{ID: 90, Name: "Widget"}
	ctor := &abc.Method{ID: 91, ClassID: 90, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	si := &abc.Method{ID: 92, ClassID: 90, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 93, ClassID: 90, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor, si, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		ctor: {&Return{Value: varExpr("this")}},
		si: {
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "status"}, Value: stringExpr("INIT")},
			&Return{Value: undefinedExpr()},
		},
		main: {
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"}, Args: []Expr{varExpr("Widget")}}},
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect")}},
			&Return{Value: undefinedExpr()},
		},
	})
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain with user side effect was suppressed")
	}
	stmts := cache.get(f, main).res.Stmts
	if len(stmts) != 2 {
		t.Fatalf("pure static wrapper was not removed: %#v", stmts)
	}
	for _, s := range stmts {
		if es, ok := s.(*ExprStmt); ok {
			if _, bad := staticInitializerCallClass(es.Value); bad {
				t.Fatalf("static_initializer wrapper remained: %s", exprString(es.Value))
			}
		}
	}
}

func TestModuleMainStaticInitRealEffectsExpanded(t *testing.T) {
	c := &abc.Class{ID: 100, Name: "Widget"}
	ctor := &abc.Method{ID: 101, ClassID: 100, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	si := &abc.Method{ID: 102, ClassID: 100, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 103, ClassID: 100, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor, si, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		ctor: {&Return{Value: varExpr("this")}},
		si: {
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "inst"}, Value: &New{Callee: varExpr("Widget")}},
			&Return{Value: undefinedExpr()},
		},
		main: {
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"}, Args: []Expr{varExpr("Widget")}}},
			&Return{Value: undefinedExpr()},
		},
	})
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain with static init side effect was suppressed")
	}
	stmts := cache.get(f, main).res.Stmts
	if len(stmts) != 2 {
		t.Fatalf("static init was not expanded: %#v", stmts)
	}
	a, ok := stmts[0].(*Assign)
	if !ok || exprString(a.Target) != "Widget.inst" || exprString(a.Value) != "new Widget()" {
		t.Fatalf("unexpected expanded static init: %s", stmtDebug(stmts[0]))
	}
	for _, s := range stmts {
		if es, ok := s.(*ExprStmt); ok {
			if _, bad := staticInitializerCallClass(es.Value); bad {
				t.Fatalf("static_initializer wrapper remained: %s", exprString(es.Value))
			}
		}
	}
}

func stmtDebug(s Stmt) string {
	if a, ok := s.(*Assign); ok {
		return exprString(a.Target) + " = " + exprString(a.Value)
	}
	return "?"
}
