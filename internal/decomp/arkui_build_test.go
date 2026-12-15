package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func arkuiRenderFixture(t *testing.T, methods []*abc.Method, bodies map[string][]Stmt) string {
	t.Helper()
	viewPU := &abc.Class{ID: 0x100, Name: "ViewPU"}
	c := &abc.Class{
		ID:         0x200,
		Descriptor: "Lentry/src/main/ets/pages/Index;",
		Name:       "Index",
		SuperID:    viewPU.ID,
		Methods:    methods,
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{viewPU, c},
		ClassByID: map[uint32]*abc.Class{viewPU.ID: viewPU, c.ID: c},
	}
	cache := newMethodCache()
	for _, m := range methods {
		m.ClassID = c.ID
		if m.Code == nil {
			m.Code = &abc.Code{}
		}
		cache.m[m] = &methodEntry{res: &Result{Stmts: bodies[m.Name]}}
	}
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	return b.String()
}

func arkuiCmpObserve(lambda, comp string) Stmt {
	return &ExprStmt{Value: &Call{
		Callee: &Prop{Obj: varExpr("this"), Name: "observeComponentCreation2"},
		Args:   []Expr{varExpr(lambda), varExpr(comp)},
	}}
}

func arkuiCmpPop(comp string) Stmt {
	return &ExprStmt{Value: &Call{
		Callee: &Prop{Obj: varExpr(comp), Name: "pop"},
	}}
}

func TestArkUIBuildSimpleComponentChain(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	text := &abc.Method{ID: 0x23, Name: "$lambda_4"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col, text}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpObserve("$lambda_4", "Text"),
			arkuiCmpPop("Text"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			arkUIStep("Column", "width", stringExpr("100%")),
			arkUIStep("Column", "height", stringExpr("100%")),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", stringExpr("screenprobe")),
			arkUIStep("Text", "fontSize", intExpr(20)),
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    Column() {\n" +
		"      Text(\"screenprobe\").fontSize(20)\n" +
		"    }.width(\"100%\").height(\"100%\")\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing reconstructed build:\n%s", out)
	}
	for _, dropped := range []string{"initialRender(", "$lambda_3(", "$lambda_4("} {
		if strings.Contains(out, dropped) {
			t.Fatalf("compiler scaffold %q was not suppressed:\n%s", dropped, out)
		}
	}
}

func TestArkUIBuildAcceptsInlinedCreateCall(t *testing.T) {
	initial := &abc.Method{ID: 0x31, Name: "initialRender"}
	ta := &abc.Method{ID: 0x32, Name: "$lambda_3"}
	call := &ExprStmt{Value: &Call{
		Callee: &Prop{
			Obj:  &Prop{Obj: varExpr("TextArea"), Name: "create"},
			Name: "call",
		},
		Args: []Expr{varExpr("TextArea"), &ObjectLit{Fields: []ObjectField{{Key: "text", Value: propExpr("this", "status")}}}},
	}}
	out := arkuiRenderFixture(t, []*abc.Method{initial, ta}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "TextArea"),
			arkuiCmpPop("TextArea"),
			&Return{},
		},
		ta.Name: {
			call,
			arkUIStep("TextArea", "width", stringExpr("100%")),
			&Return{},
		},
	})
	want := `    TextArea({ text: this.status }).width("100%")`
	if !strings.Contains(out, want) {
		t.Fatalf("build with inlined create.call missing %q:\n%s", want, out)
	}
}

func TestArkUIBuildNestedChildrenAndAttributes(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	row := &abc.Method{ID: 0x23, Name: "$lambda_4"}
	text := &abc.Method{ID: 0x24, Name: "$lambda_5"}
	button := &abc.Method{ID: 0x25, Name: "$lambda_6"}
	handler := &abc.Method{ID: 0x26, Name: "$lambda_9"}
	about := &abc.Method{ID: 0x27, Name: "aboutToAppear"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col, row, text, button, handler, about}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpObserve("$lambda_4", "Row"),
			arkuiCmpObserve("$lambda_5", "Text"),
			arkuiCmpPop("Text"),
			arkuiCmpObserve("$lambda_6", "Button"),
			// The compiler omits the pop for some leaf components.
			arkuiCmpPop("Row"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			arkUIStep("Column", "width", stringExpr("100%")),
			arkUIStep("Column", "padding", intExpr(8)),
			&Return{},
		},
		row.Name: {
			arkUIStep("Row", "create"),
			arkUIStep("Row", "margin", intExpr(4)),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", stringExpr("hi")),
			arkUIStep("Text", "fontSize", intExpr(12)),
			&Return{},
		},
		button.Name: {
			arkUIStep("Button", "createWithLabel", stringExpr("go")),
			arkUIStep("Button", "onClick", varExpr("$lambda_9")),
			&Return{},
		},
		handler.Name: {
			arkUIStep("this", "retry"),
			&Return{},
		},
		about.Name: {
			&ExprStmt{Value: &Call{Callee: varExpr("boot")}},
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    Column() {\n" +
		"      Row() {\n" +
		"        Text(\"hi\").fontSize(12)\n" +
		"        Button(\"go\").onClick($lambda_9)\n" +
		"      }.margin(4)\n" +
		"    }.width(\"100%\").padding(8)\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing nested build:\n%s", out)
	}
	for _, kept := range []string{"aboutToAppear(", "$lambda_9("} {
		if !strings.Contains(out, kept) {
			t.Fatalf("user method %q was dropped:\n%s", kept, out)
		}
	}
}

func TestArkUIBuildFoldsConditionalAttribute(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	button := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	cond := &Un{Op: "!", X: propExpr("this", "running")}
	out := arkuiRenderFixture(t, []*abc.Method{initial, button}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Button"),
			arkuiCmpPop("Button"),
			&Return{},
		},
		button.Name: {
			&Let{Name: "$acc0", Decl: true, Value: cond},
			&If{
				Cond: cond,
				Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: stringExpr("go")}},
				Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: stringExpr("stop")}},
			},
			arkUIStep("Button", "createWithLabel", varExpr("$acc0")),
			&Let{Name: "$acc1", Decl: true, Value: &Un{Op: "!", X: &Un{Op: "!", X: propExpr("this", "running")}}},
			&If{
				Cond: &Un{Op: "!", X: &Un{Op: "!", X: propExpr("this", "running")}},
				Then: []Stmt{&Assign{Target: varExpr("$acc1"), Value: boolExpr(false)}},
				Else: []Stmt{&Assign{Target: varExpr("$acc1"), Value: boolExpr(true)}},
			},
			arkUIStep("Button", "enabled", varExpr("$acc1")),
			&Return{},
		},
	})
	want := "    Button(!this.running ? \"go\" : \"stop\").enabled(!!this.running ? false : true)\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing folded conditional build:\n%s", out)
	}
}

func TestArkUIBuildUnknownLambdaCallIsFailSafe(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			&ExprStmt{Value: &Call{Callee: varExpr("UnknownHelper")}},
			arkUIStep("Column", "create"),
			&Return{},
		},
	})
	if strings.Contains(out, "  build() {") {
		t.Fatalf("partial build emitted for unknown lambda call:\n%s", out)
	}
	for _, kept := range []string{"initialRender(", "$lambda_3(", "Column.create();"} {
		if !strings.Contains(out, kept) {
			t.Fatalf("fail-safe output dropped %q:\n%s", kept, out)
		}
	}
}

func TestArkUIBuildSuppressesScaffoldPreservesUserCode(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	ctor := &abc.Method{ID: 0x23, Name: "=#Index"}
	about := &abc.Method{ID: 0x24, Name: "aboutToAppear"}
	rerender := &abc.Method{ID: 0x25, Name: "#~@0>#rerender"}
	getEntry := &abc.Method{ID: 0x26, Name: "#~@0<#getEntryName"}
	reset := &abc.Method{ID: 0x27, Name: "#~@0>#resetStateVarsOnReuse"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col, ctor, about, rerender, getEntry, reset}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			&Return{},
		},
		ctor.Name: {
			&Let{Name: "elmtId", Value: varExpr("a6"), Decl: true},
			&If{
				Cond: &Bin{Op: "===", L: varExpr("a6"), R: undefinedExpr()},
				Then: []Stmt{&Assign{Target: varExpr("elmtId"), Value: intExpr(-1)}},
			},
			&ExprStmt{Value: &Call{Callee: varExpr("super"), Args: []Expr{varExpr("a3"), varExpr("elmtId"), varExpr("a8")}}},
			&Assign{Target: propExpr("this", "status"), Value: stringExpr("IDLE")},
			&Assign{Target: propExpr("this", "probe"), Value: &Call{Callee: varExpr("createProbe")}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("this"), Name: "finalizeConstruction"}}},
			&Return{Value: varExpr("this")},
		},
		about.Name: {
			&Assign{Target: propExpr("this", "status"), Value: stringExpr("READY")},
			&Return{},
		},
		rerender.Name: {
			arkUIStep("this", "helper"),
			arkUIStep("this", "updateDirtyElements"),
			&Return{},
		},
		getEntry.Name: {
			&Return{Value: stringExpr("Index")},
		},
		reset.Name: {
			&Assign{Target: propExpr("this", "status"), Value: stringExpr("IDLE")},
			&Return{},
		},
	})
	// build() is reconstructed and template methods are suppressed.
	for _, want := range []string{
		"  build() {\n    Column()\n  }\n",
		"  constructor(...args: any[]) {\n",
		"    this.status = \"IDLE\";\n",
		"    this.probe = createProbe();\n",
		"  aboutToAppear(...args: any[]): any {\n",
		"    this.status = \"READY\";\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing preserved output %q:\n%s", want, out)
		}
	}
	for _, dropped := range []string{
		"initialRender(",
		"$lambda_3(",
		"elmtId",
		"super(",
		"finalizeConstruction",
		"resetStateVarsOnReuse(",
		"getEntryName(",
	} {
		if strings.Contains(out, dropped) {
			t.Fatalf("compiler scaffold %q was not suppressed:\n%s", dropped, out)
		}
	}
	// A user rerender method with more than updateDirtyElements() is kept.
	for _, want := range []string{
		"  rerender(...args: any[]): any {",
		"    this.helper();\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("user rerender method content %q was dropped:\n%s", want, out)
		}
	}
}

func TestArkUIModuleMainBoilerplateDetection(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	main := &abc.Method{ID: 0x23, Name: "func_main_0"}
	viewPU := &abc.Class{ID: 0x100, Name: "ViewPU"}
	c := &abc.Class{
		ID:         0x200,
		Name:       "Index",
		SuperID:    viewPU.ID,
		Methods:    []*abc.Method{initial, col, main},
		SourceFile: "entry/src/main/ets/pages/Index.ts",
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{viewPU, c},
		ClassByID: map[uint32]*abc.Class{viewPU.ID: viewPU, c.ID: c},
	}
	cache := newMethodCache()
	for _, m := range []*abc.Method{initial, col, main} {
		m.ClassID = c.ID
		if m.Code == nil {
			m.Code = &abc.Code{}
		}
	}
	cache.m[initial] = &methodEntry{res: &Result{Stmts: []Stmt{
		arkuiCmpObserve("$lambda_3", "Column"),
		arkuiCmpPop("Column"),
		&Return{},
	}}}
	cache.m[col] = &methodEntry{res: &Result{Stmts: []Stmt{
		arkUIStep("Column", "create"),
		&Return{},
	}}}
	boilerplate := []Stmt{
		&Let{Name: "Index_2", Decl: true},
		&Let{Name: "$acc0", Decl: true, Value: &Un{Op: "!", X: &Un{Op: "!", X: &Bin{
			Op: "in",
			L:  stringExpr("finalizeConstruction"),
			R:  propExpr("ViewPU", "prototype"),
		}}}},
		&If{
			Cond: varExpr("$acc0"),
			Then: []Stmt{&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("Reflect"), Name: "set"},
				Args:   []Expr{propExpr("ViewPU", "prototype"), stringExpr("finalizeConstruction"), varExpr("$lambda")},
			}}},
		},
		&ExprStmt{Value: &Call{
			Callee: varExpr("registerNamedRoute"),
			Args:   []Expr{varExpr("$lambda_2"), stringExpr(""), &ObjectLit{}},
		}},
		&Return{},
	}
	cache.m[main] = &methodEntry{res: &Result{Stmts: boilerplate}}
	if !arkuiSuppressModuleMain(f, c, cache) {
		t.Fatal("compiler boilerplate module main was not suppressed")
	}
	mixed := append([]Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("RunUserSetup")}},
	}, boilerplate...)
	cache.m[main] = &methodEntry{res: &Result{Stmts: mixed}}
	if arkuiSuppressModuleMain(f, c, cache) {
		t.Fatal("module main with user statement was suppressed")
	}
}
