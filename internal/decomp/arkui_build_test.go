package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func arkuiRenderFixture(t *testing.T, methods []*abc.Method, bodies map[string][]Stmt) string {
	t.Helper()
	return arkuiRenderFixtureWithDecls(t, methods, bodies, nil)
}

func arkuiRenderFixtureWithDecls(t *testing.T, methods []*abc.Method, bodies map[string][]Stmt, decls map[string][]string) string {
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
		cache.m[m] = &methodEntry{res: &Result{Stmts: bodies[m.Name], Decls: decls[m.Name]}}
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

func TestArkUIBuildUnknownLambdaCallPreservesStatement(t *testing.T) {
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
	want := "  build() {\n    UnknownHelper();\n    Column()\n  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing partial build preserving unknown helper:\n%s", out)
	}
	for _, dropped := range []string{"initialRender(", "$lambda_3("} {
		if strings.Contains(out, dropped) {
			t.Fatalf("compiler scaffold %q was not suppressed:\n%s", dropped, out)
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
		"  aboutToAppear(...args: any[]): void {\n",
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
		"  rerender(...args: any[]): void {",
		"    this.helper();\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("user rerender method content %q was dropped:\n%s", want, out)
		}
	}
}

func arkuiCmpObserveExpr(lambda string, comp Expr) Stmt {
	return &ExprStmt{Value: &Call{
		Callee: &Prop{Obj: varExpr("this"), Name: "observeComponentCreation2"},
		Args:   []Expr{varExpr(lambda), comp},
	}}
}

func TestArkUIBuildPartialPreservesUnknownStatementsInOrder(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	text := &abc.Method{ID: 0x23, Name: "$lambda_4"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col, text}, map[string][]Stmt{
		initial.Name: {
			&ExprStmt{Value: &Call{Callee: varExpr("UnknownTop")}},
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpObserve("$lambda_4", "Text"),
			arkuiCmpPop("Text"),
			&ExprStmt{Value: &Call{Callee: varExpr("UnknownBottom")}},
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", stringExpr("hi")),
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    UnknownTop();\n" +
		"    Column() {\n" +
		"      Text(\"hi\")\n" +
		"      UnknownBottom();\n" +
		"    }\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing partial build with unknown statements in order:\n%s", out)
	}
	if strings.Contains(out, "initialRender(") {
		t.Fatalf("initialRender was not replaced by build:\n%s", out)
	}
	if got := strings.Count(out, "  build() {"); got != 1 {
		t.Fatalf("expected exactly one build method, got %d:\n%s", got, out)
	}
}

func TestArkUIBuildConditionalArrayTempFolding(t *testing.T) {
	initial := &abc.Method{ID: 0x31, Name: "initialRender"}
	text := &abc.Method{ID: 0x32, Name: "$lambda_3"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, text}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Text"),
			arkuiCmpPop("Text"),
			&Return{},
		},
		text.Name: {
			&Let{Name: "v2", Decl: true},
			&Let{Name: "$t1", Decl: true, Value: &ObjectLit{Fields: []ObjectField{{Key: "colors", Value: nullExpr()}}}},
			&If{
				Cond: propExpr("this", "plain"),
				Then: []Stmt{
					&Let{Name: "$t2", Decl: true, Value: &ArrayLit{}},
					&Assign{Target: &Index{Obj: varExpr("$t2"), Idx: intExpr(0)}, Value: stringExpr("red")},
					&Assign{Target: varExpr("v2"), Value: varExpr("$t2")},
				},
				Else: []Stmt{
					&Let{Name: "$t3", Decl: true, Value: &ArrayLit{}},
					&Assign{Target: &Index{Obj: varExpr("$t3"), Idx: intExpr(0)}, Value: stringExpr("blue")},
					&Assign{Target: varExpr("v2"), Value: varExpr("$t3")},
				},
			},
			&Assign{Target: &Prop{Obj: varExpr("$t1"), Name: "colors"}, Value: varExpr("v2")},
			arkUIStep("Text", "create", stringExpr("state")),
			arkUIStep("Text", "linearGradient", varExpr("$t1")),
			&Return{},
		},
	})
	want := `    Text("state").linearGradient({ colors: this.plain ? ["red"] : ["blue"] })`
	if !strings.Contains(out, want) {
		t.Fatalf("missing folded conditional array build %q:\n%s", want, out)
	}
}

func TestArkUIBuildCustomComponentFromMetadata(t *testing.T) {
	initial := &abc.Method{ID: 0x31, Name: "initialRender"}
	child := &abc.Method{ID: 0x32, Name: "$lambda_3"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, child}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserveExpr("$lambda_3", &ObjectLit{Fields: []ObjectField{
				{Key: "name", Value: stringExpr("Child")},
			}}),
			arkuiCmpPop("Child"),
			&Return{},
		},
		child.Name: {
			&Let{Name: "paramsLambda", Decl: true, Value: &Arrow{Body: []Stmt{&Return{}}}},
			&If{
				Cond: &Un{Op: "!", X: varExpr("arg1")},
				Then: []Stmt{
					&ExprStmt{Value: &Call{
						Callee: &Prop{Obj: varExpr("this"), Name: "updateStateVarsOfChildByElmtId"},
						Args:   []Expr{varExpr("arg0"), &ObjectLit{}},
					}},
				},
				Else: []Stmt{
					&Let{Name: "$t4", Decl: true, Value: &New{
						Callee: varExpr("p5399"),
						Args: []Expr{varExpr("this"), &ObjectLit{Fields: []ObjectField{
							{Key: "viewModel", Value: propExpr("this", "vm")},
						}}, undefinedExpr(), varExpr("arg0")},
					}},
					&ExprStmt{Value: &Call{
						Callee: &Prop{Obj: varExpr("ViewPU"), Name: "create"},
						Args:   []Expr{varExpr("$t4")},
					}},
					&Assign{
						Target: &Prop{Obj: varExpr("$t4"), Name: "paramsGenerator_"},
						Value:  varExpr("paramsLambda"),
					},
				},
			},
			&Return{},
		},
	})
	want := "    Child({ viewModel: this.vm })"
	if !strings.Contains(out, want) {
		t.Fatalf("missing custom component build %q:\n%s", want, out)
	}
	for _, dropped := range []string{"initialRender(", "$lambda_3(", "observeComponentCreation2", "updateStateVars"} {
		if strings.Contains(out, dropped) {
			t.Fatalf("custom component scaffold %q leaked:\n%s", dropped, out)
		}
	}
}

func TestArkUIBuildObserveInlineArrowCallback(t *testing.T) {
	initial := &abc.Method{ID: 0x31, Name: "initialRender"}
	arrow := &Arrow{
		Params: []string{"arg0", "arg1"},
		Body: []Stmt{
			arkUIStep("Row", "create"),
			arkUIStep("Row", "width", intExpr(10)),
			&Return{},
		},
	}
	out := arkuiRenderFixture(t, []*abc.Method{initial}, map[string][]Stmt{
		initial.Name: {
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("this"), Name: "observeComponentCreation2"},
				Args:   []Expr{arrow, varExpr("Row")},
			}},
			arkuiCmpPop("Row"),
			&Return{},
		},
	})
	want := "  build() {\n    Row().width(10)\n  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing build from inline observe callback:\n%s", out)
	}
}

func TestArkUIBuildForEachInlineGeneratorsAndLocalArray(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	foreach := &abc.Method{ID: 0x42, Name: "$lambda_3"}
	text := &abc.Method{ID: 0x43, Name: "$lambda_4"}
	itemArrow := &Arrow{
		Params: []string{"it"},
		Body: []Stmt{
			arkuiCmpObserve("$lambda_4", "Text"),
			arkuiCmpPop("Text"),
			&Return{},
		},
	}
	keyArrow := &Arrow{Params: []string{"x"}, Result: propExpr("x", "id")}
	out := arkuiRenderFixture(t, []*abc.Method{initial, foreach, text}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "ForEach"),
			arkuiCmpPop("ForEach"),
			&Return{},
		},
		foreach.Name: {
			arkUIStep("ForEach", "create"),
			&Let{Name: "$t1", Decl: true, Value: &ArrayLit{}},
			&Assign{
				Target: &Index{Obj: varExpr("$t1"), Idx: intExpr(0)},
				Value:  propExpr("this", "items"),
			},
			arkuiCallStmt("this", "forEachUpdateFunction",
				varExpr("arg0"), varExpr("$t1"), itemArrow, keyArrow, boolExpr(false), boolExpr(false)),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", varExpr("it")),
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    ForEach([this.items], (it: any) => {\n" +
		"      Text(it)\n" +
		"    }, (x: any) => x.id)\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing ForEach with inline generators:\n%s", out)
	}
	for _, dropped := range []string{"initialRender(", "$lambda_3(", "$lambda_4(", "forEachUpdateFunction", "$t1"} {
		if strings.Contains(out, dropped) {
			t.Fatalf("ForEach scaffold %q leaked:\n%s", dropped, out)
		}
	}
}

func TestArkUIBuildAnimationWrapperAndBoundAttribute(t *testing.T) {
	initial := &abc.Method{ID: 0x31, Name: "initialRender"}
	img := &abc.Method{ID: 0x32, Name: "$lambda_3"}
	anim := func(arg Expr) Stmt {
		return &ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("$t0"), Name: "animation"},
			Args:   []Expr{arg},
		}}
	}
	out := arkuiRenderFixture(t, []*abc.Method{initial, img}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Image"),
			arkuiCmpPop("Image"),
			&Return{},
		},
		img.Name: {
			&Let{Name: "$t0", Decl: true, Value: propExpr("globalThis", "Context")},
			arkUIStep("Image", "create"),
			anim(&ObjectLit{Fields: []ObjectField{{Key: "duration", Value: intExpr(300)}}}),
			arkUIStep("Image", "width", intExpr(10)),
			&ExprStmt{Value: &Call{
				Callee: &Call{
					Callee: &Prop{Obj: &Prop{Obj: varExpr("Image"), Name: "attributeModifier"}, Name: "bind"},
					Args:   []Expr{varExpr("this")},
				},
				Args: []Expr{&Call{Callee: varExpr("WeAttr")}},
			}},
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: propExpr("globalThis", "Context"), Name: "animation"},
				Args:   []Expr{nullExpr()},
			}},
			&Return{},
		},
	})
	want := "    Image().width(10).attributeModifier(WeAttr()).animation({ duration: 300 })"
	if !strings.Contains(out, want) {
		t.Fatalf("missing animation/bound-attribute build:\n%s", out)
	}
	if strings.Contains(out, "globalThis.Context.animation") {
		t.Fatalf("animation wrapper leaked:\n%s", out)
	}
}

func TestArkUIBuildMultiBranchIfPreservesBuilderCalls(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	ifLambda := &abc.Method{ID: 0x42, Name: "$lambda_3"}
	text := &abc.Method{ID: 0x43, Name: "$lambda_4"}
	zero := &Arrow{Body: []Stmt{arkuiCmpObserve("$lambda_4", "Text"), &Return{}}}
	one := &Arrow{Body: []Stmt{arkuiCallStmt("this", "buildOne"), &Return{}}}
	other := &Arrow{Body: []Stmt{arkuiCallStmt("this", "buildOther"), &Return{}}}
	out := arkuiRenderFixture(t, []*abc.Method{initial, ifLambda, text}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "If"),
			arkuiCmpPop("If"),
			&Return{},
		},
		ifLambda.Name: {
			arkUIStep("If", "create"),
			&If{
				Cond: &Bin{Op: "!=", L: propExpr("this", "mode"), R: intExpr(0)},
				Then: []Stmt{&If{
					Cond: &Bin{Op: "!=", L: propExpr("this", "mode"), R: intExpr(1)},
					Then: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(2), other)},
					Else: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(1), one)},
				}},
				Else: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(0), zero)},
			},
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", stringExpr("zero")),
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    if (this.mode == 0) {\n" +
		"      Text(\"zero\")\n" +
		"    } else {\n" +
		"      if (this.mode == 1) {\n" +
		"        this.buildOne();\n" +
		"      } else {\n" +
		"        this.buildOther();\n" +
		"      }\n" +
		"    }\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing multi-branch If build:\n%s", out)
	}
	for _, dropped := range []string{"initialRender(", "$lambda_3(", "$lambda_4(", "ifElseBranchUpdateFunction"} {
		if strings.Contains(out, dropped) {
			t.Fatalf("If scaffold %q leaked:\n%s", dropped, out)
		}
	}
}

func TestArkUIBuildPreservesUnknownAfterAttributes(t *testing.T) {
	initial := &abc.Method{ID: 0x31, Name: "initialRender"}
	col := &abc.Method{ID: 0x32, Name: "$lambda_3"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			arkUIStep("Column", "width", intExpr(10)),
			&ExprStmt{Value: &Call{Callee: varExpr("UnknownAfter")}},
			&Return{},
		},
	})
	want := "  build() {\n    Column().width(10)\n    UnknownAfter();\n  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing builder suffix preservation:\n%s", out)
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

func arkuiCallStmt(recv, method string, args ...Expr) Stmt {
	return &ExprStmt{Value: &Call{
		Callee: &Prop{Obj: varExpr(recv), Name: method},
		Args:   args,
	}}
}

func TestStripArkUIParameterAliases(t *testing.T) {
	observe := arkuiCmpObserve("$lambda_11", "Text")
	stmts := []Stmt{
		&Assign{Target: varExpr("item"), Value: varExpr("_item")},
		&Assign{Target: varExpr("other"), Value: varExpr("_item")},
		observe,
	}
	w := bodyRewrite{realParams: true, params: []argLocalParam{{name: "_item"}}}
	got := stripArkUIParameterAliases(stmts, w)
	if len(got) != 1 || got[0] != observe {
		t.Fatalf("parameter aliases were not stripped: %s", StmtsToString(got))
	}
	// An assignment from a non-parameter variable is source logic, not a
	// compiler alias, and must stay intact.
	kept := []Stmt{
		&Assign{Target: varExpr("item"), Value: varExpr("source")},
		observe,
	}
	if got := stripArkUIParameterAliases(kept, w); len(got) != len(kept) {
		t.Fatalf("non-parameter assignment was stripped: %s", StmtsToString(got))
	}
}

func TestArkUIBuildFoldsNestedConditionalChain(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	text := &abc.Method{ID: 0x42, Name: "$lambda_3"}
	condDone := &Bin{Op: "!==", L: stringExpr("DONE"), R: propExpr("this", "state")}
	condCrash := &Bin{Op: "===", L: stringExpr("TARGET_CRASHED"), R: propExpr("this", "state")}
	condErr := &Bin{Op: "!==", L: stringExpr("ERROR"), R: propExpr("this", "state")}
	out := arkuiRenderFixture(t, []*abc.Method{initial, text}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Text"),
			arkuiCmpPop("Text"),
			&Return{},
		},
		text.Name: {
			&Let{Name: "$acc2", Decl: true, Value: &Bin{Op: "===", L: stringExpr("DONE"), R: propExpr("this", "state")}},
			&If{
				Cond: condDone,
				Then: []Stmt{
					&Let{Name: "$acc3", Decl: true, Value: condCrash},
					&If{
						Cond: condCrash,
						Then: []Stmt{&Assign{Target: varExpr("$acc3"), Value: stringExpr("#1a6ee0")}},
						Else: []Stmt{
							&Let{Name: "$acc4", Decl: true, Value: condErr},
							&If{Cond: condErr},
							&Assign{Target: varExpr("$acc3"), Value: varExpr("$acc4")},
						},
					},
					&Assign{Target: varExpr("$acc2"), Value: varExpr("$acc3")},
				},
				Else: []Stmt{&Assign{Target: varExpr("$acc2"), Value: stringExpr("#15803d")}},
			},
			arkUIStep("Text", "create", stringExpr("state")),
			arkUIStep("Text", "fontColor", varExpr("$acc2")),
			&Return{},
		},
	})
	want := `    Text("state").fontColor("DONE" !== this.state ? "TARGET_CRASHED" === this.state ? "#1a6ee0" : "ERROR" !== this.state : "#15803d")`
	if !strings.Contains(out, want) {
		t.Fatalf("missing nested conditional build %q:\n%s", want, out)
	}
	if strings.Contains(out, "$acc") || strings.Contains(out, "$lambda_3(") {
		t.Fatalf("conditional temporaries leaked into output:\n%s", out)
	}
}

func TestArkUIBuildTempReuseAndCallAttributes(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	button := &abc.Method{ID: 0x42, Name: "$lambda_3"}
	out := arkuiRenderFixtureWithDecls(t, []*abc.Method{initial, button}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Button"),
			arkuiCmpPop("Button"),
			&Return{},
		},
		button.Name: {
			&Assign{
				Target: varExpr("v2"),
				Value: &Ternary{
					Cond: &Un{Op: "!", X: propExpr("this", "running")},
					Then: stringExpr("run"),
					Else: stringExpr("stop"),
				},
			},
			arkUIStep("Button", "createWithLabel", varExpr("v2")),
			arkUIStep("Button", "width", stringExpr("100%")),
			&Assign{
				Target: varExpr("v2"),
				Value: &Ternary{
					Cond: &Un{Op: "!", X: &Un{Op: "!", X: propExpr("this", "running")}},
					Then: boolExpr(false),
					Else: boolExpr(true),
				},
			},
			arkUIStep("Button", "enabled", varExpr("v2")),
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: &Prop{Obj: varExpr("Button"), Name: "fontColor"}, Name: "call"},
				Args:   []Expr{varExpr("Button"), stringExpr("red")},
			}},
			&Let{Name: "$t1", Decl: true, Value: propExpr("Button", "margin")},
			&Let{Name: "$t2", Decl: true, Value: &Call{Callee: varExpr("isRunning")}},
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("$t1"), Name: "call"},
				Args: []Expr{varExpr("Button"), &Ternary{
					Cond: &Un{Op: "!", X: &Un{Op: "!", X: varExpr("$t2")}},
					Then: boolExpr(false),
					Else: boolExpr(true),
				}},
			}},
			&Return{},
		},
	}, map[string][]string{
		"$lambda_3": {"v2"},
	})
	want := `    Button(!this.running ? "run" : "stop").width("100%").enabled(!!this.running ? false : true).fontColor("red").margin(!!isRunning() ? false : true)`
	if !strings.Contains(out, want) {
		t.Fatalf("missing temp/call-attribute build:\n%s", out)
	}
	for _, leaked := range []string{"v2 =", "$t1", "$t2", ".call("} {
		if strings.Contains(out, leaked) {
			t.Fatalf("temporary %q leaked into output:\n%s", leaked, out)
		}
	}
}

func TestArkUIBuildForEachDirectItemBuilder(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	foreach := &abc.Method{ID: 0x42, Name: "$lambda_30"}
	itemGen := &abc.Method{ID: 0x43, Name: "itemGen"}
	text := &abc.Method{ID: 0x44, Name: "$lambda_31"}
	key := &abc.Method{ID: 0x45, Name: "$lambda_32"}
	key.Code = &abc.Code{NumArgs: 5}
	key.DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "line", Register: 3},
		{Name: "idx", Register: 4},
	}}
	out := arkuiRenderFixture(t, []*abc.Method{initial, foreach, itemGen, text, key}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_30", "ForEach"),
			arkuiCmpPop("ForEach"),
			&Return{},
		},
		foreach.Name: {
			arkUIStep("ForEach", "create"),
			arkuiCallStmt("this", "forEachUpdateFunction",
				varExpr("a3"), propExpr("this", "lines"), varExpr("itemGen"), varExpr("$lambda_32"), boolExpr(false), boolExpr(true)),
			&Return{},
		},
		itemGen.Name: {
			arkuiCmpObserve("$lambda_31", "Text"),
			arkuiCmpPop("Text"),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", varExpr("line")),
			arkUIStep("Text", "fontSize", intExpr(11)),
			&Return{},
		},
		key.Name: {
			&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: varExpr("a4")}},
		},
	})
	want := "  build() {\n" +
		"    ForEach(this.lines, (line: any) => {\n" +
		"      Text(line).fontSize(11)\n" +
		"    }, (line: any, idx: any) => line + idx)\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing direct ForEach build:\n%s", out)
	}
	for _, dropped := range []string{"initialRender(", "$lambda_30(", "itemGen(", "$lambda_32(", "forEachUpdateFunction"} {
		if strings.Contains(out, dropped) {
			t.Fatalf("ForEach scaffold %q was not suppressed:\n%s", dropped, out)
		}
	}
}

func TestArkUIBuildForEachListItemDeepRender(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	foreach := &abc.Method{ID: 0x42, Name: "$lambda_40"}
	itemGen := &abc.Method{ID: 0x43, Name: "itemGen"}
	itemCreation := &abc.Method{ID: 0x44, Name: "itemCreation"}
	itemCreation2 := &abc.Method{ID: 0x45, Name: "itemCreation2"}
	deep := &abc.Method{ID: 0x46, Name: "deepRenderFunction"}
	text := &abc.Method{ID: 0x47, Name: "$lambda_41"}
	key := &abc.Method{ID: 0x48, Name: "$lambda_42"}
	key.Code = &abc.Code{NumArgs: 5}
	key.DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "item", Register: 3},
		{Name: "idx", Register: 4},
	}}
	deepCreate := func() *ExprStmt {
		return &ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("ListItem"), Name: "create"},
			Args:   []Expr{varExpr("deepRenderFunction"), boolExpr(true)},
		}}
	}
	out := arkuiRenderFixture(t, []*abc.Method{initial, foreach, itemGen, itemCreation, itemCreation2, deep, text, key}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_40", "ForEach"),
			arkuiCmpPop("ForEach"),
			&Return{},
		},
		foreach.Name: {
			arkUIStep("ForEach", "create"),
			arkuiCallStmt("this", "forEachUpdateFunction",
				varExpr("a3"), propExpr("this", "lines"), varExpr("itemGen"), varExpr("$lambda_42"), boolExpr(false), boolExpr(true)),
			&Return{},
		},
		itemGen.Name: {
			arkuiCmpObserve("itemCreation2", "ListItem"),
			arkuiCmpPop("ListItem"),
			&Return{},
		},
		itemCreation.Name:  {deepCreate(), &Return{}},
		itemCreation2.Name: {deepCreate(), &Return{}},
		deep.Name: {
			&ExprStmt{Value: &Call{
				Callee: varExpr("itemCreation"),
				Args:   []Expr{varExpr("a3"), varExpr("a4")},
			}},
			arkuiCmpObserve("$lambda_41", "Text"),
			arkuiCmpPop("Text"),
			arkuiCmpPop("ListItem"),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", varExpr("item")),
			arkUIStep("Text", "fontSize", intExpr(11)),
			&Return{},
		},
		key.Name: {
			&Return{Value: varExpr("a4")},
		},
	})
	if strings.Contains(out, "itemCreation.") {
		t.Fatalf("deep-render wrapper emitted as attribute:\n%s", out)
	}
	want := "  build() {\n" +
		"    ForEach(this.lines, (item: any) => {\n" +
		"      ListItem() {\n" +
		"        Text(item).fontSize(11)\n" +
		"      }\n" +
		"    }, (item: any, idx: any) => idx)\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing ListItem deep-render ForEach build:\n%s", out)
	}
	for _, dropped := range []string{"itemGen(", "itemCreation(", "itemCreation2(", "deepRenderFunction("} {
		if strings.Contains(out, dropped) {
			t.Fatalf("deep-render scaffold %q was not suppressed:\n%s", dropped, out)
		}
	}
}

func TestArkUIBuildIfBlock(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	ifLambda := &abc.Method{ID: 0x42, Name: "$lambda_50"}
	thenBranch := &abc.Method{ID: 0x43, Name: "$lambda_51"}
	elseBranch := &abc.Method{ID: 0x44, Name: "$lambda_52"}
	yesText := &abc.Method{ID: 0x45, Name: "$lambda_53"}
	noText := &abc.Method{ID: 0x46, Name: "$lambda_54"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, ifLambda, thenBranch, elseBranch, yesText, noText}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_50", "If"),
			arkuiCmpPop("If"),
			&Return{},
		},
		ifLambda.Name: {
			arkUIStep("If", "create"),
			&If{
				Cond: &Un{Op: "!", X: propExpr("this", "show")},
				Then: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(1), varExpr("$lambda_52"))},
				Else: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(0), varExpr("$lambda_51"))},
			},
			&Return{},
		},
		thenBranch.Name: {
			arkuiCmpObserve("$lambda_53", "Text"),
			arkuiCmpPop("Text"),
			&Return{},
		},
		elseBranch.Name: {
			arkuiCmpObserve("$lambda_54", "Text"),
			arkuiCmpPop("Text"),
			&Return{},
		},
		yesText.Name: {
			arkUIStep("Text", "create", stringExpr("yes")),
			&Return{},
		},
		noText.Name: {
			arkUIStep("Text", "create", stringExpr("no")),
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    if (this.show) {\n" +
		"      Text(\"yes\")\n" +
		"    } else {\n" +
		"      Text(\"no\")\n" +
		"    }\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing If block build:\n%s", out)
	}
	for _, dropped := range []string{"initialRender(", "$lambda_50(", "$lambda_51(", "$lambda_52(", "ifElseBranchUpdateFunction"} {
		if strings.Contains(out, dropped) {
			t.Fatalf("If scaffold %q was not suppressed:\n%s", dropped, out)
		}
	}
}

func TestArkUIBuildMalformedIfPreservesBranchStatement(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	ifLambda := &abc.Method{ID: 0x42, Name: "$lambda_3"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, ifLambda}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "If"),
			arkuiCmpPop("If"),
			&Return{},
		},
		ifLambda.Name: {
			arkUIStep("If", "create"),
			&If{
				Cond: propExpr("this", "show"),
				Then: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(0), varExpr("$lambda_missing"))},
			},
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    if (this.show) {\n" +
		"      this.ifElseBranchUpdateFunction(0, $lambda_missing);\n" +
		"    }\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing partial If preserving unknown branch:\n%s", out)
	}
	for _, dropped := range []string{"initialRender(", "$lambda_3("} {
		if strings.Contains(out, dropped) {
			t.Fatalf("compiler scaffold %q was not suppressed:\n%s", dropped, out)
		}
	}
}

func TestArkUIBuildUnsupportedRepeatPreservesRawObserve(t *testing.T) {
	initial := &abc.Method{ID: 0x41, Name: "initialRender"}
	repeat := &abc.Method{ID: 0x42, Name: "$lambda_3"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, repeat}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Repeat"),
			arkuiCmpPop("Repeat"),
			&Return{},
		},
		repeat.Name: {
			arkUIStep("Repeat", "create"),
			&Return{},
		},
	})
	for _, want := range []string{
		"  build() {\n",
		"this.observeComponentCreation2($lambda_3, Repeat);",
		"Repeat.pop();",
		"Repeat.create();",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("partial Repeat output missing %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "initialRender(") {
		t.Fatalf("initialRender was not replaced by build:\n%s", out)
	}
}

func TestArkUIBuildSurvivesCollidingModuleLambdaNames(t *testing.T) {
	viewPU := &abc.Class{ID: 0x100, Name: "ViewPU"}
	ctor := &abc.Method{ID: 0x21, Name: "#~@0=#Index", Code: &abc.Code{NumArgs: 3}}
	groupLambda := &abc.Method{ID: 0x22, Name: "#~@0=@0*#", Code: &abc.Code{NumArgs: 3}}
	col := &abc.Method{ID: 0x23, Name: "#~@0>@1*#", Code: &abc.Code{NumArgs: 3}}
	button := &abc.Method{ID: 0x24, Name: "#~@0>@1*#^1", Code: &abc.Code{NumArgs: 3}}
	click := &abc.Method{ID: 0x25, Name: "#~@0>@1*#^2", Code: &abc.Code{NumArgs: 3}}
	initial := &abc.Method{ID: 0x26, Name: "#~@0>#initialRender", Code: &abc.Code{NumArgs: 3}}
	about := &abc.Method{ID: 0x27, Name: "#~@0>#aboutToAppear", Code: &abc.Code{NumArgs: 3}}
	topStub := &abc.Method{ID: 0x28, Name: "#*#", Code: &abc.Code{}}
	topRoute := &abc.Method{ID: 0x29, Name: "#*#^1", Code: &abc.Code{}}
	c := &abc.Class{
		ID:         0x200,
		Descriptor: "L&entry/src/main/ets/pages/Index&;",
		Name:       "Index",
		SuperID:    viewPU.ID,
		Methods:    []*abc.Method{ctor, groupLambda, col, button, click, initial, about, topStub, topRoute},
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{viewPU, c},
		ClassByID: map[uint32]*abc.Class{viewPU.ID: viewPU, c.ID: c},
	}
	cache := newMethodCache()
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	entries := map[*abc.Method][]Stmt{
		ctor:        {&Return{Value: varExpr("this")}},
		groupLambda: {&Return{}},
		col: {
			arkUIStep("Column", "create"),
			arkUIStep("Column", "width", stringExpr("100%")),
			&Return{},
		},
		button: {
			arkUIStep("Button", "createWithLabel", stringExpr("go")),
			arkUIStep("Button", "onClick", varExpr("$lambda_4")),
			&Return{},
		},
		click: {
			&Let{Name: "$capture_a2", Decl: true},
			&ExprStmt{Value: &Call{Callee: &Prop{
				Obj:  &Prop{Obj: varExpr("$capture_a2"), Name: "probe"},
				Name: "retry",
			}}},
			&Return{},
		},
		initial: {
			arkuiCmpObserve("$lambda_2", "Column"),
			arkuiCmpObserve("$lambda_3", "Button"),
			arkuiCmpPop("Button"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		about:   {&Return{}},
		topStub: {&Return{}},
		topRoute: {&Return{Value: &New{
			Callee: varExpr("Index"),
			Args:   []Expr{undefinedExpr(), &ObjectLit{}},
		}}},
	}
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{Stmts: entries[m]}}
	}
	// The top-level route lambda renders as $lambda_2, colliding with the
	// Column builder lambda in the class group's own namespace.
	builders := map[*abc.Method]bool{}
	markArkUIComponentBuilders(f, c, cache, builders)
	for _, want := range []*abc.Method{initial, col, button} {
		if !builders[want] {
			t.Fatalf("builder lambda %s was not identified", want.Name)
		}
	}
	if builders[topRoute] || builders[topStub] || builders[click] {
		t.Fatalf("non-builder lambda was marked as a component builder: %#v", builders)
	}
	prepareGroupRendering(f, []*abc.Class{c}, cache)
	if cache.inlined[col] || cache.inlined[button] {
		t.Fatalf("component builder lambda was inlined into another method")
	}
	var b strings.Builder
	renderModuleRecord(&b, f, c, map[string]int{}, cache, &groupBuild{}, nil, nil)
	out := b.String()
	for _, want := range []string{
		"build() {",
		`Column()`,
		`Button("go")`,
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing reconstructed build fragment %q:\n%s", want, out)
		}
	}
	for _, bad := range []string{"initialRender(", "$lambda_2(...args"} {
		if strings.Contains(out, bad) {
			t.Fatalf("component scaffold %q leaked without build reconstruction:\n%s", bad, out)
		}
	}
}

func TestArkUILegacyModuleMainWiringSuppressed(t *testing.T) {
	c := &abc.Class{
		ID:         0x300,
		Name:       "Index",
		Descriptor: "L&entry/src/main/ets/pages/Index&;",
	}
	ctor := &abc.Method{ID: 0x31, ClassID: c.ID, Name: "#~@0=#Index", Code: &abc.Code{NumArgs: 3}}
	about := &abc.Method{ID: 0x32, ClassID: c.ID, Name: "#~@0>#aboutToAppear", Code: &abc.Code{NumArgs: 3}}
	entry := &abc.Method{ID: 0x33, ClassID: c.ID, Name: "#~@0<#getEntryName", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 0x34, ClassID: c.ID, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor, about, entry, main}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{c},
		ClassByID: map[uint32]*abc.Class{c.ID: c},
	}
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{Stmts: []Stmt{&Return{}}}}
	}
	body := []Stmt{
		&Let{Name: "$acc0", Decl: true, Value: &Un{Op: "!", X: &Bin{
			Op: "in",
			L:  stringExpr("finalizeConstruction"),
			R:  propExpr("ViewPU", "prototype"),
		}}},
		&Let{Name: "Index", Decl: true, Value: varExpr("ViewPU")},
		&If{
			Cond: varExpr("$acc0"),
			Then: []Stmt{&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("Reflect"), Name: "set"},
				Args:   []Expr{propExpr("ViewPU", "prototype"), stringExpr("finalizeConstruction"), varExpr("$lambda")},
			}}},
		},
		&Assign{
			Target: &Prop{Obj: &Prop{Obj: varExpr("Index"), Name: "prototype"}, Name: "aboutToAppear"},
			Value:  varExpr("aboutToAppear"),
		},
		&Assign{
			Target: &Prop{Obj: varExpr("Index"), Name: "getEntryName"},
			Value:  varExpr("getEntryName"),
		},
		&ExprStmt{Value: &Call{
			Callee: varExpr("registerNamedRoute"),
			Args:   []Expr{varExpr("$lambda_2"), stringExpr(""), &ObjectLit{}},
		}},
		&Return{},
	}
	cache.m[main] = &methodEntry{res: &Result{Stmts: body}}
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("legacy ArkUI moduleMain wiring was not suppressed")
	}
	// A real user effect in module setup still keeps $moduleMain.
	withEffect := append(append([]Stmt(nil), body[:len(body)-1]...),
		&ExprStmt{Value: &Call{Callee: varExpr("userSetup")}},
		&Return{},
	)
	cache.m[main] = &methodEntry{res: &Result{Stmts: withEffect}}
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain with user effect was suppressed")
	}
	// Branch-assigned finalize guards are not the direct Reflect.set wiring.
	guardBranch := []Stmt{
		&If{
			Cond: &Bin{Op: "in", L: stringExpr("finalizeConstruction"), R: propExpr("ViewPU", "prototype")},
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: boolExpr(false)}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: boolExpr(true)}},
		},
		&Return{},
	}
	cache.m[main] = &methodEntry{res: &Result{Stmts: guardBranch}}
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("guarded $acc0 branch moduleMain was suppressed")
	}
}

func arkuiCanRetakeGuard(cond Expr, body []Stmt) *If {
	return &If{
		Cond: &Un{Op: "!", X: &Call{
			Callee: &Prop{Obj: varExpr("If"), Name: "canRetake"},
			Args:   []Expr{cond},
		}},
		Then: body,
	}
}

func TestArkUIBuildUnwrapsCanRetakeGuardPreservingCondition(t *testing.T) {
	initial := &abc.Method{ID: 0x51, Name: "initialRender"}
	stack := &abc.Method{ID: 0x52, Name: "$lambda_3"}
	text := &abc.Method{ID: 0x53, Name: "$lambda_4"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, stack, text}, map[string][]Stmt{
		initial.Name: {
			&If{
				Cond: &Bin{Op: ">", L: propExpr("this", "count"), R: intExpr(0)},
				Then: []Stmt{
					arkuiCanRetakeGuard(stringExpr("layer"), []Stmt{
						arkuiCmpObserve("$lambda_3", "Stack"),
						arkuiCmpObserve("$lambda_4", "Text"),
						arkuiCmpPop("Text"),
						arkuiCmpPop("Stack"),
					}),
				},
			},
			&Return{},
		},
		stack.Name: {
			arkUIStep("Stack", "create"),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", stringExpr("x")),
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    if (this.count > 0) {\n" +
		"      Stack() {\n" +
		"        Text(\"x\")\n" +
		"      }\n" +
		"    }\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing unwrapped canRetake build:\n%s", out)
	}
	for _, bad := range []string{"canRetake", "If.create", "observeComponentCreation2"} {
		if strings.Contains(out, bad) {
			t.Fatalf("compiler guard %q leaked:\n%s", bad, out)
		}
	}
}

func TestArkUIBuildUnwrapsCanRetakeInsideIfBranchLambda(t *testing.T) {
	initial := &abc.Method{ID: 0x61, Name: "initialRender"}
	ifLambda := &abc.Method{ID: 0x62, Name: "$lambda_3"}
	thenBranch := &abc.Method{ID: 0x63, Name: "$lambda_4"}
	yesText := &abc.Method{ID: 0x64, Name: "$lambda_5"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, ifLambda, thenBranch, yesText}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "If"),
			arkuiCmpPop("If"),
			&Return{},
		},
		ifLambda.Name: {
			arkUIStep("If", "create"),
			&If{
				Cond: propExpr("this", "show"),
				Then: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(0), varExpr("$lambda_4"))},
			},
			&Return{},
		},
		thenBranch.Name: {
			arkuiCanRetakeGuard(stringExpr("title"), []Stmt{
				arkuiCmpObserve("$lambda_5", "Text"),
				arkuiCmpPop("Text"),
			}),
			&Return{},
		},
		yesText.Name: {
			arkUIStep("Text", "create", stringExpr("yes")),
			&Return{},
		},
	})
	want := "  build() {\n" +
		"    if (this.show) {\n" +
		"      Text(\"yes\")\n" +
		"    }\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing branch canRetake unwrap:\n%s", out)
	}
	if strings.Contains(out, "canRetake") {
		t.Fatalf("canRetake guard leaked in branch:\n%s", out)
	}
}

func TestArkUIBuildInterleavedRawStatementKeepsOrder(t *testing.T) {
	initial := &abc.Method{ID: 0x71, Name: "initialRender"}
	col := &abc.Method{ID: 0x72, Name: "$lambda_3"}
	create := arkUIStep("Column", "create")
	width := arkUIStep("Column", "width", intExpr(10))
	gesture := arkUIStep("globalThis.Gesture", "create")
	gesturePop := arkUIStep("globalThis.Gesture", "pop")
	height := arkUIStep("Column", "height", intExpr(20))
	out := arkuiRenderFixture(t, []*abc.Method{initial, col}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {create, width, gesture, gesturePop, height, &Return{}},
	})
	want := "  build() {\n" +
		"    Column().width(10)\n" +
		"    globalThis.Gesture.create();\n" +
		"    globalThis.Gesture.pop();\n" +
		"    Column.height(20);\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing ordered interleaved raw build:\n%s", out)
	}
	if strings.Contains(out, "observeComponentCreation2") {
		t.Fatalf("component subtree was rejected instead of preserving raw statements:\n%s", out)
	}
}

func TestArkUIBuildForEachNamedGeneratorsAndCreatePop(t *testing.T) {
	initial := &abc.Method{ID: 0x81, Name: "initialRender"}
	foreach := &abc.Method{ID: 0x82, Name: "$lambda_3"}
	itemGen := &abc.Method{ID: 0x83, Name: "forEachItemGenFunction_2"}
	text := &abc.Method{ID: 0x84, Name: "$lambda_4"}
	keyGen := &abc.Method{ID: 0x85, Name: "forEachKeyGenFunction"}
	keyGen.Code = &abc.Code{NumArgs: 5}
	keyGen.DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "sticker", Register: 3},
		{Name: "index", Register: 4},
	}}
	out := arkuiRenderFixture(t, []*abc.Method{initial, foreach, itemGen, text, keyGen}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "ForEach"),
			arkuiCmpPop("ForEach"),
			&Return{},
		},
		foreach.Name: {
			arkUIStep("ForEach", "create"),
			arkuiCallStmt("this", "forEachUpdateFunction",
				varExpr("arg0"), propExpr("this", "stickers"), varExpr("forEachItemGenFunction_2"),
				varExpr("forEachKeyGenFunction"), boolExpr(false), boolExpr(false)),
			&Return{},
		},
		itemGen.Name: {
			arkuiCmpObserve("$lambda_4", "Text"),
			arkuiCmpPop("Text"),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", varExpr("sticker")),
			&Return{},
		},
		keyGen.Name: {
			&Return{Value: propExpr("sticker", "id")},
		},
	})
	want := "  build() {\n" +
		"    ForEach(this.stickers, (sticker: any) => {\n" +
		"      Text(sticker)\n" +
		"    }, (sticker: any, index: any) => sticker.id)\n" +
		"  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing ForEach named generators build:\n%s", out)
	}
	for _, dropped := range []string{"initialRender(", "forEachUpdateFunction", "ForEach.create", "forEachItemGenFunction_2("} {
		if strings.Contains(out, dropped) {
			t.Fatalf("ForEach scaffold %q leaked:\n%s", dropped, out)
		}
	}
}

func TestArkUIMethodNameIndexScopesViewAndPreservesOrder(t *testing.T) {
	top := &abc.Method{ID: 0x102, Name: "#*#topLambda"}
	group := &abc.Method{ID: 0x101, Name: "#~@0>@1*#itemCreation"}
	names := methodNames{byPtr: map[*abc.Method]string{
		top:   "itemCreation_2",
		group: "itemCreation_2",
	}}
	view := &abc.Class{ID: 0x200, Methods: []*abc.Method{group}}
	idx := methodNameIndex(view, names)
	if idx["itemCreation_2"] != group {
		t.Fatalf("name index picked %v instead of the view's group method", idx["itemCreation_2"])
	}
	first := &abc.Method{ID: 0x101, Name: "#~@0>@1*#first"}
	second := &abc.Method{ID: 0x100, Name: "#~@0>@1*#second"}
	names2 := methodNames{byPtr: map[*abc.Method]string{
		second: "dupe",
		first:  "dupe",
	}}
	view2 := &abc.Class{ID: 0x201, Methods: []*abc.Method{first, second}}
	idx2 := methodNameIndex(view2, names2)
	if idx2["dupe"] != first {
		t.Fatalf("duplicate rendered name did not keep first view method: got %v", idx2["dupe"])
	}
	idxFallback := methodNameIndex(nil, names2)
	if idxFallback["dupe"] != second {
		t.Fatalf("unscoped duplicate did not order by method ID: got %v", idxFallback["dupe"])
	}
}

func TestArkUIBuildRecoversSuffixedInitialRender(t *testing.T) {
	initial := &abc.Method{ID: 0x91, Name: "initialRender_2"}
	col := &abc.Method{ID: 0x92, Name: "$lambda_3"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			&Return{},
		},
	})
	want := "  build() {\n    Column()\n  }\n"
	if !strings.Contains(out, want) {
		t.Fatalf("missing build from suffixed initialRender:\n%s", out)
	}
	if strings.Contains(out, "initialRender_2") {
		t.Fatalf("suffixed initialRender scaffold leaked:\n%s", out)
	}
}

func TestArkUIInitialRenderPrototypeWiringNoiseSuppressed(t *testing.T) {
	c := &abc.Class{ID: 0x300, Name: "Index"}
	initial := &abc.Method{ID: 0x301, ClassID: c.ID, Name: "initialRender_2", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 0x302, ClassID: c.ID, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{initial, main}
	wiring := &Assign{
		Target: &Prop{
			Obj:  &Prop{Obj: varExpr("Index"), Name: "prototype"},
			Name: "initialRender",
		},
		Value: varExpr("initialRender_2"),
	}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		initial: {&Return{}},
		main:    {wiring, &Return{}},
	})
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatalf("initialRender prototype wiring moduleMain was not suppressed:\n%s", StmtsToString(cache.m[main].res.Stmts))
	}

	c2 := &abc.Class{ID: 0x310, Name: "Index"}
	initial2 := &abc.Method{ID: 0x311, ClassID: c2.ID, Name: "initialRender_2", Code: &abc.Code{NumArgs: 3}}
	main2 := &abc.Method{ID: 0x312, ClassID: c2.ID, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c2.Methods = []*abc.Method{initial2, main2}
	wiring2 := &Assign{
		Target: &Prop{
			Obj:  &Prop{Obj: varExpr("Index"), Name: "prototype"},
			Name: "initialRender",
		},
		Value: varExpr("initialRender_2"),
	}
	f2, cache2 := scaffoldFixture(c2, map[*abc.Method][]Stmt{
		initial2: {&Return{}},
		main2: {wiring2,
			&ExprStmt{Value: &Call{Callee: varExpr("userWork")}},
			&Return{}},
	})
	if suppressModuleMainExtra(f2, c2, cache2) {
		t.Fatal("moduleMain with user work was suppressed")
	}
	text := StmtsToString(cache2.m[main2].res.Stmts)
	if strings.Contains(text, "prototype.initialRender") {
		t.Fatalf("compiler prototype wiring remained in moduleMain:\n%s", text)
	}
	if !strings.Contains(text, "userWork();") {
		t.Fatalf("user work was lost:\n%s", text)
	}
}
