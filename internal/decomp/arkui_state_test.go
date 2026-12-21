package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

type stateTestBuilder struct {
	nextID  uint32
	c       *abc.Class
	methods []*abc.Method
	bodies  map[*abc.Method][]Stmt
}

func newStateTestBuilder(id uint32, name string) *stateTestBuilder {
	return &stateTestBuilder{
		nextID: id + 1,
		c:      &abc.Class{ID: id, Name: name},
		bodies: map[*abc.Method][]Stmt{},
	}
}

func (b *stateTestBuilder) add(name string, args int, body ...Stmt) *abc.Method {
	return b.addFlags(name, args, 0, body...)
}

func (b *stateTestBuilder) addFlags(name string, args int, flags uint32, body ...Stmt) *abc.Method {
	m := &abc.Method{
		ID:          b.nextID,
		ClassID:     b.c.ID,
		Name:        name,
		AccessFlags: flags,
		Code:        &abc.Code{NumArgs: uint32(args)},
	}
	b.nextID++
	b.methods = append(b.methods, m)
	b.bodies[m] = body
	return m
}

func (b *stateTestBuilder) addField(name string) {
	b.c.Fields = append(b.c.Fields, &abc.Field{Name: name, TypeText: "any"})
}

func (b *stateTestBuilder) render(t *testing.T) string {
	t.Helper()
	b.c.Methods = b.methods
	return renderScaffoldClass(b.c, b.bodies)
}

func stateCallStmt(obj Expr, method string, args ...Expr) Stmt {
	return &ExprStmt{Value: &Call{Callee: &Prop{Obj: obj, Name: method}, Args: args}}
}

func stateBackingCall(backing, method string, args ...Expr) Stmt {
	return stateCallStmt(propExpr("this", backing), method, args...)
}

func stateGetter(backing string) []Stmt {
	return []Stmt{&Return{Value: &Call{
		Callee: &Prop{Obj: propExpr("this", backing), Name: "get"},
	}}}
}

func stateSetter(backing string) []Stmt {
	return []Stmt{
		stateBackingCall(backing, "set", varExpr("arg0")),
		&Return{},
	}
}

func stateSubscriberDeleteStmt() Stmt {
	return &ExprStmt{Value: &Call{
		Callee: &Prop{
			Obj: &Call{
				Callee: &Prop{Obj: varExpr("SubscriberManager"), Name: "Get"},
			},
			Name: "delete",
		},
		Args: []Expr{&Call{Callee: &Prop{Obj: varExpr("this"), Name: "id__"}}},
	}}
}

func TestArkUIStateRecoversStateFieldsAndReconcilesBacking(t *testing.T) {
	b := newStateTestBuilder(0x300, "StatePage")
	b.add("#~@0=#StatePage", 3,
		&Assign{Target: propExpr("this", "__status"), Value: &New{
			Callee: varExpr("ObservedPropertySimplePU"),
			Args:   []Expr{stringExpr("IDLE"), varExpr("this"), stringExpr("status")},
		}},
		&Assign{Target: propExpr("this", "__items"), Value: &New{
			Callee: varExpr("ObservedPropertyObjectPU"),
			Args:   []Expr{&ArrayLit{}, varExpr("this"), stringExpr("items")},
		}},
		stateCallStmt(varExpr("this"), "setInitiallyProvidedValue", varExpr("arg1")),
		stateCallStmt(varExpr("this"), "finalizeConstruction"),
		&Return{Value: varExpr("this")},
	)
	b.add("status", 0, stateGetter("__status")...)
	b.add("status_1", 0, stateSetter("__status")...)
	b.add("items", 0, stateGetter("__items")...)
	b.add("items_1", 0, stateSetter("__items")...)
	b.add("refresh", 0,
		stateBackingCall("__status", "set", stringExpr("LOADED")),
		&Return{Value: &Call{Callee: &Prop{Obj: propExpr("this", "__status"), Name: "get"}}},
	)
	b.add("updateStateVars", 0,
		stateBackingCall("__status", "reset", propExpr("arg0", "status")),
		&Return{},
	)
	b.add("aboutToBeDeleted", 0,
		stateBackingCall("__status", "aboutToBeDeleted"),
		stateBackingCall("__items", "aboutToBeDeleted"),
		stateSubscriberDeleteStmt(),
		stateCallStmt(varExpr("this"), "aboutToBeDeletedInternal"),
		&Return{},
	)
	b.add("purgeVariableDependenciesOnElmtId", 0,
		stateBackingCall("__status", "purgeDependencyOnElmtId", varExpr("arg0")),
		stateBackingCall("__items", "purgeDependencyOnElmtId", varExpr("arg0")),
		&Return{},
	)
	b.add("setInitiallyProvidedValue", 0,
		&If{
			Cond: &Bin{Op: "!==", L: propExpr("arg0", "status"), R: varExpr("undefined")},
			Then: []Stmt{&Assign{Target: propExpr("this", "status"), Value: propExpr("arg0", "status")}},
		},
		&If{
			Cond: &Bin{Op: "===", L: propExpr("arg0", "items"), R: varExpr("undefined")},
			Then: []Stmt{stateBackingCall("__items", "set", &ArrayLit{})},
		},
		&Return{},
	)
	out := b.render(t)
	for _, want := range []string{
		"  @State\n  status: string = \"IDLE\";\n",
		"  @State\n  items: any[] = [];\n",
		"    this.status = \"LOADED\";\n",
		"    return this.status;\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	for _, bad := range []string{
		"constructor(", "__status", "__items", "ObservedProperty",
		"status_1(", "items_1(", "updateStateVars(",
		"aboutToBeDeleted(", "purgeVariableDependenciesOnElmtId(",
		"setInitiallyProvidedValue(",
	} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in:\n%s", bad, out)
		}
	}
}

func TestArkUIStateMapsPropAndLinkDecorators(t *testing.T) {
	b := newStateTestBuilder(0x320, "ChildView")
	b.add("#~@0=#ChildView", 3,
		&Assign{Target: propExpr("this", "__label"), Value: &New{
			Callee: varExpr("SynchedPropertySimpleOneWayPU"),
			Args:   []Expr{stringExpr("parent"), varExpr("this"), stringExpr("label")},
		}},
		&Assign{Target: propExpr("this", "__model"), Value: &New{
			Callee: varExpr("SynchedPropertyObjectTwoWayPU"),
			Args:   []Expr{&New{Callee: varExpr("Model")}, varExpr("this"), stringExpr("model")},
		}},
		stateCallStmt(varExpr("this"), "finalizeConstruction"),
		&Return{Value: varExpr("this")},
	)
	b.add("label", 0, stateGetter("__label")...)
	b.add("label_1", 0, stateSetter("__label")...)
	b.add("model", 0, stateGetter("__model")...)
	b.add("model_1", 0, stateSetter("__model")...)
	out := b.render(t)
	for _, want := range []string{
		"  @Prop\n  label: string;\n",
		"  @Link\n  model: Model;\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	for _, bad := range []string{"@State", "__label", "__model", "= \"parent\"", "SynchedProperty", "label_1(", "model_1("} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in:\n%s", bad, out)
		}
	}
}

func TestArkUIStateUsesAccessorNameForMangledBacking(t *testing.T) {
	b := newStateTestBuilder(0x340, "MangledView")
	b.add("#~@0=#MangledView", 3,
		&Assign{Target: propExpr("this", "v9283"), Value: &New{
			Callee: varExpr("SynchedPropertySimpleOneWayPU"),
			Args:   []Expr{&New{Callee: varExpr("Foo")}, varExpr("this"), stringExpr("customAccText")},
		}},
		stateCallStmt(varExpr("this"), "finalizeConstruction"),
		&Return{Value: varExpr("this")},
	)
	b.add("u9283", 0, stateGetter("v9283")...)
	b.add("u9283_1", 0, stateSetter("v9283")...)
	b.add("apply", 0,
		stateBackingCall("v9283", "set", &New{Callee: varExpr("Foo")}),
		&Return{},
	)
	out := b.render(t)
	if !strings.Contains(out, "  @Prop\n  u9283: Foo;\n") {
		t.Fatalf("accessor-named source field missing:\n%s", out)
	}
	if !strings.Contains(out, "    this.u9283 = new Foo();\n") {
		t.Fatalf("backing write was not rewritten:\n%s", out)
	}
	for _, bad := range []string{"v9283", "customAccText", "u9283_1("} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in:\n%s", bad, out)
		}
	}
}

func TestArkUIStateNoFalsePositivesForOrdinaryFieldsAndUnknownTypes(t *testing.T) {
	b := newStateTestBuilder(0x360, "PlainWidget")
	b.add("#~@0=#PlainWidget", 3,
		&Assign{Target: propExpr("this", "count"), Value: intExpr(5)},
		&Assign{Target: propExpr("this", "__custom"), Value: &New{
			Callee: varExpr("CustomWrapper"),
			Args:   []Expr{stringExpr("raw"), varExpr("this"), stringExpr("custom")},
		}},
		&Return{Value: varExpr("this")},
	)
	b.add("setCount", 0,
		&Assign{Target: propExpr("this", "count"), Value: intExpr(10)},
		&Return{},
	)
	b.add("updateStateVars", 0,
		stateCallStmt(varExpr("log"), "call"),
		&Return{},
	)
	out := b.render(t)
	for _, bad := range []string{"@State", "@Prop", "@Link", "@Provide", "@Consume"} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected decorator %q in:\n%s", bad, out)
		}
	}
	for _, want := range []string{
		"count: number;",
		"this.count = 5;",
		"this.count = 10;",
		"updateStateVars(",
		"log.call();",
		"CustomWrapper",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}

func TestArkUIStateUnreconciledBindingKeepsUserLogic(t *testing.T) {
	b := newStateTestBuilder(0x380, "MixedView")
	b.add("#~@0=#MixedView", 3,
		&Assign{Target: propExpr("this", "__status"), Value: &New{
			Callee: varExpr("ObservedPropertySimplePU"),
			Args:   []Expr{stringExpr("IDLE"), varExpr("this"), stringExpr("status")},
		}},
		&Return{Value: varExpr("this")},
	)
	b.add("status", 0, stateGetter("__status")...)
	b.add("status_1", 0, stateSetter("__status")...)
	b.add("cleanup", 0,
		stateBackingCall("__status", "aboutToBeDeleted"),
		stateCallStmt(varExpr("log"), "call"),
		&Return{},
	)
	b.add("aboutToBeDeleted", 0,
		stateBackingCall("__status", "aboutToBeDeleted"),
		stateCallStmt(varExpr("log"), "call"),
		&Return{},
	)
	out := b.render(t)
	for _, want := range []string{"cleanup(", "aboutToBeDeleted(", "log.call();", "this.__status.aboutToBeDeleted();"} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing preserved user logic %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "  @State\n") {
		t.Fatalf("unreconciled state binding was decorated:\n%s", out)
	}
}

func stateNewFactory(runtime string, args ...Expr) Expr {
	return &New{Callee: varExpr(runtime), Args: args}
}

func stateAddProvidedStmt(key string, backing Expr) Stmt {
	return stateCallStmt(varExpr("this"), "addProvidedVar", stringExpr(key), backing, boolExpr(false))
}

func TestArkUIStateRecoversExistingFieldsProvidedAndAccessors(t *testing.T) {
	b := newStateTestBuilder(0x3c0, "LoginPage")
	b.addField("region")
	b.addField("phoneNumber")
	b.addField("itemController")
	b.addFlags("#~@0=#LoginPage", 3, 0,
		&Assign{Target: propExpr("this", "__region"), Value: stateNewFactory("ObservedPropertySimplePU",
			stringExpr("zhongguo"), varExpr("this"), stringExpr("region"))},
		&Assign{Target: propExpr("this", "__phoneNumber"), Value: stateNewFactory("ObservedPropertySimplePU",
			stringExpr(""), varExpr("this"), stringExpr("phoneNumber"))},
		&Assign{Target: propExpr("this", "__itemController"), Value: stateNewFactory("ObservedPropertyObjectPU",
			stateNewFactory("r4231"), varExpr("this"), stringExpr("itemController"))},
		stateAddProvidedStmt("itemController", propExpr("this", "__itemController")),
		&Return{Value: varExpr("this")},
	)
	b.add("region", 0, stateGetter("__region")...)
	b.add("region_1", 0, stateSetter("__region")...)
	b.add("phoneNumber", 0, stateGetter("__phoneNumber")...)
	b.add("phoneNumber_1", 0, stateSetter("__phoneNumber")...)
	b.add("itemController", 0, stateGetter("__itemController")...)
	b.add("itemController_1", 0, stateSetter("__itemController")...)
	b.add("readState", 0,
		&Return{Value: &Prop{Obj: varExpr("this"), Name: "__region"}},
	)
	b.add("updateState", 0,
		stateBackingCall("__phoneNumber", "set", stringExpr("123")),
		&Return{},
	)
	out := b.render(t)
	for _, want := range []string{
		"  @State\n  region: string = \"zhongguo\";\n",
		"  @State\n  phoneNumber: string = \"\";\n",
		"  @Provide\n  itemController: r4231 = new r4231();\n",
		"    return this.region;\n",
		"    this.phoneNumber = \"123\";\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	for _, bad := range []string{
		"__region", "__phoneNumber", "__itemController",
		"ObservedProperty", "addProvidedVar", "region_1(", "phoneNumber_1(", "itemController_1(",
	} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in:\n%s", bad, out)
		}
	}
}

func TestArkUIStateIgnoresConstructorFlagOnAccessors(t *testing.T) {
	b := newStateTestBuilder(0x3d0, "FlaggedGetSet")
	b.addFlags("#~@0=#FlaggedGetSet", 3, 0,
		&Assign{Target: propExpr("this", "__info"), Value: stateNewFactory("ObservedPropertySimplePU",
			stringExpr(""), varExpr("this"), stringExpr("info"))},
		&Return{Value: varExpr("this")},
	)
	b.addFlags("info", 0, 0x10000, stateGetter("__info")...)
	b.addFlags("info_2", 1, 0x10000, stateSetter("__info")...)
	out := b.render(t)
	if !strings.Contains(out, "  @State\n  info: string = \"\";\n") {
		t.Fatalf("state field missing:\n%s", out)
	}
	for _, bad := range []string{"__info", "constructor() {\n    return this.__info.get();", "info_2("} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in:\n%s", bad, out)
		}
	}
}

func TestArkUIStateRecoversConsumeObjectLinkAndReceiverAlias(t *testing.T) {
	b := newStateTestBuilder(0x3e0, "MixedPage")
	b.addFlags("#~@0=#MixedPage", 3, 0,
		&Assign{Target: propExpr("this", "__markdownUnion"), Value: &Call{
			Callee: &Prop{Obj: varExpr("this"), Name: "initializeConsume"},
			Args:   []Expr{stringExpr("markdownUnion"), stringExpr("markdownUnion")},
		}},
		&Assign{Target: propExpr("this", "__state"), Value: stateNewFactory("SynchedPropertyNesedObjectPU",
			propExpr("arg1", "state"), varExpr("this"), stringExpr("state"))},
		&Let{Name: "$capture_a2_e0s1"},
		&Assign{Target: varExpr("$capture_a2_e0s1"), Value: varExpr("this")},
		&Assign{Target: propExpr("$capture_a2_e0s1", "__tips"), Value: stateNewFactory("ObservedPropertySimplePU",
			stringExpr(""), varExpr("$capture_a2_e0s1"), stringExpr("tips"))},
		&Return{Value: varExpr("this")},
	)
	b.add("markdownUnion", 0, stateGetter("__markdownUnion")...)
	b.add("markdownUnion_1", 0, stateSetter("__markdownUnion")...)
	b.add("state", 0, stateGetter("__state")...)
	b.add("state_1", 0, stateSetter("__state")...)
	b.add("tips", 0, stateGetter("__tips")...)
	b.add("tips_1", 0, stateSetter("__tips")...)
	out := b.render(t)
	for _, want := range []string{
		"  @Consume\n  markdownUnion: any;\n",
		"  @ObjectLink\n  state: any;\n",
		"  @State\n  tips: string = \"\";\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	for _, bad := range []string{"__markdownUnion", "__state", "__tips", "initializeConsume", "SynchedPropertyNesedObjectPU", "markdownUnion_1("} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in:\n%s", bad, out)
		}
	}
}

func TestArkUIStateRewritesRecoveredBuildTreeReferences(t *testing.T) {
	viewPU := &abc.Class{ID: 0x3f0, Name: "ViewPU"}
	const classID = 0x3f1
	c := &abc.Class{
		ID:      classID,
		Name:    "Page",
		SuperID: viewPU.ID,
		Fields:  []*abc.Field{{Name: "region"}, {Name: "phoneNumber"}},
	}
	bodies := map[*abc.Method][]Stmt{}
	nextID := uint32(0x3f2)
	add := func(name string, body ...Stmt) *abc.Method {
		m := &abc.Method{ID: nextID, ClassID: classID, Name: name, Code: &abc.Code{}}
		nextID++
		c.Methods = append(c.Methods, m)
		bodies[m] = body
		return m
	}
	add("#~@0=#Page",
		&Assign{Target: propExpr("this", "__region"), Value: stateNewFactory("ObservedPropertySimplePU",
			stringExpr("CN"), varExpr("this"), stringExpr("region"))},
		&Assign{Target: propExpr("this", "__phoneNumber"), Value: stateNewFactory("ObservedPropertySimplePU",
			stringExpr(""), varExpr("this"), stringExpr("phoneNumber"))},
		&Return{Value: varExpr("this")},
	)
	add("region", stateGetter("__region")...)
	add("region_1", stateSetter("__region")...)
	add("phoneNumber", stateGetter("__phoneNumber")...)
	add("phoneNumber_1", stateSetter("__phoneNumber")...)
	initial := add("initialRender",
		&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("this"), Name: "observeComponentCreation2"},
			Args:   []Expr{varExpr("$lambda_3"), &ObjectLit{Fields: []ObjectField{{Key: "name", Value: stringExpr("Child")}}}},
		}},
		arkuiCmpPop("Child"),
		&Return{},
	)
	initial.ClassID = classID
	add("$lambda_3",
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
						{Key: "region", Value: &Prop{Obj: varExpr("this"), Name: "__region"}},
						{Key: "phoneNumber", Value: &Prop{Obj: varExpr("this"), Name: "__phoneNumber"}},
						{Key: "onTap", Value: &Arrow{Body: []Stmt{
							stateBackingCall("__region", "set", stringExpr("US")),
						}}},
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
	)
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{viewPU, c},
		ClassByID: map[uint32]*abc.Class{viewPU.ID: viewPU, c.ID: c},
	}
	cache := newMethodCache()
	for m, body := range bodies {
		cache.m[m] = &methodEntry{res: &Result{Stmts: body}}
	}
	var out strings.Builder
	renderClass(&out, f, c, map[string]int{}, cache, &groupBuild{})
	got := out.String()
	for _, want := range []string{
		"  @State\n  region: string = \"CN\";\n",
		"  @State\n  phoneNumber: string = \"\";\n",
		"Child({ region: this.region, phoneNumber: this.phoneNumber",
		"this.region = \"US\";",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	for _, bad := range []string{"__region", "__phoneNumber", "initialRender", "region_1("} {
		if strings.Contains(got, bad) {
			t.Fatalf("unexpected %q in:\n%s", bad, got)
		}
	}
}

func TestArkUIStateRecoversStorageDecoratorsAndRecycleLifecycle(t *testing.T) {
	b := newStateTestBuilder(0x400, "StoragePage")
	b.addFlags("#~@0=#StoragePage", 3, 0,
		&Assign{Target: propExpr("this", "__count"), Value: &Call{
			Callee: &Prop{Obj: varExpr("this"), Name: "createStorageProp"},
			Args:   []Expr{stringExpr("propA"), intExpr(0), stringExpr("count")},
		}},
		&Assign{Target: propExpr("this", "__name"), Value: &Call{
			Callee: &Prop{Obj: varExpr("this"), Name: "createLocalStorageLink"},
			Args:   []Expr{varExpr("KEY_NAME"), stringExpr(""), stringExpr("name")},
		}},
		&Return{Value: varExpr("this")},
	)
	b.add("count", 0, stateGetter("__count")...)
	b.add("count_1", 0, stateSetter("__count")...)
	b.add("name", 0, stateGetter("__name")...)
	b.add("name_1", 0, stateSetter("__name")...)
	b.add("updateRecycleElmtId", 4,
		stateBackingCall("__count", "updateElmtId", varExpr("arg0"), varExpr("arg1")),
		stateBackingCall("__name", "updateElmtId", varExpr("arg0"), varExpr("arg1")),
		&Return{},
	)
	out := b.render(t)
	for _, want := range []string{
		"  @StorageProp(\"propA\")\n  count: number = 0;\n",
		"  @LocalStorageLink(KEY_NAME)\n  name: string = \"\";\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	for _, bad := range []string{
		"__count", "__name", "createStorageProp", "createLocalStorageLink",
		"count_1(", "name_1(", "updateRecycleElmtId(",
	} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in:\n%s", bad, out)
		}
	}
}

func TestArkUIStateRejectsBackingObjectMemberAccess(t *testing.T) {
	b := newStateTestBuilder(0x410, "UnsafePage")
	b.addFlags("#~@0=#UnsafePage", 3, 0,
		&Assign{Target: propExpr("this", "__status"), Value: stateNewFactory("ObservedPropertySimplePU",
			stringExpr(""), varExpr("this"), stringExpr("status"))},
		&Return{Value: varExpr("this")},
	)
	b.add("status", 0, stateGetter("__status")...)
	b.add("status_1", 0, stateSetter("__status")...)
	b.add("inspectBacking", 0,
		&Return{Value: &Prop{Obj: propExpr("this", "__status"), Name: "value"}},
	)
	out := b.render(t)
	if strings.Contains(out, "@State") {
		t.Fatalf("unsafe backing member access was reconciled:\n%s", out)
	}
	for _, want := range []string{"this.__status.value", "status_1("} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing fail-closed output %q in:\n%s", want, out)
		}
	}
}

func TestArkUIStateSkipsPureStatelessLifecycleMethods(t *testing.T) {
	viewPU := &abc.Class{ID: 0x3a0, Name: "ViewPU"}
	const classID = 0x3a1
	c := &abc.Class{ID: classID, Name: "EmptyView", SuperID: viewPU.ID}
	bodies := map[*abc.Method][]Stmt{}
	nextID := uint32(0x3a2)
	add := func(name string, body ...Stmt) *abc.Method {
		m := &abc.Method{ID: nextID, ClassID: classID, Name: name, Code: &abc.Code{}}
		nextID++
		c.Methods = append(c.Methods, m)
		bodies[m] = body
		return m
	}
	add("build", &Return{})
	add("updateStateVars", &Return{})
	add("purgeVariableDependenciesOnElmtId", &Return{})
	add("aboutToBeDeleted",
		stateSubscriberDeleteStmt(),
		stateCallStmt(varExpr("this"), "aboutToBeDeletedInternal"),
		&Return{},
	)
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{viewPU, c},
		ClassByID: map[uint32]*abc.Class{viewPU.ID: viewPU, c.ID: c},
	}
	cache := newMethodCache()
	for m, body := range bodies {
		cache.m[m] = &methodEntry{res: &Result{Stmts: body}}
	}
	var out strings.Builder
	renderClass(&out, f, c, map[string]int{}, cache, &groupBuild{})
	got := out.String()
	for _, bad := range []string{"updateStateVars(", "purgeVariableDependenciesOnElmtId(", "aboutToBeDeleted("} {
		if strings.Contains(got, bad) {
			t.Fatalf("pure compiler lifecycle method %q was kept:\n%s", bad, got)
		}
	}
	if !strings.Contains(got, "build(") {
		t.Fatalf("user-visible build method was dropped:\n%s", got)
	}
}
