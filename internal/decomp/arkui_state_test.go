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
	m := &abc.Method{
		ID:      b.nextID,
		ClassID: b.c.ID,
		Name:    name,
		Code:    &abc.Code{NumArgs: uint32(args)},
	}
	b.nextID++
	b.methods = append(b.methods, m)
	b.bodies[m] = body
	return m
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
