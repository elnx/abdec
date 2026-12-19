package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestModuleMainDecoratorsRecoveredOnClassAndFields(t *testing.T) {
	c := &abc.Class{ID: 301, Name: "Widget"}
	run := &abc.Method{ID: 302, ClassID: 301, Name: "run", Code: &abc.Code{}}
	main := &abc.Method{ID: 303, ClassID: 301, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{run, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		run: {&Return{Value: varExpr("undefined")}},
		main: {
			&ExprStmt{Value: &Call{Callee: varExpr("Trace"), Args: []Expr{
				&Prop{Obj: varExpr("Widget"), Name: "prototype"}, stringExpr("title"),
			}}},
			&ExprStmt{Value: &Call{Callee: varExpr("Param"), Args: []Expr{
				&Prop{Obj: varExpr("Widget"), Name: "prototype"}, stringExpr("ballInfo"),
			}}},
			&Let{Name: "$t1", Decl: true, Value: &Call{Callee: varExpr("ObservedV2"), Args: []Expr{varExpr("Widget")}}},
			&Assign{Target: varExpr("v0"), Value: &Ternary{Cond: varExpr("$t1"), Then: varExpr("$t1"), Else: varExpr("Widget")}},
			&Assign{Target: varExpr("Widget"), Value: varExpr("v0")},
			&Return{Value: varExpr("undefined")},
		},
	})
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("decorator wiring moduleMain was not suppressed")
	}
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	out := b.String()
	for _, want := range []string{
		"@ObservedV2\n", "@Trace\n  title: any;", "@Param\n  ballInfo: any;",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}

func TestModuleMainMonitorDecoratorRecoveredOnMethod(t *testing.T) {
	c := &abc.Class{ID: 311, Name: "Widget"}
	onChange := &abc.Method{ID: 312, ClassID: 311, Name: "onChange", Code: &abc.Code{}}
	main := &abc.Method{ID: 313, ClassID: 311, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{onChange, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		onChange: {&Return{Value: varExpr("undefined")}},
		main: {
			&Let{Name: "$t1", Decl: true, Value: &Call{Callee: varExpr("Monitor"), Args: []Expr{stringExpr("value")}}},
			&Let{Name: "$t2", Decl: true, Value: &Call{
				Callee: &Prop{Obj: varExpr("Object"), Name: "getOwnPropertyDescriptor"},
				Args: []Expr{
					&Prop{Obj: varExpr("Widget"), Name: "prototype"}, stringExpr("onChange"),
				},
			}},
			&Let{Name: "$t3", Decl: true, Value: &Prop{Obj: varExpr("Widget"), Name: "prototype"}},
			&Let{Name: "$t4", Decl: true, Value: &Call{Callee: varExpr("$t1"), Args: []Expr{
				&Prop{Obj: varExpr("Widget"), Name: "prototype"}, stringExpr("onChange"), varExpr("$t2"),
			}}},
			&Assign{Target: varExpr("v1"), Value: &Ternary{
				Cond: &Un{Op: "!", X: varExpr("$t4")}, Then: varExpr("$t2"), Else: varExpr("$t4"),
			}},
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("Object"), Name: "defineProperty"},
				Args:   []Expr{varExpr("$t3"), stringExpr("onChange"), varExpr("v1")},
			}},
			&Return{Value: varExpr("undefined")},
		},
	})
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("monitor wiring moduleMain was not suppressed")
	}
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	if out := b.String(); !strings.Contains(out, `@Monitor("value")`+"\n  onChange(") {
		t.Fatalf("monitor method decorator missing:\n%s", out)
	}
}

func TestModuleMainNamespaceHelperCallWiring(t *testing.T) {
	ctx := &moduleMainContext{decls: map[string]bool{"Widget": true, "AuthStatus": true}}
	stmts := []Stmt{
		&Let{Name: "v1", Decl: true},
		&Assign{Target: varExpr("v1"), Value: varExpr("AuthStatus")},
		&If{Cond: &Un{Op: "!", X: varExpr("AuthStatus")}, Then: []Stmt{
			&Let{Name: "$t1", Decl: true, Value: &ObjectLit{}},
			&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "AuthStatus"}, Value: &ObjectLit{}},
			&Assign{Target: varExpr("v1"), Value: varExpr("$t1")},
		}},
		&ExprStmt{Value: &Call{Callee: varExpr("$_13"), Args: []Expr{varExpr("v1")}}},
	}
	if next, _, ok := ctx.matchedNamespaceWiring(stmts, 0); !ok || next != len(stmts) {
		t.Fatalf("namespace helper wiring not recognized: next=%d ok=%v", next, ok)
	}
}

func TestStaticInitializerGeneralExpressionRecovery(t *testing.T) {
	c := &abc.Class{ID: 321, Name: "Widget"}
	si := &abc.Method{ID: 322, ClassID: 321, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 323, ClassID: 321, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{si, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		si: {
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "cache"}, Value: &New{Callee: &Prop{Obj: varExpr("lib"), Name: "Cache"}}},
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "mask"}, Value: &Const{Text: "0x100n"}},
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
		t.Fatal("general static field initializers were not recovered")
	}
	var b strings.Builder
	renderClassFields(&b, f, c, cache, classMethodNames(c))
	out := b.String()
	for _, want := range []string{"static cache: any = new lib.Cache();", "static mask: number = 0x100n;"} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}
