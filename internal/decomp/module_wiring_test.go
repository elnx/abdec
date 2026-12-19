package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestNamespaceWiringMatcher(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "v1", Type: "any", Decl: true},
		&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "WePageTransition"}, Value: undefinedExpr()},
		&If{
			Cond: varExpr("WePageTransition"),
			Then: []Stmt{&Assign{Target: varExpr("v1"), Value: varExpr("WePageTransition")}},
			Else: []Stmt{
				&Let{Name: "$t1", Decl: true, Value: &ObjectLit{}},
				&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "WePageTransition"}, Value: varExpr("$t1")},
				&Assign{Target: varExpr("v1"), Value: varExpr("$t1")},
			},
		},
		&ExprStmt{Value: &Call{Callee: varExpr("WePageTransition"), Args: []Expr{varExpr("v1")}}},
	}
	ctx := &moduleMainContext{decls: map[string]bool{"WePageTransition": true}}
	next, vars, ok := ctx.matchedNamespaceWiring(stmts, 0)
	if !ok || next != len(stmts) || len(vars) != 1 || vars[0] != "v1" {
		t.Fatalf("namespace wiring match = (%d, %v, %v), want (%d, [v1], true)", next, vars, ok, len(stmts))
	}
	// An unknown declaration name must stay fail-closed.
	ctx.decls = map[string]bool{}
	if _, _, ok := ctx.matchedNamespaceWiring(stmts, 0); ok {
		t.Fatal("namespace wiring with unknown declaration was accepted")
	}
}

func TestModuleMainNamespaceWiringSuppressed(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "v1", Type: "any", Decl: true},
		&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "WePageTransition"}, Value: undefinedExpr()},
		&If{
			Cond: varExpr("WePageTransition"),
			Then: []Stmt{&Assign{Target: varExpr("v1"), Value: varExpr("WePageTransition")}},
			Else: []Stmt{
				&Let{Name: "$t1", Decl: true, Value: &ObjectLit{}},
				&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "WePageTransition"}, Value: varExpr("$t1")},
				&Assign{Target: varExpr("v1"), Value: varExpr("$t1")},
			},
		},
		&ExprStmt{Value: &Call{Callee: varExpr("WePageTransition"), Args: []Expr{varExpr("v1")}}},
		&Return{Value: nil},
	}
	newFixture := func(mainStmts []Stmt) (*abc.File, *abc.Class, *methodCache) {
		c := &abc.Class{
			ID: 0x300, Name: "mod",
			Descriptor: "L&entry/src/main/ets/util/mod&;",
			Methods: []*abc.Method{
				{ID: 0x301, ClassID: 0x300, Name: "#*#WePageTransition", Code: &abc.Code{NumArgs: 4}},
				{ID: 0x302, ClassID: 0x300, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}},
			},
		}
		f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
			c.Methods[0]: {&Return{Value: varExpr("undefined")}},
			c.Methods[1]: mainStmts,
		})
		return f, c, cache
	}
	f, c, cache := newFixture(stmts)
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatalf("namespace wiring moduleMain was not suppressed:\n%s", renderStmtList(cache.m[c.Methods[1]].res.Stmts))
	}
	// A genuine side effect after the wiring keeps moduleMain.
	mixed := append(append([]Stmt(nil), stmts[:len(stmts)-1]...),
		&ExprStmt{Value: &Call{Callee: varExpr("userWork")}},
		&Return{Value: nil},
	)
	f2, c2, cache2 := newFixture(mixed)
	if suppressModuleMainExtra(f2, c2, cache2) {
		t.Fatal("moduleMain with user work was suppressed")
	}
	if text := renderStmtList(cache2.m[c2.Methods[1]].res.Stmts); !strings.Contains(text, "userWork();") {
		t.Fatalf("user work was lost:\n%s", text)
	}
}
