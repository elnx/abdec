package decomp

import (
	"strings"
	"testing"
)

func TestCleanupInlinesSingleUseCall(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&Return{Value: varExpr("$t0")},
	}
	out := cleanup(stmts)
	if len(out) != 1 {
		t.Fatalf("got %d statements: %s", len(out), StmtsToString(out))
	}
	if got := StmtsToString(out); !strings.Contains(got, "return f();") {
		t.Fatalf("unexpected output:\n%s", got)
	}
}

func TestCleanupKeepsMultiUseTemp(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&ExprStmt{Value: varExpr("$t0")},
		&Return{Value: varExpr("$t0")},
	}
	out := cleanup(stmts)
	if len(out) != 3 {
		t.Fatalf("multi-use temp was removed: %s", StmtsToString(out))
	}
}

func TestCleanupKeepsObjectIdentity(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		&Assign{Target: &Prop{Obj: varExpr("$t0"), Name: "a"}, Value: intExpr(1)},
		&Assign{Target: &Prop{Obj: varExpr("$t0"), Name: "b"}, Value: intExpr(2)},
	}
	out := cleanup(stmts)
	if len(out) != 3 {
		t.Fatalf("identity temp was folded: %s", StmtsToString(out))
	}
}

func TestUnusedMaterializedLocalRemoved(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "v9", Decl: true},
		&Return{},
	}
	out := cleanup(stmts)
	if len(out) != 1 {
		t.Fatalf("unused local was not removed: %s", StmtsToString(out))
	}
}
