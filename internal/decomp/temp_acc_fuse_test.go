package decomp

import (
	"strings"
	"testing"
)

func TestFuseBoolAccDiamondCondition(t *testing.T) {
	other := &Call{Callee: propExpr("a0", "hasProperty"), Args: []Expr{intExpr(0)}}
	stmts := []Stmt{
		&Let{Name: "$acc1"},
		&If{
			Cond: &Bin{Op: "instanceof", L: varExpr("a0"), R: propExpr("C", "T")},
			Then: []Stmt{&Assign{Target: varExpr("$acc1"), Value: boolExpr(false)}},
			Else: []Stmt{&Assign{Target: varExpr("$acc1"), Value: boolExpr(true)}},
		},
		&If{
			Cond: &Bin{Op: "||", L: &Un{Op: "!!", X: varExpr("$acc1")}, R: other},
			Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("f")}}},
		},
	}
	out := deadValueReduce(fuseBoolAccDiamonds(stmts, ""))
	got := StmtsToString(out)
	if strings.Contains(got, "$acc1") {
		t.Fatalf("accumulator was not fused:\n%s", got)
	}
	if !strings.Contains(got, "if (!(a0 instanceof C.T) || a0.hasProperty(0)) {") {
		t.Fatalf("fused condition mismatch:\n%s", got)
	}
}

func TestFuseBoolAccDiamondRequiresSingleLeadingUse(t *testing.T) {
	other := &Call{Callee: propExpr("a0", "hasProperty"), Args: []Expr{intExpr(0)}}
	diamond := &If{
		Cond: &Bin{Op: "instanceof", L: varExpr("a0"), R: propExpr("C", "T")},
		Then: []Stmt{&Assign{Target: varExpr("$acc1"), Value: boolExpr(false)}},
		Else: []Stmt{&Assign{Target: varExpr("$acc1"), Value: boolExpr(true)}},
	}
	t.Run("extra read keeps diamond", func(t *testing.T) {
		stmts := []Stmt{
			diamond,
			&If{Cond: &Bin{Op: "||", L: varExpr("$acc1"), R: other}, Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("f")}}}},
			&ExprStmt{Value: &Call{Callee: varExpr("g"), Args: []Expr{varExpr("$acc1")}}},
		}
		got := StmtsToString(fuseBoolAccDiamonds(stmts, ""))
		if !strings.Contains(got, "$acc1 = false;") {
			t.Fatalf("diamond was removed despite extra read:\n%s", got)
		}
	})
	t.Run("non-leading read keeps diamond", func(t *testing.T) {
		stmts := []Stmt{
			diamond,
			&If{Cond: &Bin{Op: "||", L: other, R: varExpr("$acc1")}, Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("f")}}}},
		}
		got := StmtsToString(fuseBoolAccDiamonds(stmts, ""))
		if !strings.Contains(got, "$acc1 = false;") {
			t.Fatalf("diamond was removed despite reordered condition:\n%s", got)
		}
	})
}
