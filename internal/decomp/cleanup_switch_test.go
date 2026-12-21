package decomp

import (
	"strings"
	"testing"
)

func TestDeadStoreSwitchDefaultRemovesDeadPostUseStores(t *testing.T) {
	stmts := []Stmt{
		&While{
			Cond: &Bin{Op: "<", L: propExpr("arg0", "pos"), R: varExpr("v0")},
			Body: []Stmt{
				&Let{Name: "$t2", Decl: true, Value: &New{Callee: varExpr("Msg")}},
				&Let{Name: "$t3", Decl: true, Value: &Call{Callee: propExpr("arg0", "uint32")}},
				&Assign{Target: varExpr("v10"), Value: &Bin{Op: ">>", L: varExpr("$t3"), R: intExpr(3)}},
				&Assign{Target: varExpr("v9"), Value: varExpr("$t3")},
				&Switch{
					Discriminant: varExpr("v10"),
					Cases: []SwitchCase{
						{Value: intExpr(1), Body: []Stmt{
							&Assign{Target: propExpr("$t2", "x"), Value: &Call{Callee: propExpr("arg0", "string")}},
							&Continue{},
						}},
						{Value: nil, Body: []Stmt{
							&ExprStmt{Value: &Call{Callee: propExpr("arg0", "skipType"), Args: []Expr{
								&Bin{Op: "&", L: varExpr("v9"), R: intExpr(7)},
							}}},
							&Assign{Target: varExpr("v9"), Value: &Bin{Op: "&", L: varExpr("v9"), R: intExpr(7)}},
							&Assign{Target: varExpr("v10"), Value: propExpr("arg0", "skipType")},
							&Continue{},
						}},
					},
				},
			},
		},
		&Return{Value: varExpr("$t2")},
	}
	known := map[string]bool{"v9": true, "v10": true}
	got := StmtsToString(dropDeadLocalStores(stmts, known))
	if strings.Contains(got, "v9 = v9 & 7;") {
		t.Fatalf("dead post-use store survived:\n%s", got)
	}
	if strings.Contains(got, "v10 = arg0.skipType;") {
		t.Fatalf("dead callee store survived:\n%s", got)
	}
	if !strings.Contains(got, "arg0.skipType(v9 & 7);") {
		t.Fatalf("live call was removed:\n%s", got)
	}
	if !strings.Contains(got, "arg0.skipType;") {
		t.Fatalf("effectful property evaluation was lost:\n%s", got)
	}
}

func TestDeadStoreSwitchFallthroughKeepsLiveStore(t *testing.T) {
	stmts := []Stmt{
		&Switch{
			Discriminant: varExpr("sel"),
			Cases: []SwitchCase{
				{Value: intExpr(1), Body: []Stmt{
					&Assign{Target: varExpr("v"), Value: intExpr(2)},
				}},
				{Value: intExpr(2), Body: []Stmt{
					&Return{Value: varExpr("v")},
				}},
			},
		},
	}
	known := map[string]bool{"v": true}
	got := StmtsToString(dropDeadLocalStores(stmts, known))
	if !strings.Contains(got, "v = 2;") {
		t.Fatalf("fallthrough-visible store was removed:\n%s", got)
	}
}

func TestDeadStoreSwitchBreakTargetsAfterSwitch(t *testing.T) {
	stmts := []Stmt{
		&Switch{
			Discriminant: varExpr("sel"),
			Cases: []SwitchCase{
				{Value: intExpr(1), Body: []Stmt{
					&Assign{Target: varExpr("v"), Value: intExpr(2)},
					&Break{},
				}},
				{Value: nil, Body: []Stmt{
					&Assign{Target: varExpr("v"), Value: intExpr(3)},
					&Break{},
				}},
			},
		},
		&Return{Value: varExpr("v")},
	}
	known := map[string]bool{"v": true}
	got := StmtsToString(dropDeadLocalStores(stmts, known))
	if !strings.Contains(got, "v = 2;") || !strings.Contains(got, "v = 3;") {
		t.Fatalf("break-target-visible store was removed:\n%s", got)
	}
}

func TestDeadStoreSwitchDeadStoreIsRemoved(t *testing.T) {
	stmts := []Stmt{
		&Switch{
			Discriminant: varExpr("sel"),
			Cases: []SwitchCase{
				{Value: intExpr(1), Body: []Stmt{
					&Assign{Target: varExpr("v"), Value: intExpr(2)},
					&Break{},
				}},
				{Value: nil, Body: []Stmt{
					&Return{Value: intExpr(3)},
				}},
			},
		},
		&Return{Value: intExpr(0)},
	}
	known := map[string]bool{"v": true}
	got := StmtsToString(dropDeadLocalStores(stmts, known))
	if strings.Contains(got, "v = 2;") {
		t.Fatalf("dead switch store survived:\n%s", got)
	}
}
