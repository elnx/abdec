package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func openShortExprMethod(t *testing.T, name string) (*abc.File, *abc.Method) {
	t.Helper()
	data, err := os.ReadFile("../../testdata/short_circuit.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name == name {
				return f, m
			}
		}
	}
	t.Fatalf("method %s not found", name)
	return nil, nil
}

func TestRecoverShortCircuitFixture(t *testing.T) {
	cases := []struct {
		name string
		op   string
		call bool
		ret  bool
	}{
		{"#*#andRet", "&&", false, true},
		{"#*#orRet", "||", false, true},
		{"#*#andAssign", "&&", false, false},
		{"#*#orAssign", "||", false, false},
		{"#*#andCall", "&&", true, true},
		{"#*#orCall", "||", true, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f, m := openShortExprMethod(t, tc.name)
			res, err := Method(f, m)
			if err != nil {
				t.Fatal(err)
			}
			got := StmtsToString(res.Stmts)
			expr := "a3 " + tc.op + " a4"
			if tc.call {
				expr += "()"
			}
			if tc.ret {
				if want := "return " + expr + ";\n"; !strings.Contains(got, want) {
					t.Fatalf("missing %q in:\n%s", want, got)
				}
			} else if !strings.Contains(got, expr) {
				t.Fatalf("missing %q in:\n%s", expr, got)
			}
			for _, spill := range []string{"$acc", "$t", "v7"} {
				if strings.Contains(got, spill) {
					t.Fatalf("spill %q was kept:\n%s", spill, got)
				}
			}
			if strings.Contains(got, "if (") {
				t.Fatalf("short-circuit branch was not folded:\n%s", got)
			}
		})
	}
}

func TestRecoverShortCircuitElseOrientation(t *testing.T) {
	cases := []struct {
		name string
		cond Expr
		then Expr
		els  Expr
		want string
	}{
		{
			name: "and",
			cond: varExpr("a3"),
			then: varExpr("a4"),
			els:  varExpr("a3"),
			want: "return a3 && a4;\n",
		},
		{
			name: "or",
			cond: &Un{Op: "!", X: varExpr("a3")},
			then: varExpr("a4"),
			els:  varExpr("a3"),
			want: "return a3 || a4;\n",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			d := &dctx{}
			stmts := []Stmt{
				&Let{Name: "$acc0", Value: tc.cond, Decl: true},
				&If{
					Cond: tc.cond,
					Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: tc.then}},
					Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: tc.els}},
				},
				&Return{Value: varExpr("$acc0")},
			}
			if got := StmtsToString(d.recoverShortCircuit(stmts)); got != tc.want {
				t.Fatalf("got:\n%s\nwant:\n%s", got, tc.want)
			}
		})
	}
}

func TestRecoverShortCircuitKeepsBranchSideEffects(t *testing.T) {
	cond := &Un{Op: "!", X: varExpr("a3")}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("a3")}},
			Else: []Stmt{
				&ExprStmt{Value: &Call{Callee: varExpr("side")}},
				&Assign{Target: varExpr("$acc0"), Value: varExpr("a4")},
			},
		},
		&Return{Value: varExpr("$acc0")},
	}
	d := &dctx{}
	got := StmtsToString(d.recoverShortCircuit(stmts))
	if !strings.Contains(got, "$acc0") || !strings.Contains(got, "side();") || !strings.Contains(got, "if (") {
		t.Fatalf("branch with a side effect was folded:\n%s", got)
	}
}

func TestRecoverShortCircuitDoesNotDuplicateCalls(t *testing.T) {
	cond := &Un{Op: "!", X: varExpr("a3")}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("a3")}},
			Else: []Stmt{
				&Let{Name: "$t1", Value: &Call{Callee: varExpr("a4")}},
				&Assign{Target: varExpr("$acc0"), Value: varExpr("$t1")},
			},
		},
		&Return{Value: &Bin{Op: "+", L: varExpr("$acc0"), R: varExpr("$acc0")}},
	}
	d := &dctx{}
	got := StmtsToString(d.recoverShortCircuit(stmts))
	if strings.Count(got, "a4()") != 1 {
		t.Fatalf("call was duplicated or lost:\n%s", got)
	}
	if !strings.Contains(got, "$t1") {
		t.Fatalf("multi-use branch temporary was folded away:\n%s", got)
	}
}

func TestRecoverShortCircuitDoesNotMoveCallIntoLoop(t *testing.T) {
	cond := &Un{Op: "!", X: varExpr("a3")}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("a3")}},
			Else: []Stmt{
				&Let{Name: "$t1", Value: &Call{Callee: varExpr("a4")}},
				&Assign{Target: varExpr("$acc0"), Value: varExpr("$t1")},
			},
		},
		&While{Cond: varExpr("$acc0"), Body: []Stmt{&Break{}}},
		&Return{},
	}
	d := &dctx{}
	got := StmtsToString(d.recoverShortCircuit(stmts))
	if !strings.Contains(got, "$acc0") || strings.Count(got, "a4()") != 1 {
		t.Fatalf("call was moved into the loop:\n%s", got)
	}
}
