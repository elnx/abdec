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

func TestRecoverShortCircuitDoesNotCrossWrite(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: varExpr("a"), Decl: true},
		&If{
			Cond: varExpr("a"),
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("a")}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("b")}},
		},
		&Assign{Target: varExpr("a"), Value: intExpr(5)},
		&Return{Value: varExpr("$acc0")},
	}
	d := &dctx{}
	got := StmtsToString(d.recoverShortCircuit(stmts))
	if !strings.Contains(got, "if (a)") || !strings.Contains(got, "a = 5;") {
		t.Fatalf("short-circuit was moved across a write:\n%s", got)
	}
}

func TestRecoverShortCircuitDoesNotDuplicatePropertyRead(t *testing.T) {
	prop := &Prop{Obj: varExpr("o"), Name: "p"}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: &Un{Op: "!", X: prop}, Decl: true},
		&If{
			Cond: &Un{Op: "!", X: prop},
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: prop}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("b")}},
		},
		&Return{Value: &Bin{Op: "+", L: varExpr("$acc0"), R: varExpr("$acc0")}},
	}
	d := &dctx{}
	got := StmtsToString(d.recoverShortCircuit(stmts))
	if !strings.Contains(got, "if (!o.p)") || strings.Contains(got, "o.p || b") {
		t.Fatalf("multi-use property read was folded:\n%s", got)
	}
}

func TestRecoverShortCircuitRefusesEffectfulSinkTarget(t *testing.T) {
	cond := &Un{Op: "!", X: varExpr("a")}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("a")}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: optCall("f")}},
		},
		&Assign{
			Target: &Index{Obj: varExpr("o"), Idx: optCall("k")},
			Value:  varExpr("$acc0"),
		},
		&Return{},
	}
	d := &dctx{}
	got := StmtsToString(d.recoverShortCircuit(stmts))
	if !strings.Contains(got, "if (!a)") || !strings.Contains(got, "o[k()] = $acc0;") {
		t.Fatalf("effectful value was moved past an assignment target:\n%s", got)
	}
}

func TestRecoverShortCircuitSinksEffectfulValueIntoPlainAssign(t *testing.T) {
	cond := &Un{Op: "!", X: varExpr("a")}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("a")}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: optCall("f")}},
		},
		&Assign{Target: varExpr("x"), Value: varExpr("$acc0")},
		&Return{},
	}
	d := &dctx{}
	got := StmtsToString(d.recoverShortCircuit(stmts))
	if want := "x = a && f();\nreturn;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}
