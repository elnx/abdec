package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func openControlFlowForMethod(t *testing.T, name string) (*abc.File, *abc.Method) {
	t.Helper()
	data, err := os.ReadFile("../../testdata/control_flow.abc")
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

func TestRecoverForSum(t *testing.T) {
	f, m := openControlFlowForMethod(t, "#*#sum")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	// The fixture carries debug info, so the loop counter and accumulator are
	// rendered with their source names (i and s) instead of v8 and v5.
	for _, want := range []string{
		"for (i = 0; i < a4; i = Number(i) + 1) {",
		"s = a3[i] + s;",
		"return s;",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q:\n%s", want, got)
		}
	}
	if strings.Contains(got, "while (") {
		t.Fatalf("loop was not recovered as a for:\n%s", got)
	}
	if n := strings.Count(got, "i = Number(i) + 1"); n != 1 {
		t.Fatalf("update appears %d times, want 1:\n%s", n, got)
	}
	if n := strings.Count(got, "i = 0"); n != 1 {
		t.Fatalf("initializer appears %d times, want 1:\n%s", n, got)
	}
	if strings.Contains(got, "v9") || strings.Contains(got, "v10") || strings.Contains(got, "v11") {
		t.Fatalf("dead materialization copies were kept:\n%s", got)
	}
}

func TestRecoverForMovesInit(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "v5", Value: intExpr(0), Decl: true},
		&Let{Name: "v8", Value: intExpr(0), Decl: true},
		&Let{Name: "v9", Decl: true},
	}}
	body := []Stmt{
		&Assign{Target: varExpr("v5"), Value: &Bin{Op: "+", L: varExpr("v5"), R: varExpr("v8")}},
		&Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}},
	}
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body})
	f, ok := st.(*For)
	if !ok {
		t.Fatalf("got %T, want *For", st)
	}
	if len(f.Init) != 1 {
		t.Fatalf("init = %d statements, want 1", len(f.Init))
	}
	if got := inlineStmt(f.Init[0]); got != "v8 = 0" {
		t.Fatalf("init = %q, want %q", got, "v8 = 0")
	}
	if got, want := StmtsToString([]Stmt{f}), "for (v8 = 0; v8 < a4; v8 = v8 + 1) {\n  v5 = v5 + v8;\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	// The binding stays outside the header; the unrelated initializer and the
	// bare register declarations are not touched.
	if len(d.stmts) != 3 {
		t.Fatalf("stmts = %d, want 3:\n%s", len(d.stmts), StmtsToString(d.stmts))
	}
	if l, ok := d.stmts[1].(*Let); !ok || l.Name != "v8" || l.Value != nil || !l.Decl {
		t.Fatalf("loop binding was not preserved: %#v", d.stmts[1])
	}
}

func TestRecoverForDoesNotStealUnrelatedInit(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "v5", Value: intExpr(0), Decl: true},
		&Let{Name: "v9", Decl: true},
	}}
	body := []Stmt{
		&Assign{Target: varExpr("v5"), Value: &Bin{Op: "+", L: varExpr("v5"), R: varExpr("v8")}},
		&Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}},
	}
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body})
	f, ok := st.(*For)
	if !ok {
		t.Fatalf("got %T, want *For", st)
	}
	if len(f.Init) != 0 {
		t.Fatalf("stole an unrelated initializer: %s", StmtsToString(f.Init))
	}
	if len(d.stmts) != 2 || inlineStmt(d.stmts[0]) != "let v5 = 0" {
		t.Fatalf("pre-loop statements changed:\n%s", StmtsToString(d.stmts))
	}
}

func TestRecoverForDropsDeadMaterialization(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "v8", Value: intExpr(0), Decl: true},
		&Let{Name: "v9", Decl: true},
		&Let{Name: "v10", Decl: true},
	}}
	body := []Stmt{
		&Assign{Target: varExpr("v5"), Value: &Bin{Op: "+", L: varExpr("v5"), R: varExpr("v8")}},
		&Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}},
		&Assign{Target: varExpr("v9"), Value: &Call{Callee: varExpr("Number"), Args: []Expr{varExpr("v8")}}},
		&Assign{Target: varExpr("v10"), Value: varExpr("a3")},
	}
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body})
	f, ok := st.(*For)
	if !ok {
		t.Fatalf("got %T, want *For", st)
	}
	if len(f.Body) != 1 {
		t.Fatalf("body = %s, want only the accumulator update", StmtsToString(f.Body))
	}
	if len(f.Post) != 1 {
		t.Fatalf("post = %s, want only the counter update", StmtsToString(f.Post))
	}
}

func TestRecoverForKeepsLiveMaterialization(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "v8", Value: intExpr(0), Decl: true},
		&Let{Name: "v9", Decl: true},
	}}
	body := []Stmt{
		// v9 is read by the body, so its backedge copy is observable.
		&Assign{Target: varExpr("v5"), Value: varExpr("v9")},
		&Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}},
		&Assign{Target: varExpr("v9"), Value: varExpr("v8")},
	}
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body})
	f, ok := st.(*For)
	if !ok {
		t.Fatalf("got %T, want *For", st)
	}
	if len(f.Post) != 2 {
		t.Fatalf("post = %s, want counter update and live copy", StmtsToString(f.Post))
	}
	if got, want := inlineStmt(f.Post[1]), "v9 = v8"; got != want {
		t.Fatalf("live copy = %q, want %q", got, want)
	}
}

func TestRecoverForRejectsNonLoops(t *testing.T) {
	cond := func() Expr { return &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")} }
	update := func() Stmt {
		return &Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}}
	}
	cases := []struct {
		name string
		st   Stmt
	}{
		{"if", &If{Cond: cond(), Then: []Stmt{update()}}},
		{"while true", &While{Body: []Stmt{update()}}},
		{"do while", &DoWhile{Cond: cond(), Body: []Stmt{update()}}},
		{"no update", &While{Cond: cond(), Body: []Stmt{
			&Assign{Target: varExpr("v5"), Value: varExpr("v5")},
		}}},
		{"continue", &While{Cond: cond(), Body: []Stmt{update(), &Continue{}}}},
		{"multiple updates", &While{Cond: cond(), Body: []Stmt{update(), update()}}},
		{"logical condition", &While{Cond: &Bin{Op: "&&", L: cond(), R: varExpr("done")}, Body: []Stmt{update()}}},
		{"non-update assignment", &While{Cond: cond(), Body: []Stmt{
			&Assign{Target: varExpr("v8"), Value: intExpr(3)},
		}}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			d := &dctx{}
			if got := d.recoverFor(tc.st); got != tc.st {
				t.Fatalf("converted to %T:\n%s", got, StmtsToString([]Stmt{got}))
			}
		})
	}
}
