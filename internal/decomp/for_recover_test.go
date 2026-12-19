package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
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
		"s = s + a3[i];",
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
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body}, nil)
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
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body}, nil)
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
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body}, nil)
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
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body}, nil)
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
			if got := d.recoverFor(tc.st, nil); got != tc.st {
				t.Fatalf("converted to %T:\n%s", got, StmtsToString([]Stmt{got}))
			}
		})
	}
}

// repeatALoopCFG models the repeatA loop at instruction level:
//
//	header: read i, branch to body or exit
//	body:   write s and a dead temporary, jump back to header
//	exit:   read s and return
//
// Liveness therefore keeps s live across the loop but not the dead temporary.
func repeatALoopCFG(t *testing.T) *cfg {
	t.Helper()
	c := testCFG(
		[]isa.Inst{probeInst(t, "lda", 8)},
		[]isa.Inst{
			probeInst(t, "lda", 8),
			probeInst(t, "sta", 5),
			probeInst(t, "lda", 8),
			probeInst(t, "sta", 9),
		},
		[]isa.Inst{probeInst(t, "lda", 5), probeInst(t, "return")},
	)
	linkCFG(c, 0, 1)
	linkCFG(c, 0, 2)
	linkCFG(c, 1, 0)
	return c
}

func repeatALoopDctx(t *testing.T, c *cfg) *dctx {
	t.Helper()
	return &dctx{
		m:    &abc.Method{Code: &abc.Code{NumVRegs: 10}},
		cfg:  c,
		env:  &env{reg: map[uint32]Expr{}},
		used: map[uint32]bool{},
		stmts: []Stmt{
			&Let{Name: "v8", Value: intExpr(0), Decl: true},
		},
	}
}

// TestRecoverForKeepsLoopCarriedCopy is the repeatA regression: the materialized
// accumulator update is the only statement that carries s into the next
// iteration and its value is read after the loop, so liveness must keep it even
// though no already-emitted statement reads v5.
func TestRecoverForKeepsLoopCarriedCopy(t *testing.T) {
	d := repeatALoopDctx(t, repeatALoopCFG(t))
	body := []Stmt{
		&Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}},
		&Assign{Target: varExpr("v5"), Value: &Bin{Op: "+", L: varExpr("v5"), R: stringExpr("A")}},
	}
	l := &loop{header: 0, latch: 1, end: 2}
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body}, l)
	f, ok := st.(*For)
	if !ok {
		t.Fatalf("got %T, want *For", st)
	}
	if len(f.Post) != 2 {
		t.Fatalf("post = %s, want counter update and loop-carried copy", StmtsToString(f.Post))
	}
	if got, want := inlineStmt(f.Post[1]), `v5 = v5 + "A"`; got != want {
		t.Fatalf("loop-carried copy = %q, want %q", got, want)
	}
}

// TestRecoverForDropsDeadCopyWithLiveness proves the optimization still fires
// when the liveness model is available: v9 is written on the backedge but never
// read at the loop header or after the exit.
func TestRecoverForDropsDeadCopyWithLiveness(t *testing.T) {
	d := repeatALoopDctx(t, repeatALoopCFG(t))
	body := []Stmt{
		&Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}},
		&Assign{Target: varExpr("v9"), Value: varExpr("v8")},
	}
	l := &loop{header: 0, latch: 1, end: 2}
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}, Body: body}, l)
	f, ok := st.(*For)
	if !ok {
		t.Fatalf("got %T, want *For", st)
	}
	if len(f.Body) != 0 {
		t.Fatalf("body = %s, want empty", StmtsToString(f.Body))
	}
	if len(f.Post) != 1 {
		t.Fatalf("post = %s, want only the counter update", StmtsToString(f.Post))
	}
}

// TestRecoverForRepeatAFixture decompiles the reported repeatA shape end to
// end. The fixture is compiled without debug info, so the accumulator stays v1
// and is eligible for the backedge-copy optimization that used to delete it.
func TestRecoverForRepeatAFixture(t *testing.T) {
	data, err := os.ReadFile("../../testdata/repeatA.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	var m *abc.Method
	for _, c := range f.Classes {
		for _, mm := range c.Methods {
			if mm.Name == "#*#repeatA" {
				m = mm
			}
		}
	}
	if m == nil {
		t.Fatal("repeatA method not found")
	}
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	var loop *For
	for _, st := range res.Stmts {
		if lp, ok := st.(*For); ok {
			loop = lp
		}
	}
	if loop == nil {
		t.Fatalf("no for loop:\n%s", StmtsToString(res.Stmts))
	}
	if len(loop.Post) != 2 {
		t.Fatalf("post = %s, want counter update and loop-carried accumulator", StmtsToString(loop.Post))
	}
	if got := inlineStmt(loop.Post[1]); !strings.Contains(got, "v1") {
		t.Fatalf("loop-carried accumulator = %q, want an assignment to v1", got)
	}
}

// TestRecoverForAllowsLatchContinue verifies that a continue marked as a jump
// to the loop latch/update block can move the counter update into the for post
// clause, while a header-style continue still keeps the while shape.
func TestRecoverForAllowsLatchContinue(t *testing.T) {
	cond := &Bin{Op: "<", L: varExpr("v8"), R: varExpr("a4")}
	update := &Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}}
	body := []Stmt{
		&If{Cond: varExpr("skip"), Then: []Stmt{&Continue{Latch: true, Target: 5}}},
		update,
	}
	d := &dctx{}
	st := d.recoverFor(&While{Cond: cond, Body: body}, nil)
	f, ok := st.(*For)
	if !ok {
		t.Fatalf("latch continue did not recover a for loop: %s", StmtsToString([]Stmt{st}))
	}
	if len(f.Post) != 1 {
		t.Fatalf("post = %d statements, want 1", len(f.Post))
	}
	got := StmtsToString([]Stmt{f})
	if !strings.Contains(got, "for (; v8 < a4; v8 = v8 + 1) {") || !strings.Contains(got, "continue;") {
		t.Fatalf("unexpected for output:\n%s", got)
	}
	// A continue that targets the loop header rather than the latch must keep
	// the while shape so it cannot skip a bottom update.
	blocking := &While{Cond: cond, Body: []Stmt{
		&If{Cond: varExpr("skip"), Then: []Stmt{&Continue{}}},
		update,
	}}
	if got := d.recoverFor(blocking, nil); got != blocking {
		t.Fatalf("header continue converted to %T", got)
	}
}
