package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const forOfFixturePath = "../../testdata/control_flow.abc"

// decompileForOfFixture decompiles one method from the control-flow fixture.
func decompileForOfFixture(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(forOfFixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name != name {
				continue
			}
			res, err := Method(f, m)
			if err != nil {
				t.Fatalf("decompile %s: %v", name, err)
			}
			return StmtsToString(res.Stmts)
		}
	}
	t.Fatalf("method %s not found", name)
	return ""
}

func TestForOfIteratorRecovery(t *testing.T) {
	got := decompileForOfFixture(t, "#*#each")
	if !strings.Contains(got, "for (const v of a3) {") {
		t.Fatalf("for-of not recovered:\n%s", got)
	}
	if !strings.Contains(got, "v4 = v + v4;") {
		t.Fatalf("loop body lost:\n%s", got)
	}
	for _, bad := range []string{"getiterator", "getpropiterator", "getnextpropname", ".call(", ".done", ".next"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q in:\n%s", bad, got)
		}
	}
	if strings.Contains(got, "while (") {
		t.Fatalf("iterator loop kept while shape:\n%s", got)
	}
}

func TestForInRecovery(t *testing.T) {
	got := decompileForOfFixture(t, "#*#keys")
	if !strings.Contains(got, "for (const $t1 in a3) {") {
		t.Fatalf("for-in not recovered:\n%s", got)
	}
	if !strings.Contains(got, "v4 = a3[$t1] + v4;") {
		t.Fatalf("loop body lost:\n%s", got)
	}
	for _, bad := range []string{"getpropiterator", "getnextpropname", "while (true)"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q in:\n%s", bad, got)
		}
	}
}

func TestForOfLeavesClassicLoop(t *testing.T) {
	got := decompileForOfFixture(t, "#*#sum")
	if strings.Contains(got, "for (const ") {
		t.Fatalf("classic loop rewritten as for-of/for-in:\n%s", got)
	}
}

// forOfSyntheticIteratorBody builds the iterator protocol around a body that
// also contains a user try statement.
func forOfSyntheticIteratorBody() []Stmt {
	call := &Call{
		Callee: &Prop{Obj: varExpr("$n"), Name: "call"},
		Args:   []Expr{varExpr("$it")},
	}
	return []Stmt{
		&Let{Name: "$r", Value: call, Decl: true},
		&If{
			Cond: &Un{Op: "!!", X: &Prop{Obj: varExpr("$r"), Name: "done"}},
			Then: []Stmt{&Break{}},
		},
		&Try{Body: []Stmt{&Assign{Target: varExpr("real"), Value: &Const{Text: "1"}}}},
		&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")},
		},
		&Assign{Target: varExpr("spill"), Value: varExpr("$r")},
	}
}

func TestForOfKeepsRealStatementsInCloseNoise(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Comment{Text: "unsupported getiterator at 0x1"},
		&Let{Name: "$it", Value: &Raw{Text: "getiterator(xs, 0)"}, Decl: true},
		&Let{Name: "$n", Value: &Prop{Obj: varExpr("$it"), Name: "next"}, Decl: true},
	}}
	st := &While{Body: forOfSyntheticIteratorBody()}
	out := d.recoverForOf(st)
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != "xs" {
		t.Fatalf("iterable = %s, want xs", got)
	}
	body := StmtsToString(loop.Body)
	if !strings.Contains(body, "real = 1;") {
		t.Fatalf("user statement inside close noise dropped:\n%s", body)
	}
	if !strings.Contains(body, "acc = v + acc;") {
		t.Fatalf("value extraction not rewritten:\n%s", body)
	}
	if strings.Contains(body, "$r") || strings.Contains(body, "$it") || strings.Contains(body, "$n") {
		t.Fatalf("protocol temporaries leaked into body:\n%s", body)
	}
	if strings.Contains(body, "spill =") {
		t.Fatalf("dead backedge spill kept:\n%s", body)
	}
}

func TestForOfRejectsUnsafeSetupTry(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Try{
			Body: []Stmt{
				&Let{Name: "$it", Value: &Raw{Text: "getiterator(xs, 0)"}, Decl: true},
				&Assign{Target: varExpr("real"), Value: &Const{Text: "1"}},
			},
			Catches: []Catch{{
				Type:  "any",
				Param: "$exception",
				Body:  []Stmt{&Throw{Value: varExpr("$exception")}},
			}},
		},
		&Let{Name: "$n", Value: &Prop{Obj: varExpr("$it"), Name: "next"}, Decl: true},
	}}
	st := &While{Body: forOfSyntheticIteratorBody()}
	if got := d.recoverForOf(st); got != st {
		t.Fatalf("unsafe setup try was rewritten: %T", got)
	}
	if len(d.stmts) != 2 {
		t.Fatalf("setup statements mutated: %d", len(d.stmts))
	}
}

func TestForOfRejectsGenericWhileTrue(t *testing.T) {
	d := &dctx{}
	st := &While{Body: forOfSyntheticIteratorBody()}
	if got := d.recoverForOf(st); got != st {
		t.Fatalf("generic while(true) was rewritten: %T", got)
	}
	if len(d.stmts) != 0 {
		t.Fatalf("generic while(true) mutated statements: %d", len(d.stmts))
	}
}
