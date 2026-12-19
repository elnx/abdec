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

func TestCleanupDoesNotInlineIntoShortCircuit(t *testing.T) {
	// Inlining the call into the right-hand side of && would make it
	// conditional; the temp must stay unconditionally evaluated.
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&If{
			Cond: &Bin{Op: "&&", L: varExpr("a"), R: varExpr("$t0")},
			Then: []Stmt{&ExprStmt{Value: varExpr("g")}},
		},
	}
	out := cleanup(stmts)
	if len(out) != 2 {
		t.Fatalf("call was inlined into a short-circuit operand: %s", StmtsToString(out))
	}
	got := StmtsToString(out)
	if !strings.Contains(got, "let $t0 = f();") || !strings.Contains(got, "if (a && $t0)") {
		t.Fatalf("unexpected output:\n%s", got)
	}
}

func TestCleanupDoesNotInlineIntoTernaryArm(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&Return{Value: &Ternary{Cond: varExpr("a"), Then: varExpr("$t0"), Else: intExpr(0)}},
	}
	out := cleanup(stmts)
	if len(out) != 2 {
		t.Fatalf("call was inlined into a ternary arm: %s", StmtsToString(out))
	}
}

func TestCleanupInlinesIntoIfCondition(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&If{Cond: varExpr("$t0"), Then: []Stmt{&ExprStmt{Value: varExpr("g")}}},
	}
	out := cleanup(stmts)
	if len(out) != 1 {
		t.Fatalf("condition temp was not inlined: %s", StmtsToString(out))
	}
	if got := StmtsToString(out); !strings.Contains(got, "if (f())") {
		t.Fatalf("unexpected output:\n%s", got)
	}
}

func TestCleanupKeepsLocalsUsedByRawStatements(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "v1", Decl: true, Value: &Const{Text: "1"}},
		&Let{Name: "$t0", Decl: true, Value: &Const{Text: "2"}},
		&RawStmt{Text: "throw v1 + $t0;"},
	}
	out := cleanup(stmts)
	if len(out) != 3 {
		t.Fatalf("locals referenced by a raw statement were dropped: %s", StmtsToString(out))
	}
}

func TestRawExprIsNotPure(t *testing.T) {
	if pureExpr(&Raw{Text: "f()"}) {
		t.Fatal("Raw treated as pure")
	}
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Raw{Text: "f()"}},
		&Return{},
	}
	out := cleanup(stmts)
	if len(out) != 2 {
		t.Fatalf("raw-valued temp was dropped: %s", StmtsToString(out))
	}
}

func TestCleanupTraversesTryAndThrowUses(t *testing.T) {
	stmts := []Stmt{
		&Try{
			Body: []Stmt{
				&Let{Name: "v1", Value: intExpr(1), Decl: true},
				&Throw{Value: varExpr("v1")},
			},
			Catches: []Catch{{Param: "$exception", Body: []Stmt{
				&Let{Name: "v2", Value: intExpr(2), Decl: true},
				&Throw{Value: varExpr("v2")},
			}}},
		},
	}
	out := cleanup(stmts)
	got := StmtsToString(out)
	if !strings.Contains(got, "throw v1;") || !strings.Contains(got, "throw v2;") {
		t.Fatalf("throw operands were dropped:\n%s", got)
	}
}

func TestCleanupTraversesDoWhile(t *testing.T) {
	// A temp used in the do-while condition and body has two uses, so it must
	// not be inlined or dropped.
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&DoWhile{
			Cond: &Bin{Op: "<", L: varExpr("i"), R: varExpr("$t0")},
			Body: []Stmt{
				&Let{Name: "v1", Decl: true, Value: varExpr("$t0")},
			},
		},
	}
	out := cleanup(stmts)
	got := StmtsToString(out)
	if strings.Contains(got, "let v1 = f();") || strings.Contains(got, "} while (i < f());") {
		t.Fatalf("multi-use temp was inlined:\n%s", got)
	}
	if !strings.Contains(got, "let $t0 = f();") || !strings.Contains(got, "} while (i < $t0);") {
		t.Fatalf("do-while operands were lost:\n%s", got)
	}
}

func TestCleanupKeepsLocalsUsedByRawStatementsInDoWhile(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "v1", Decl: true, Value: &Const{Text: "1"}},
		&DoWhile{Cond: varExpr("c"), Body: []Stmt{&RawStmt{Text: "throw v1;"}}},
	}
	out := cleanup(stmts)
	if len(out) != 2 {
		t.Fatalf("local referenced by a raw statement in a do-while was dropped: %s", StmtsToString(out))
	}
}

func TestDoWhileUseCounting(t *testing.T) {
	s := &DoWhile{Cond: varExpr("x"), Body: []Stmt{&ExprStmt{Value: varExpr("y")}}}
	uses := map[string]int{}
	collectUses(s, uses)
	if uses["x"] != 1 || uses["y"] != 1 {
		t.Fatalf("uses = %v, want x=1 y=1", uses)
	}
	if got := countUses(s, "x"); got != 1 {
		t.Fatalf("countUses(x) = %d, want 1", got)
	}
}

func TestSubstStmtDescendsIntoDoWhile(t *testing.T) {
	s := &DoWhile{Cond: varExpr("$t0"), Body: []Stmt{&Return{Value: varExpr("$t0")}}}
	out, ok := substStmt(s, "$t0", intExpr(1)).(*DoWhile)
	if !ok {
		t.Fatalf("substStmt changed the statement type")
	}
	if got, want := StmtsToString([]Stmt{out}), "do {\n  return 1;\n} while (1);\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldCompilerPendingThrowGuards(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: &Bin{Op: "!=", L: undefinedExpr(), R: undefinedExpr()}, Then: []Stmt{&Throw{Value: undefinedExpr()}}},
		&Assign{Target: varExpr("v9"), Value: undefinedExpr()},
		&If{Cond: &Bin{Op: "!=", L: undefinedExpr(), R: varExpr("v9")}, Then: []Stmt{&Throw{Value: varExpr("v9")}}},
		&Return{Value: varExpr("result")},
	}
	got := StmtsToString(foldCompilerConditions(stmts))
	if strings.Contains(got, "undefined != ") || strings.Contains(got, "throw") {
		t.Fatalf("compiler pending throw guard survived:\n%s", got)
	}
	if !strings.Contains(got, "return result;") {
		t.Fatalf("live continuation was dropped:\n%s", got)
	}
	keep := &If{Cond: &Bin{Op: "!=", L: varExpr("pending"), R: undefinedExpr()}, Then: []Stmt{&Throw{Value: varExpr("pending")}}}
	out := foldCompilerConditions([]Stmt{keep})
	if len(out) != 1 {
		t.Fatalf("runtime pending-exception guard was dropped:\n%s", StmtsToString(out))
	}
}

func TestSimplifyBooleanRejectsConstantComparisonWrappers(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: &Bin{Op: "&&", L: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}, R: varExpr("ready")},
			Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("work")}}},
		},
	}
	got := StmtsToString(simplifyBoolConditions(stmts))
	if strings.Contains(got, "undefined == undefined") {
		t.Fatalf("constant completion wrapper survived:\n%s", got)
	}
	if !strings.Contains(got, "if (ready) {") {
		t.Fatalf("user condition was lost:\n%s", got)
	}
}
