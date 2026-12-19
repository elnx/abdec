package decomp

import (
	"strings"
	"testing"
)

// TestScopeHoistsIfLetReadAfterJoin is the primary escaping-local case: a
// temporary is declared in a branch and read after the join.
func TestScopeHoistsIfLetReadAfterJoin(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("c"), Then: []Stmt{
			&Let{Name: "$t1", Decl: true, Value: &Call{Callee: varExpr("f")}},
			&Assign{Target: varExpr("v"), Value: varExpr("$t1")},
		}},
		&Return{Value: varExpr("$t1")},
	}
	want := "let $t1;\n" +
		"if (c) {\n" +
		"  $t1 = f();\n" +
		"  v = $t1;\n" +
		"}\n" +
		"return $t1;\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistsNestedIfReadAfterInnerJoin hoists a declaration from an inner
// branch that is read in the enclosing branch.
func TestScopeHoistsNestedIfReadAfterInnerJoin(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("a"), Then: []Stmt{
			&If{Cond: varExpr("b"), Then: []Stmt{
				&Let{Name: "$t2", Decl: true, Value: intExpr(1)},
			}},
			&ExprStmt{Value: varExpr("$t2")},
		}},
	}
	want := "let $t2;\n" +
		"if (a) {\n" +
		"  if (b) {\n" +
		"    $t2 = 1;\n" +
		"  }\n" +
		"  $t2;\n" +
		"}\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistsLoopBodyReadAfterLoop covers a body-local name read once the
// loop has finished.
func TestScopeHoistsLoopBodyReadAfterLoop(t *testing.T) {
	stmts := []Stmt{
		&While{Cond: varExpr("c"), Body: []Stmt{
			&Let{Name: "$t3", Decl: true, Value: &Call{Callee: varExpr("step")}},
			&Assign{Target: varExpr("v"), Value: varExpr("$t3")},
		}},
		&Return{Value: varExpr("$t3")},
	}
	want := "let $t3;\n" +
		"while (c) {\n" +
		"  $t3 = step();\n" +
		"  v = $t3;\n" +
		"}\n" +
		"return $t3;\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeKeepsNonEscapingLet leaves a branch-local binding alone when every
// read stays in its block.
func TestScopeKeepsNonEscapingLet(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("c"), Then: []Stmt{
			&Let{Name: "n", Decl: true, Type: "number", Value: intExpr(1)},
			&ExprStmt{Value: varExpr("n")},
		}},
	}
	want := "if (c) {\n" +
		"  let n: number = 1;\n" +
		"  n;\n" +
		"}\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistsRawMention treats verbatim raw text after the block as a read
// of every declared name it mentions.
func TestScopeHoistsRawMention(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("c"), Then: []Stmt{
			&Let{Name: "r", Decl: true, Value: intExpr(2)},
		}},
		&RawStmt{Text: "log(r)"},
	}
	want := "let r;\n" +
		"if (c) {\n" +
		"  r = 2;\n" +
		"}\n" +
		"log(r)\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeSkipsPredeclared leaves names the caller already declares before the
// body untouched, including the nested declaration.
func TestScopeSkipsPredeclared(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("c"), Then: []Stmt{
			&Let{Name: "x", Decl: true, Value: intExpr(1)},
		}},
		&Return{Value: varExpr("x")},
	}
	want := "if (c) {\n" +
		"  let x = 1;\n" +
		"}\n" +
		"return x;\n"
	got := StmtsToString(hoistEscapingLets(stmts, map[string]bool{"x": true}))
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeReusesTopLevelDeclaration does not declare an escaping name twice
// when the method already has a direct declaration for it.
func TestScopeReusesTopLevelDeclaration(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "x", Decl: true, Value: intExpr(1)},
		&If{Cond: varExpr("c"), Then: []Stmt{
			&Let{Name: "x", Decl: true, Value: intExpr(2)},
		}},
		&Return{Value: varExpr("x")},
	}
	want := "let x = 1;\n" +
		"if (c) {\n" +
		"  x = 2;\n" +
		"}\n" +
		"return x;\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistsOncePerName declares an escaping name once even when several
// branches declare it, and forgets the type when they disagree.
func TestScopeHoistsOncePerName(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("a"), Then: []Stmt{
			&Let{Name: "r", Decl: true, Type: "number", Value: intExpr(1)},
		}},
		&If{Cond: varExpr("b"), Then: []Stmt{
			&Let{Name: "r", Decl: true, Type: "string", Value: stringExpr("s")},
		}},
		&Return{Value: varExpr("r")},
	}
	want := "let r;\n" +
		"if (a) {\n" +
		"  r = 1;\n" +
		"}\n" +
		"if (b) {\n" +
		"  r = \"s\";\n" +
		"}\n" +
		"return r;\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopePreservesType keeps the recovered type on the hoisted declaration.
func TestScopePreservesType(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("c"), Then: []Stmt{
			&Let{Name: "v", Decl: true, Type: "string", Value: stringExpr("a")},
		}},
		&Return{Value: varExpr("v")},
	}
	want := "let v: string;\n" +
		"if (c) {\n" +
		"  v = \"a\";\n" +
		"}\n" +
		"return v;\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeKeepsForInitHeaderScope does not hoist a for initializer read by the
// condition, body or post clause: the header declaration is in scope there.
func TestScopeKeepsForInitHeaderScope(t *testing.T) {
	stmts := []Stmt{
		&For{
			Init: []Stmt{&Let{Name: "i", Decl: true, Value: intExpr(0)}},
			Cond: &Bin{Op: "<", L: varExpr("i"), R: varExpr("n")},
			Post: []Stmt{&Let{Name: "i", Value: &Bin{Op: "+", L: varExpr("i"), R: intExpr(1)}}},
			Body: []Stmt{&ExprStmt{Value: varExpr("i")}},
		},
	}
	want := "for (let i = 0; i < n; i = i + 1) {\n" +
		"  i;\n" +
		"}\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistsEscapingForInit hoists a for initializer that is read after
// the loop and keeps the initializer expression in the header.
func TestScopeHoistsEscapingForInit(t *testing.T) {
	stmts := []Stmt{
		&For{
			Init: []Stmt{&Let{Name: "i", Decl: true, Value: intExpr(0)}},
			Body: []Stmt{&Assign{Target: varExpr("i"), Value: intExpr(2)}},
		},
		&Return{Value: varExpr("i")},
	}
	want := "let i;\n" +
		"for (i = 0; ; ) {\n" +
		"  i = 2;\n" +
		"}\n" +
		"return i;\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistsTryBodyReadInFinally hoists a try-body declaration read by the
// finally handler.
func TestScopeHoistsTryBodyReadInFinally(t *testing.T) {
	stmts := []Stmt{
		&Try{
			Body:    []Stmt{&Let{Name: "t", Decl: true, Value: intExpr(1)}},
			Finally: []Stmt{&ExprStmt{Value: varExpr("t")}},
		},
	}
	want := "let t;\n" +
		"try {\n" +
		"  t = 1;\n" +
		"} finally {\n" +
		"  t;\n" +
		"}\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistsLoopBodyReadInCondition hoists a declaration that the loop
// condition reads: the condition is outside the body block.
func TestScopeHoistsLoopBodyReadInCondition(t *testing.T) {
	stmts := []Stmt{
		&DoWhile{
			Body: []Stmt{&Let{Name: "x", Decl: true, Value: intExpr(1)}},
			Cond: &Bin{Op: ">", L: varExpr("x"), R: intExpr(0)},
		},
	}
	want := "let x;\n" +
		"do {\n" +
		"  x = 1;\n" +
		"} while (x > 0);\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopePreservesStatementCount never drops a statement: the only change is
// the inserted declaration and the declaration flag on the recorded lets.
func TestScopePreservesStatementCount(t *testing.T) {
	stmts := []Stmt{
		&Switch{Discriminant: varExpr("s"), Cases: []SwitchCase{
			{Value: intExpr(0), Body: []Stmt{
				&Let{Name: "w", Decl: true, Value: intExpr(1)},
				&Comment{Text: "case body"},
			}},
		}},
		&RawStmt{Text: "use(w)"},
	}
	before := 0
	forEachStmt(stmts, func(Stmt) { before++ })
	got := hoistEscapingLets(stmts, nil)
	after := 0
	forEachStmt(got, func(Stmt) { after++ })
	if after != before+1 {
		t.Fatalf("statement count grew from %d to %d, want %d", before, after, before+1)
	}
	want := "let w;\n" +
		"switch (s) {\n" +
		"  case 0:\n" +
		"    w = 1;\n" +
		"    // case body\n" +
		"}\n" +
		"use(w)\n"
	if got := StmtsToString(got); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistsForInitSiblings hoists every declaration in a for header once
// one of them escapes: the remaining `let` clauses would otherwise mix a
// declaration list with the assignment and shadow the hoisted name.
func TestScopeHoistsForInitSiblings(t *testing.T) {
	stmts := []Stmt{
		&For{
			Init: []Stmt{
				&Let{Name: "a", Decl: true, Value: intExpr(1)},
				&Let{Name: "i", Decl: true, Value: intExpr(0)},
			},
			Cond: &Bin{Op: "<", L: varExpr("i"), R: intExpr(3)},
			Post: []Stmt{&Let{Name: "i", Value: &Bin{Op: "+", L: varExpr("i"), R: intExpr(1)}}},
			Body: []Stmt{&ExprStmt{Value: varExpr("a")}},
		},
		&Return{Value: varExpr("i")},
	}
	want := "let a;\n" +
		"let i;\n" +
		"for (a = 1, i = 0; i < 3; i = i + 1) {\n" +
		"  a;\n" +
		"}\n" +
		"return i;\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestScopeHoistedLexCellStartsUndefined checks hoisted compiler lexical cells
// carry the VM's initial undefined value instead of dangling uninitialized.
func TestScopeHoistedLexCellStartsUndefined(t *testing.T) {
	stmts := []Stmt{
		&For{Body: []Stmt{&Let{Name: "$lex2_1", Decl: true, Value: intExpr(1)}}},
		&Return{Value: varExpr("$lex2_1")},
	}
	got := StmtsToString(hoistEscapingLets(stmts, nil))
	if !strings.Contains(got, "let $lex2_1 = undefined;") {
		t.Fatalf("hoisted lex cell not initialized:\n%s", got)
	}
}
