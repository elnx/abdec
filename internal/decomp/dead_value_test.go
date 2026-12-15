package decomp

import "testing"

func deadValueStmts(stmts []Stmt) string { return StmtsToString(deadValueReduce(stmts)) }

// TestDeadValueStore covers the fate of a temporary that is stored once and
// never loaded: effectful values keep their evaluation as a statement, pure
// values disappear entirely, and anything that may still be observed stays.
func TestDeadValueStore(t *testing.T) {
	cases := []struct {
		name  string
		stmts []Stmt
		want  string
	}{
		{
			name: "declaration-call",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "f();\nreturn 0;\n",
		},
		{
			name: "assignment-call",
			stmts: []Stmt{
				&Assign{Target: varExpr("$t0"), Value: &Call{Callee: varExpr("f")}},
				&Return{Value: intExpr(0)},
			},
			want: "f();\nreturn 0;\n",
		},
		{
			name: "property-read-can-throw",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: &Prop{Obj: varExpr("o"), Name: "p"}, Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "o.p;\nreturn 0;\n",
		},
		{
			name: "evaluation-order",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
				&Let{Name: "$t1", Value: &Call{Callee: varExpr("g")}, Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "f();\ng();\nreturn 0;\n",
		},
		{
			name: "pure-arithmetic-dropped",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: &Bin{Op: "+", L: varExpr("a"), R: intExpr(1)}, Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "return 0;\n",
		},
		{
			name: "plain-copy-dropped",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("a"), Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "return 0;\n",
		},
		{
			name: "dead-copy-releases-effectful-source",
			stmts: []Stmt{
				&Let{Name: "$t1", Value: &Call{Callee: varExpr("f")}, Decl: true},
				&Let{Name: "$t0", Value: varExpr("$t1"), Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "f();\nreturn 0;\n",
		},
		{
			name: "dead-compound-releases-effectful-source",
			stmts: []Stmt{
				&Let{Name: "$t1", Value: &Call{Callee: varExpr("f")}, Decl: true},
				&Let{Name: "$t0", Value: &Bin{Op: "+", L: varExpr("$t1"), R: intExpr(1)}, Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "f();\nreturn 0;\n",
		},
		{
			name: "source-name-kept",
			stmts: []Stmt{
				&Let{Name: "v0", Value: &Call{Callee: varExpr("f")}, Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "let v0 = f();\nreturn 0;\n",
		},
		{
			name: "loaded-kept",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
				&Return{Value: varExpr("$t0")},
			},
			want: "let $t0 = f();\nreturn $t0;\n",
		},
		{
			name: "object-literal-kept",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: &ObjectLit{}, Decl: true},
				&Return{Value: intExpr(0)},
			},
			want: "let $t0 = {};\nreturn 0;\n",
		},
		{
			name: "multiple-stores-kept",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
				&Assign{Target: varExpr("$t0"), Value: &Call{Callee: varExpr("g")}},
				&Return{Value: intExpr(0)},
			},
			want: "let $t0 = f();\n$t0 = g();\nreturn 0;\n",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := deadValueStmts(tc.stmts); got != tc.want {
				t.Fatalf("got:\n%s\nwant:\n%s", got, tc.want)
			}
		})
	}
}

// TestDeadValueAlias covers the copy propagation: only a plain variable read
// moves, and only while nothing can have changed the source value.
func TestDeadValueAlias(t *testing.T) {
	cases := []struct {
		name  string
		stmts []Stmt
		want  string
	}{
		{
			name: "non-adjacent-load",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("y"), Decl: true},
				&ExprStmt{Value: &Call{Callee: varExpr("f")}},
				&Return{Value: varExpr("$t0")},
			},
			want: "f();\nreturn y;\n",
		},
		{
			name: "assignment-form",
			stmts: []Stmt{
				&Assign{Target: varExpr("$t0"), Value: varExpr("y")},
				&ExprStmt{Value: &Call{Callee: varExpr("g")}},
				&Return{Value: varExpr("$t0")},
			},
			want: "g();\nreturn y;\n",
		},
		{
			name: "intervening-assignment-blocks",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("y"), Decl: true},
				&Assign{Target: varExpr("y"), Value: intExpr(2)},
				&Return{Value: varExpr("$t0")},
			},
			want: "let $t0 = y;\ny = 2;\nreturn $t0;\n",
		},
		{
			name: "source-target-blocks",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("y"), Decl: true},
				&Assign{Target: varExpr("y"), Value: &Call{Callee: varExpr("f"), Args: []Expr{varExpr("$t0")}}},
			},
			want: "let $t0 = y;\ny = f($t0);\n",
		},
		{
			name: "nested-use-blocks",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("y"), Decl: true},
				&If{Cond: varExpr("c"), Then: []Stmt{&Return{Value: varExpr("$t0")}}},
			},
			want: "let $t0 = y;\nif (c) {\n  return $t0;\n}\n",
		},
		{
			name: "conditional-use-blocks",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("y"), Decl: true},
				&Return{Value: &Bin{Op: "&&", L: varExpr("b"), R: varExpr("$t0")}},
			},
			want: "let $t0 = y;\nreturn b && $t0;\n",
		},
		{
			name: "label-blocks",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("y"), Decl: true},
				&Label{Name: "$L0"},
				&Return{Value: varExpr("$t0")},
			},
			want: "let $t0 = y;\n$L0:\nreturn $t0;\n",
		},
		{
			name: "index-target-moves",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("y"), Decl: true},
				&Assign{Target: &Index{Obj: varExpr("o"), Idx: varExpr("$t0")}, Value: intExpr(1)},
			},
			want: "o[y] = 1;\n",
		},
		{
			name: "copy-chain",
			stmts: []Stmt{
				&Let{Name: "$t0", Value: varExpr("a"), Decl: true},
				&Let{Name: "$t1", Value: varExpr("$t0"), Decl: true},
				&ExprStmt{Value: &Call{Callee: varExpr("f"), Args: []Expr{varExpr("$t1")}}},
			},
			want: "f(a);\n",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := deadValueStmts(tc.stmts); got != tc.want {
				t.Fatalf("got:\n%s\nwant:\n%s", got, tc.want)
			}
		})
	}
}

// TestReduceTempsDeadValueSweep checks the dedicated sweep runs inside
// reduceTemps: the dead call keeps its evaluation, the dead pure values are
// still dropped instead of becoming statements.
func TestReduceTempsDeadValueSweep(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
		&Let{Name: "$t1", Value: &Bin{Op: "+", L: varExpr("a"), R: intExpr(1)}, Decl: true},
		&Let{Name: "$t2", Value: varExpr("b"), Decl: true},
		&Return{Value: intExpr(0)},
	}
	if got, want := reduceStmts(stmts), "f();\nreturn 0;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestDeadValueFixture measures the sweep on the committed fixture method with
// a dead call temporary.
func TestDeadValueFixture(t *testing.T) {
	got := methodOutput(t, "../../testdata/temp_reduce.abc", "#*#deadCall")
	if want := "a3();\nreturn 0;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}
