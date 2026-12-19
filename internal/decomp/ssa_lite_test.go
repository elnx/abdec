package decomp

import (
	"strings"
	"testing"
)

func foldBranchValuesString(stmts []Stmt) string {
	return StmtsToString(foldBranchValues(stmts))
}

func branchAssign(name string, value Expr) *Assign {
	return &Assign{Target: varExpr(name), Value: value}
}

func branchIf(cond Expr, then, elseVal Expr) *If {
	return &If{
		Cond: cond,
		Then: []Stmt{branchAssign("x", then)},
		Else: []Stmt{branchAssign("x", elseVal)},
	}
}

func TestFoldBranchValuesSynthetic(t *testing.T) {
	tests := []struct {
		name string
		in   []Stmt
		want string
	}{
		{
			name: "basic if else",
			in:   []Stmt{branchIf(varExpr("c"), intExpr(1), intExpr(2))},
			want: "x = c ? 1 : 2;\n",
		},
		{
			name: "let if drops pure initializer",
			in: []Stmt{
				&Let{Name: "x", Type: "number", Value: varExpr("v"), Decl: true},
				branchIf(varExpr("c"), intExpr(1), intExpr(2)),
			},
			want: "let x: number = c ? 1 : 2;\n",
		},
		{
			name: "let if reuses equal condition",
			in: []Stmt{
				&Let{Name: "x", Type: "number", Value: varExpr("c"), Decl: true},
				branchIf(varExpr("c"), intExpr(1), intExpr(2)),
			},
			want: "let x: number = c ? 1 : 2;\n",
		},
		{
			name: "let if reads target in condition",
			in: []Stmt{
				&Let{Name: "x", Value: intExpr(7), Decl: true},
				branchIf(varExpr("x"), intExpr(1), intExpr(2)),
			},
			want: "let x = 7 ? 1 : 2;\n",
		},
		{
			name: "let if preserves non declaration",
			in: []Stmt{
				&Let{Name: "x", Value: varExpr("v")},
				branchIf(varExpr("c"), intExpr(1), intExpr(2)),
			},
			want: "x = c ? 1 : 2;\n",
		},
		{
			name: "nested if folds inside out",
			in: []Stmt{&If{
				Cond: varExpr("c1"),
				Then: []Stmt{branchIf(varExpr("c2"), intExpr(1), intExpr(2))},
				Else: []Stmt{branchAssign("x", intExpr(0))},
			}},
			want: "x = c1 ? c2 ? 1 : 2 : 0;\n",
		},
		{
			name: "differing targets",
			in: []Stmt{&If{
				Cond: varExpr("c"),
				Then: []Stmt{branchAssign("x", intExpr(1))},
				Else: []Stmt{branchAssign("y", intExpr(2))},
			}},
			want: "if (c) {\n  x = 1;\n} else {\n  y = 2;\n}\n",
		},
		{
			name: "extra arm statement",
			in: []Stmt{&If{
				Cond: varExpr("c"),
				Then: []Stmt{
					branchAssign("x", intExpr(1)),
					&ExprStmt{Value: &Call{Callee: varExpr("f")}},
				},
				Else: []Stmt{branchAssign("x", intExpr(2))},
			}},
			want: "if (c) {\n  x = 1;\n  f();\n} else {\n  x = 2;\n}\n",
		},
		{
			name: "missing else",
			in: []Stmt{&If{
				Cond: varExpr("c"),
				Then: []Stmt{branchAssign("x", intExpr(1))},
			}},
			want: "if (c) {\n  x = 1;\n}\n",
		},
		{
			name: "property target",
			in: []Stmt{&If{
				Cond: varExpr("c"),
				Then: []Stmt{&Assign{
					Target: &Prop{Obj: varExpr("o"), Name: "x"},
					Value:  intExpr(1),
				}},
				Else: []Stmt{&Assign{
					Target: &Prop{Obj: varExpr("o"), Name: "x"},
					Value:  intExpr(2),
				}},
			}},
			want: "if (c) {\n  o.x = 1;\n} else {\n  o.x = 2;\n}\n",
		},
		{
			name: "raw arm value",
			in: []Stmt{&If{
				Cond: varExpr("c"),
				Then: []Stmt{branchAssign("x", &Raw{Text: "g()"})},
				Else: []Stmt{branchAssign("x", intExpr(2))},
			}},
			want: "if (c) {\n  x = g();\n} else {\n  x = 2;\n}\n",
		},
		{
			name: "raw condition",
			in: []Stmt{&If{
				Cond: &Raw{Text: "c()"},
				Then: []Stmt{branchAssign("x", intExpr(1))},
				Else: []Stmt{branchAssign("x", intExpr(2))},
			}},
			want: "if (c()) {\n  x = 1;\n} else {\n  x = 2;\n}\n",
		},
		{
			name: "effectful initializer",
			in: []Stmt{
				&Let{Name: "x", Value: &Call{Callee: varExpr("f")}, Decl: true},
				branchIf(varExpr("c"), intExpr(1), intExpr(2)),
			},
			want: "let x = f();\nx = c ? 1 : 2;\n",
		},
		{
			name: "throwing initializer",
			in: []Stmt{
				&Let{Name: "x", Value: &Prop{Obj: varExpr("o"), Name: "p"}, Decl: true},
				branchIf(varExpr("c"), intExpr(1), intExpr(2)),
			},
			want: "let x = o.p;\nx = c ? 1 : 2;\n",
		},
		{
			name: "raw initializer",
			in: []Stmt{
				&Let{Name: "x", Value: &Raw{Text: "f()"}, Decl: true},
				branchIf(varExpr("c"), intExpr(1), intExpr(2)),
			},
			want: "let x = f();\nx = c ? 1 : 2;\n",
		},
		{
			name: "accumulator untouched",
			in: []Stmt{
				&Let{Name: "$acc0", Value: varExpr("c"), Decl: true},
				&If{
					Cond: varExpr("c"),
					Then: []Stmt{branchAssign("$acc0", intExpr(1))},
					Else: []Stmt{branchAssign("$acc0", intExpr(2))},
				},
			},
			want: "let $acc0 = c;\nif (c) {\n  $acc0 = 1;\n} else {\n  $acc0 = 2;\n}\n",
		},
		{
			name: "label between binding and if",
			in: []Stmt{
				&Let{Name: "x", Value: varExpr("c"), Decl: true},
				&Label{Name: "L"},
				branchIf(varExpr("c"), intExpr(1), intExpr(2)),
			},
			want: "let x = c;\nL:\nx = c ? 1 : 2;\n",
		},
		{
			name: "repeated effectful condition keeps both calls",
			in: []Stmt{
				&Let{Name: "x", Type: "number", Value: optCall("f"), Decl: true},
				branchIf(optCall("f"), intExpr(1), intExpr(2)),
			},
			want: "let x: number = f();\nx = f() ? 1 : 2;\n",
		},
		{
			name: "repeated property condition keeps both reads",
			in: []Stmt{
				&Let{Name: "x", Type: "number", Value: &Prop{Obj: varExpr("o"), Name: "p"}, Decl: true},
				branchIf(&Prop{Obj: varExpr("o"), Name: "p"}, intExpr(1), intExpr(2)),
			},
			want: "let x: number = o.p;\nx = o.p ? 1 : 2;\n",
		},
		{
			name: "condition reads freshly bound target",
			in: []Stmt{
				&Let{Name: "x", Type: "number", Value: optCall("f"), Decl: true},
				branchIf(varExpr("x"), intExpr(1), intExpr(2)),
			},
			want: "let x: number = f() ? 1 : 2;\n",
		},
		{
			name: "condition references target in compound test",
			in: []Stmt{
				&Let{Name: "x", Type: "number", Value: intExpr(5), Decl: true},
				branchIf(&Bin{Op: ">", L: varExpr("x"), R: intExpr(0)}, intExpr(1), intExpr(2)),
			},
			want: "let x: number = 5;\nx = x > 0 ? 1 : 2;\n",
		},
		{
			name: "arm reading freshly bound target is not merged into initializer",
			in: []Stmt{
				&Let{Name: "x", Type: "number", Value: optCall("f"), Decl: true},
				&If{
					Cond: varExpr("x"),
					Then: []Stmt{branchAssign("x", &Bin{Op: "+", L: varExpr("x"), R: intExpr(1)})},
					Else: []Stmt{branchAssign("x", &Bin{Op: "-", L: varExpr("x"), R: intExpr(1)})},
				},
			},
			want: "let x: number = f();\nx = x ? x + 1 : x - 1;\n",
		},
		{
			name: "both arms write same value keeps effectful condition",
			in: []Stmt{
				&If{
					Cond: optCall("check"),
					Then: []Stmt{branchAssign("x", intExpr(1))},
					Else: []Stmt{branchAssign("x", intExpr(1))},
				},
			},
			want: "if (check()) {\n  x = 1;\n} else {\n  x = 1;\n}\n",
		},
		{
			name: "both arms write same value folds pure condition",
			in: []Stmt{
				&If{
					Cond: varExpr("c"),
					Then: []Stmt{branchAssign("x", intExpr(1))},
					Else: []Stmt{branchAssign("x", intExpr(1))},
				},
			},
			want: "x = 1;\n",
		},
		{
			name: "goto between binding and if",
			in: []Stmt{
				&Let{Name: "x", Value: varExpr("c"), Decl: true},
				&Goto{Name: "L"},
				branchIf(varExpr("c"), intExpr(1), intExpr(2)),
			},
			want: "let x = c;\ngoto L;\nx = c ? 1 : 2;\n",
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			if got := foldBranchValuesString(tt.in); got != tt.want {
				t.Fatalf("got:\n%s\nwant:\n%s", got, tt.want)
			}
		})
	}
}

func TestFoldBranchValuesRecurses(t *testing.T) {
	stmts := []Stmt{
		&While{Cond: varExpr("w"), Body: []Stmt{branchIf(varExpr("c1"), intExpr(1), intExpr(2))}},
		&DoWhile{Cond: varExpr("dw"), Body: []Stmt{branchIf(varExpr("c2"), intExpr(3), intExpr(4))}},
		&For{Cond: varExpr("f"), Body: []Stmt{branchIf(varExpr("c3"), intExpr(5), intExpr(6))}},
		&ForOf{Decl: "item", Iterable: varExpr("xs"), Body: []Stmt{branchIf(varExpr("c4"), intExpr(7), intExpr(8))}},
		&Switch{
			Discriminant: varExpr("d"),
			Cases: []SwitchCase{{
				Value: intExpr(0),
				Body:  []Stmt{branchIf(varExpr("c5"), intExpr(9), intExpr(10))},
			}},
		},
		&Try{
			Body: []Stmt{branchIf(varExpr("c6"), intExpr(11), intExpr(12))},
			Catches: []Catch{{
				Type:  "any",
				Param: "e",
				Body:  []Stmt{branchIf(varExpr("c7"), intExpr(13), intExpr(14))},
			}},
			Finally: []Stmt{branchIf(varExpr("c8"), intExpr(15), intExpr(16))},
		},
	}
	got := foldBranchValuesString(stmts)
	for _, want := range []string{
		"x = c1 ? 1 : 2;",
		"x = c2 ? 3 : 4;",
		"x = c3 ? 5 : 6;",
		"x = c4 ? 7 : 8;",
		"x = c5 ? 9 : 10;",
		"x = c6 ? 11 : 12;",
		"x = c7 ? 13 : 14;",
		"x = c8 ? 15 : 16;",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if strings.Contains(got, "if (") {
		t.Fatalf("an if statement survived recursion:\n%s", got)
	}
}
