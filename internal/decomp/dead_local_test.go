package decomp

import (
	"strings"
	"testing"
)

func TestDropDeadLocalStores(t *testing.T) {
	known := map[string]bool{"e": true, "x": true, "f": true, "n": true, "p": true, "y": true}
	tests := []struct {
		name  string
		stmts []Stmt
		want  string
	}{
		{
			name:  "declaration and pure store collapse",
			stmts: []Stmt{&Let{Name: "e", Decl: true}, &Assign{Target: varExpr("e"), Value: varExpr("log")}, &Return{Value: intExpr(0)}},
			want:  "return 0;\n",
		},
		{
			name:  "read keeps the store",
			stmts: []Stmt{&Let{Name: "x", Decl: true}, &Assign{Target: varExpr("x"), Value: varExpr("y")}, &Return{Value: varExpr("x")}},
			want:  "let x;\nx = y;\nreturn x;\n",
		},
		{
			name:  "effectful value keeps its evaluation",
			stmts: []Stmt{&Let{Name: "f", Decl: true, Value: &Call{Callee: varExpr("g")}}},
			want:  "g();\n",
		},
		{
			name:  "pure store is dropped",
			stmts: []Stmt{&Let{Name: "n", Decl: true, Value: intExpr(1)}},
			want:  "",
		},
		{
			name:  "property read keeps its evaluation",
			stmts: []Stmt{&Let{Name: "p", Decl: true, Value: &Prop{Obj: varExpr("this"), Name: "p"}}},
			want:  "this.p;\n",
		},
		{
			name:  "raw mention keeps the name",
			stmts: []Stmt{&RawStmt{Text: "e;"}, &Let{Name: "e", Decl: true, Value: varExpr("log")}},
			want:  "e;\nlet e = log;\n",
		},
		{
			name: "nested store collapses",
			stmts: []Stmt{&If{Cond: varExpr("c"), Then: []Stmt{
				&Let{Name: "n", Decl: true, Value: intExpr(2)},
			}}},
			want: "if (c) {\n}\n",
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got := StmtsToString(dropDeadLocalStores(tc.stmts, known))
			if got != tc.want {
				t.Fatalf("got:\n%s\nwant:\n%s", got, tc.want)
			}
		})
	}
}

func TestDropDeadLocalStoresOnFixture(t *testing.T) {
	got := methodOutput(t, "../../testdata/finally_probe.abc", "#*#cleanupProbe")
	if strings.Contains(got, "let e;") || strings.Contains(got, "e = log;") {
		t.Fatalf("dead local e survived:\n%s", got)
	}
	if !strings.Contains(got, "return result;") {
		t.Fatalf("live local was lost:\n%s", got)
	}
}
