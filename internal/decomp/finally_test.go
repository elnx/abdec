package decomp

import "testing"

func TestFinallySafetyFiltersRejectUnsafeBodies(t *testing.T) {
	cases := []struct {
		name  string
		stmts []Stmt
		want  bool
		check func([]Stmt) bool
	}{
		{
			name:  "label",
			stmts: []Stmt{&Label{Name: "$L1"}, &ExprStmt{Value: varExpr("cleanup")}},
			want:  true,
			check: finallyBodyHasControlMarkers,
		},
		{
			name:  "goto",
			stmts: []Stmt{&Goto{Name: "$L1"}},
			want:  true,
			check: finallyBodyHasControlMarkers,
		},
		{
			name:  "unstructured comment",
			stmts: []Stmt{&Comment{Text: "unstructured catch"}},
			want:  true,
			check: finallyBodyHasUnstructured,
		},
		{
			name:  "exception binding",
			stmts: []Stmt{&ExprStmt{Value: varExpr("$exception")}},
			want:  true,
			check: finallyBodyHasException,
		},
		{
			name:  "value return",
			stmts: []Stmt{&Return{Value: varExpr("cleanupResult")}},
			want:  true,
			check: finallyBodyHasValueReturn,
		},
		{
			name:  "plain cleanup",
			stmts: []Stmt{&ExprStmt{Value: varExpr("cleanup")}},
			want:  false,
			check: func(stmts []Stmt) bool {
				return finallyBodyHasControlMarkers(stmts) || finallyBodyHasUnstructured(stmts) ||
					finallyBodyHasException(stmts) || finallyBodyHasValueReturn(stmts)
			},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := tc.check(tc.stmts); got != tc.want {
				t.Fatalf("check = %v, want %v", got, tc.want)
			}
		})
	}
}
