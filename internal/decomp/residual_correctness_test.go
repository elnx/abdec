package decomp

import "testing"

func TestStmtsFallThroughTerminalTry(t *testing.T) {
	term := []Stmt{&Return{}}
	body := []Stmt{&ExprStmt{Value: varExpr("work")}}
	cases := []struct {
		name  string
		stmts []Stmt
		want  bool
	}{
		{"empty", nil, true},
		{"return", term, false},
		{"try body and catches terminal", []Stmt{&Try{Body: term, Catches: []Catch{{Body: term}}}}, false},
		{"try catch can fall through", []Stmt{&Try{Body: term, Catches: []Catch{{Body: body}}}}, true},
		{"try body falls through", []Stmt{&Try{Body: body, Catches: []Catch{{Body: term}}}}, true},
		{"terminal finally closes fallthrough", []Stmt{&Try{Body: body, Finally: term}}, false},
		{"if without else falls through", []Stmt{&If{Cond: varExpr("c"), Then: term}}, true},
		{"if both arms terminal", []Stmt{&If{Cond: varExpr("c"), Then: term, Else: term}}, false},
	}
	for _, tc := range cases {
		if got := stmtsFallThrough(tc.stmts); got != tc.want {
			t.Errorf("%s: stmtsFallThrough=%v, want %v", tc.name, got, tc.want)
		}
	}
}
