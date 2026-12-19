package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestLocalArrowPromiseExecutorInlined(t *testing.T) {
	arrow := &Arrow{
		Params: []string{"resolve", "reject"},
		Body: []Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("resolve"), Args: []Expr{varExpr("a3")}}},
			&Return{},
		},
	}
	stmts := []Stmt{
		&Let{Name: "$_8", Decl: true, Value: arrow},
		&Return{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$_8")}}},
	}
	out, ok := inlineSingleUseLocalArrowLets(stmts)
	if !ok || len(out) != 1 {
		t.Fatalf("local arrow was not inlined: ok=%v out=%s", ok, StmtsToString(out))
	}
	text := StmtsToString(out)
	if !strings.Contains(text, "new Promise((resolve, reject) => {") || strings.Contains(text, "let $_8") {
		t.Fatalf("unexpected inlined Promise executor:\n%s", text)
	}
}

func TestLocalArrowMultiUseStaysLocal(t *testing.T) {
	arrow := &Arrow{Body: []Stmt{&Return{}}}
	stmts := []Stmt{
		&Let{Name: "$_8", Decl: true, Value: arrow},
		&ExprStmt{Value: &Call{Callee: varExpr("first"), Args: []Expr{varExpr("$_8")}}},
		&ExprStmt{Value: &Call{Callee: varExpr("second"), Args: []Expr{varExpr("$_8")}}},
	}
	if out, ok := inlineSingleUseLocalArrowLets(stmts); ok {
		t.Fatalf("multi-use local arrow was inlined:\n%s", StmtsToString(out))
	}
}

func TestScopePrefixedAnonymousLambdaRecognition(t *testing.T) {
	if !anonymousLambdaMethod(&abc.Method{Name: "#&@0*@1*#^1", Code: &abc.Code{}}) {
		t.Fatal("scope-prefixed anonymous lambda was not recognized")
	}
	if anonymousLambdaMethod(&abc.Method{Name: "#&@0*#readVFSFile", Code: &abc.Code{}}) {
		t.Fatal("scope-prefixed named function was treated as anonymous lambda")
	}
}
