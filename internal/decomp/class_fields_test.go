package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestClassFieldsConstructorReceiverCellHoistsLiteralAndArrowFields(t *testing.T) {
	c := &abc.Class{ID: 100, Name: "Index"}
	ctor := &abc.Method{ID: 101, ClassID: 100, Name: "#~@0=#Index", Code: &abc.Code{NumArgs: 9}}
	appendLambda := &abc.Method{
		ID: 102, ClassID: 100, Name: "#~@0=@0*#",
		Code: &abc.Code{NumArgs: 4},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "this", Register: 2},
			{Name: "m", Type: "any", Register: 3},
		}},
	}
	statusLambda := &abc.Method{
		ID: 103, ClassID: 100, Name: "#~@0=@0*#^1",
		Code: &abc.Code{NumArgs: 4},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "this", Register: 2},
			{Name: "s", Type: "any", Register: 3},
		}},
	}
	c.Methods = []*abc.Method{appendLambda, ctor, statusLambda}
	names := classMethodNames(c)
	appendName := names.byPtr[appendLambda]
	statusName := names.byPtr[statusLambda]
	if appendName != "$lambda" || statusName != "$lambda_2" {
		t.Fatalf("unexpected lambda names: %q %q", appendName, statusName)
	}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		ctor: {
			&Let{Name: "$lex1_0", Decl: true, Value: varExpr("a2")},
			&Let{Name: "elmtId", Decl: true, Value: varExpr("a6")},
			&If{
				Cond: &Bin{Op: "===", L: varExpr("a6"), R: varExpr("undefined")},
				Then: []Stmt{&Assign{Target: varExpr("elmtId"), Value: intExpr(-1)}},
			},
			&ExprStmt{Value: &Call{Callee: varExpr("super"), Args: []Expr{varExpr("a3"), varExpr("elmtId"), varExpr("a8")}}},
			&Assign{Target: varExpr("$lex1_0"), Value: varExpr("this")},
			&Assign{Target: propExpr("$lex1_0", "report"), Value: stringExpr("")},
			&Assign{Target: propExpr("$lex1_0", "count"), Value: intExpr(5)},
			&Assign{Target: propExpr("$lex1_0", "items"), Value: &ArrayLit{Elems: []Expr{stringExpr("a"), stringExpr("b")}}},
			&Assign{Target: propExpr("$lex1_0", "opts"), Value: &ObjectLit{Fields: []ObjectField{{Key: "enabled", Value: boolExpr(true)}}}},
			&Assign{Target: propExpr("$lex1_0", "append"), Value: varExpr(appendName)},
			&Assign{Target: propExpr("$lex1_0", "setStatus"), Value: varExpr(statusName)},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("$lex1_0"), Name: "finalizeConstruction"}}},
			&Return{Value: varExpr("$lex1_0")},
		},
		appendLambda: {
			&Let{Name: "lines", Decl: true, Value: &Call{Callee: &Prop{Obj: propExpr("this", "report"), Name: "split"}, Args: []Expr{stringExpr("\n")}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("lines"), Name: "push"}, Args: []Expr{varExpr("a3")}}},
			&Return{},
		},
		statusLambda: {
			&Assign{Target: propExpr("this", "state"), Value: varExpr("a3")},
			&Return{},
		},
	})
	for _, want := range []string{
		`  report: string = "";`,
		"  count: number = 5;",
		`  items: any[] = ["a", "b"];`,
		"  opts: Record<string, any> = { enabled: true };",
		"  append: any = (m: any) => {",
		`    let lines = this.report.split("\n");`,
		"    lines.push(m);",
		"  setStatus: any = (s: any) => {",
		"    this.state = s;",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	for _, bad := range []string{"$lex", "constructor(", "$lambda(", "$lambda_2(", "finalizeConstruction", "= $lambda"} {
		if strings.Contains(out, bad) {
			t.Fatalf("scaffold %q was not removed:\n%s", bad, out)
		}
	}
}

func TestClassFieldsConstructorReceiverCellPreservedWithUserCode(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	text := &abc.Method{ID: 0x23, Name: "$lambda_4"}
	ctor := &abc.Method{ID: 0x24, Name: "#~@0=#Index", Code: &abc.Code{NumArgs: 3}}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col, text, ctor}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpObserve("$lambda_4", "Text"),
			arkuiCmpPop("Text"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			arkUIStep("Column", "width", stringExpr("100%")),
			&Return{},
		},
		text.Name: {
			arkUIStep("Text", "create", stringExpr("x")),
			&Return{},
		},
		ctor.Name: {
			&Let{Name: "$lex1_0", Decl: true, Value: varExpr("a2")},
			&Assign{Target: varExpr("$lex1_0"), Value: varExpr("this")},
			&Assign{Target: propExpr("$lex1_0", "x"), Value: intExpr(1)},
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect")}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("$lex1_0"), Name: "finalizeConstruction"}}},
			&Return{Value: varExpr("$lex1_0")},
		},
	})
	for _, want := range []string{
		"  x: number;\n",
		"  constructor(...args: any[]) {\n",
		"    this.x = 1;\n",
		"    sideEffect();\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	for _, bad := range []string{"$lex", "finalizeConstruction", "x: number = 1"} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in preserved constructor:\n%s", bad, out)
		}
	}
}

func TestClassFieldsConstructorNonRepresentableInitKeepsConstructor(t *testing.T) {
	c := &abc.Class{ID: 110, Name: "Widget"}
	ctor := &abc.Method{ID: 111, ClassID: 110, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor}
	out := renderScaffoldClass(c, map[*abc.Method][]Stmt{
		ctor: {
			&Assign{Target: propExpr("this", "probe"), Value: &Call{Callee: &Prop{Obj: varExpr("Probe"), Name: "get"}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("this"), Name: "finalizeConstruction"}}},
			&Return{Value: varExpr("this")},
		},
	})
	if !strings.Contains(out, "  probe: any;\n") {
		t.Fatalf("field declaration missing:\n%s", out)
	}
	if !strings.Contains(out, "this.probe = Probe.get();") {
		t.Fatalf("non-representable initializer was dropped:\n%s", out)
	}
	if !strings.Contains(out, "constructor(") {
		t.Fatalf("constructor with non-representable initializer was suppressed:\n%s", out)
	}
	if strings.Contains(out, "probe: any = ") {
		t.Fatalf("non-representable initializer was hoisted:\n%s", out)
	}
}
