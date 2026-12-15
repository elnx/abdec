package decomp

import "testing"

// arkUIStep builds the effect statement X.method(args...) used by the builder
// lowering.
func arkUIStep(recv, method string, args ...Expr) Stmt {
	return &ExprStmt{Value: &Call{
		Callee: &Prop{Obj: varExpr(recv), Name: method},
		Args:   args,
	}}
}

func TestArkUISugarTextChain(t *testing.T) {
	in := []Stmt{
		arkUIStep("Text", "create", stringExpr("SA 4806 probe")),
		arkUIStep("Text", "fontSize", intExpr(16)),
		arkUIStep("Text", "width", stringExpr("100%")),
		arkUIStep("Text", "pop"),
	}
	got := StmtsToString(recoverArkUIBuilderChains(in))
	want := "Text(\"SA 4806 probe\").fontSize(16).width(\"100%\");\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarCreateWithLabel(t *testing.T) {
	in := []Stmt{
		arkUIStep("Button", "createWithLabel", stringExpr("retrigger")),
		arkUIStep("Button", "onClick", varExpr("$lambda_9")),
		arkUIStep("Button", "margin", intExpr(6)),
		arkUIStep("Button", "pop"),
	}
	got := StmtsToString(recoverArkUIBuilderChains(in))
	want := "Button(\"retrigger\").onClick($lambda_9).margin(6);\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarCreatePopOnly(t *testing.T) {
	in := []Stmt{
		arkUIStep("Blank", "create"),
		arkUIStep("Blank", "pop"),
	}
	got := StmtsToString(recoverArkUIBuilderChains(in))
	want := "Blank();\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarNoPopUnchanged(t *testing.T) {
	in := []Stmt{
		arkUIStep("Text", "create", stringExpr("hi")),
		arkUIStep("Text", "fontSize", intExpr(13)),
	}
	want := StmtsToString(in)
	got := StmtsToString(recoverArkUIBuilderChains(in))
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarInterleavedStatementUnchanged(t *testing.T) {
	in := []Stmt{
		arkUIStep("Column", "create"),
		arkUIStep("Column", "width", intExpr(100)),
		&Let{Name: "state", Value: intExpr(1), Decl: true},
		arkUIStep("Column", "pop"),
	}
	want := StmtsToString(in)
	got := StmtsToString(recoverArkUIBuilderChains(in))
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarChildComponentUnchanged(t *testing.T) {
	in := []Stmt{
		arkUIStep("Column", "create"),
		arkUIStep("Column", "width", intExpr(100)),
		arkUIStep("Text", "create", stringExpr("child")),
		arkUIStep("Text", "fontSize", intExpr(12)),
		arkUIStep("Text", "pop"),
		arkUIStep("Column", "pop"),
	}
	got := StmtsToString(recoverArkUIBuilderChains(in))
	want := "Column.create();\n" +
		"Column.width(100);\n" +
		"Text(\"child\").fontSize(12);\n" +
		"Column.pop();\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarUnknownReceiverUnchanged(t *testing.T) {
	in := []Stmt{
		arkUIStep("MyWidget", "create"),
		arkUIStep("MyWidget", "width", intExpr(1)),
		arkUIStep("MyWidget", "pop"),
	}
	want := StmtsToString(in)
	got := StmtsToString(recoverArkUIBuilderChains(in))
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarReceiverMismatchUnchanged(t *testing.T) {
	in := []Stmt{
		arkUIStep("Text", "create", stringExpr("x")),
		arkUIStep("Button", "fontSize", intExpr(1)),
		arkUIStep("Text", "pop"),
	}
	want := StmtsToString(in)
	got := StmtsToString(recoverArkUIBuilderChains(in))
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarNestedStatements(t *testing.T) {
	in := []Stmt{
		&If{
			Cond: varExpr("$acc0"),
			Then: []Stmt{
				arkUIStep("Row", "create"),
				arkUIStep("Row", "pop"),
			},
			Else: []Stmt{
				arkUIStep("Image", "create", stringExpr("icon.png")),
				arkUIStep("Image", "width", intExpr(24)),
				arkUIStep("Image", "pop"),
			},
		},
	}
	got := StmtsToString(recoverArkUIBuilderChains(in))
	want := "if ($acc0) {\n" +
		"  Row();\n" +
		"} else {\n" +
		"  Image(\"icon.png\").width(24);\n" +
		"}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarDropsPopAndKeepsFollowing(t *testing.T) {
	in := []Stmt{
		arkUIStep("Text", "create", stringExpr("a")),
		arkUIStep("Text", "fontSize", intExpr(10)),
		arkUIStep("Text", "pop"),
		&Return{},
	}
	got := StmtsToString(recoverArkUIBuilderChains(in))
	want := "Text(\"a\").fontSize(10);\nreturn;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarTwoAdjacentChains(t *testing.T) {
	in := []Stmt{
		arkUIStep("Text", "create", stringExpr("a")),
		arkUIStep("Text", "pop"),
		arkUIStep("Button", "createWithLabel", stringExpr("b")),
		arkUIStep("Button", "width", intExpr(10)),
		arkUIStep("Button", "pop"),
	}
	got := StmtsToString(recoverArkUIBuilderChains(in))
	want := "Text(\"a\");\nButton(\"b\").width(10);\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestArkUISugarLetCreateUnchanged(t *testing.T) {
	in := []Stmt{
		&Let{Name: "$t1", Value: &Call{
			Callee: &Prop{Obj: varExpr("Text"), Name: "create"},
			Args:   []Expr{stringExpr("a")},
		}, Decl: true},
		arkUIStep("$t1", "fontSize", intExpr(12)),
		arkUIStep("Text", "pop"),
	}
	want := StmtsToString(in)
	got := StmtsToString(recoverArkUIBuilderChains(in))
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}
