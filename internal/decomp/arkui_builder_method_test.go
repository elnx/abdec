package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func arkuiObserveArrowStmt(comp string, body ...Stmt) Stmt {
	stmts := append([]Stmt(nil), body...)
	stmts = append(stmts, &Return{})
	return &ExprStmt{Value: &Call{
		Callee: &Prop{Obj: varExpr("this"), Name: arkuiObserveComponentCall},
		Args: []Expr{
			&Arrow{Params: []string{"arg0", "arg1"}, Body: stmts},
			varExpr(comp),
		},
	}}
}

func TestArkUIBuilderMethodRecoveryPreservesRawAndAddsBuilderDecorator(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	section := &abc.Method{ID: 0x23, Name: "buildSection"}
	plain := &abc.Method{ID: 0x24, Name: "helper"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col, section, plain}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			&Return{},
		},
		section.Name: {
			&Let{Name: "marker", Decl: true, Value: &Call{Callee: varExpr("compute")}},
			arkuiObserveArrowStmt("Row",
				arkUIStep("Row", "create"),
				arkUIStep("Row", "width", stringExpr("100%")),
			),
			arkuiCmpPop("Row"),
			&ExprStmt{Value: &Call{Callee: varExpr("log"), Args: []Expr{stringExpr("done")}}},
			&Return{},
		},
		plain.Name: {
			&ExprStmt{Value: &Call{Callee: varExpr("helperCall")}},
			&Return{},
		},
	})
	if strings.Contains(out, "observeComponentCreation2") {
		t.Fatalf("builder method stream was not recovered:\n%s", out)
	}
	if !strings.Contains(out, "@Builder\n  buildSection(") {
		t.Fatalf("recovered builder method missing @Builder decorator:\n%s", out)
	}
	if strings.Contains(out, "@Builder\n  helper(") {
		t.Fatalf("@Builder was added without component-stream evidence:\n%s", out)
	}
	pre := strings.Index(out, "let marker = compute();")
	comp := strings.Index(out, `Row().width("100%")`)
	post := strings.Index(out, `log("done");`)
	if pre < 0 || comp < 0 || post < 0 || !(pre < comp && comp < post) {
		t.Fatalf("preamble/component/raw statements lost order (%d,%d,%d):\n%s", pre, comp, post, out)
	}
}

func TestArkUIBuilderMethodFailsClosedOnUnknownLambdaShape(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3"}
	broken := &abc.Method{ID: 0x23, Name: "brokenBuilder"}
	out := arkuiRenderFixture(t, []*abc.Method{initial, col, broken}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			&Return{},
		},
		broken.Name: {
			&Let{Name: "marker", Decl: true, Value: &Call{Callee: varExpr("compute")}},
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("this"), Name: arkuiObserveComponentCall},
				Args: []Expr{
					&Arrow{Params: []string{"arg0"}, Body: []Stmt{&Return{Value: varExpr("opaque")}}},
					varExpr("Row"),
				},
			}},
			&ExprStmt{Value: &Call{Callee: varExpr("after"), Args: []Expr{stringExpr("keep")}}},
			&Return{},
		},
	})
	if !strings.Contains(out, "brokenBuilder(") || strings.Contains(out, "@Builder\n  brokenBuilder(") {
		t.Fatalf("unrecognized builder shape was not left undecorated:\n%s", out)
	}
	pre := strings.Index(out, "let marker = compute();")
	obs := strings.Index(out, "this.observeComponentCreation2(")
	post := strings.Index(out, `after("keep");`)
	if pre < 0 || obs < 0 || post < 0 || !(pre < obs && obs < post) {
		t.Fatalf("fail-closed builder body lost raw statement order (%d,%d,%d):\n%s", pre, obs, post, out)
	}
}

func TestArkUIBuilderTopLevelFunctionRecovery(t *testing.T) {
	fn := &abc.Method{ID: 0x21, Name: "#*#buildThing", Code: &abc.Code{}}
	broken := &abc.Method{ID: 0x22, Name: "#*#brokenThing", Code: &abc.Code{}}
	main := &abc.Method{ID: 0x23, Name: "func_main_0", Code: &abc.Code{}}
	c := &abc.Class{
		ID:         0x100,
		Name:       "util",
		Descriptor: "L&entry/src/main/ets/util/util&;",
		Methods:    []*abc.Method{fn, broken, main},
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{c},
		ClassByID: map[uint32]*abc.Class{c.ID: c},
	}
	cache := newMethodCache()
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	cache.m[fn] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Let{Name: "$capture_a4", Decl: true, Type: "any"},
		&Assign{Target: varExpr("$capture_a4"), Value: varExpr("a4")},
		&Let{Name: "marker", Decl: true, Value: &Call{Callee: varExpr("compute")}},
		arkuiObserveArrowStmt("Row",
			arkUIStep("Row", "create"),
			arkUIStep("Row", "width", stringExpr("100%")),
		),
		arkuiCmpPop("Row"),
		&ExprStmt{Value: &Call{Callee: varExpr("log"), Args: []Expr{stringExpr("done")}}},
		&Return{},
	}}}
	cache.m[broken] = &methodEntry{res: &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("this"), Name: arkuiObserveComponentCall},
			Args: []Expr{
				&Arrow{Params: []string{"arg0"}, Body: []Stmt{&Return{Value: varExpr("opaque")}}},
				varExpr("Row"),
			},
		}},
		&Return{},
	}}}
	cache.m[main] = &methodEntry{res: &Result{}}
	layout := buildModuleLayout(c, nil)
	if layout.failSafe {
		t.Fatal("top-level builder fixture unexpectedly fell back")
	}
	var out strings.Builder
	renderModuleLayout(&out, f, c, layout, map[string]int{}, cache, &groupBuild{}, map[string]bool{"buildThing": true}, map[string]bool{})
	text := out.String()
	if !strings.Contains(text, "export function buildThing(...args: any[]): void {\n") {
		t.Fatalf("missing recovered top-level builder function:\n%s", text)
	}
	brokenAt := strings.Index(text, "function brokenThing(")
	if brokenAt < 0 {
		t.Fatalf("fail-closed top-level function was dropped:\n%s", text)
	}
	if strings.Contains(text[:brokenAt], "observeComponentCreation2") {
		t.Fatalf("top-level builder stream was not recovered:\n%s", text)
	}
	if !strings.Contains(text, "let $capture_a4: any;") {
		t.Fatalf("capture declaration in builder preamble was dropped:\n%s", text)
	}
	pre := strings.Index(text, "let marker = compute();")
	comp := strings.Index(text, `Row().width("100%")`)
	post := strings.Index(text, `log("done");`)
	if pre < 0 || comp < 0 || post < 0 || !(pre < comp && comp < post) {
		t.Fatalf("top-level builder preamble/component/raw order lost (%d,%d,%d):\n%s", pre, comp, post, text)
	}
	if !strings.Contains(text, "function brokenThing(...args: any[]): void {\n") {
		t.Fatalf("fail-closed top-level function was dropped:\n%s", text)
	}
	if !strings.Contains(text[brokenAt:], "observeComponentCreation2(") {
		t.Fatalf("unrecognized top-level builder shape was not preserved raw:\n%s", text)
	}
}
