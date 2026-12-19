package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestNamespaceInstallerArgumentNamesCapture checks that nested class group
// methods resolve the namespace installer's argument slot to the class binding
// instead of emitting an uninitialized capture alias.
func TestNamespaceInstallerArgumentNamesCapture(t *testing.T) {
	installer := lexConcat(
		lexNewEnv(1),
		lexLda(8), // a3 with NumVRegs=5, NumArgs=4
		lexStLexVar(0, 0),
		lexDefineFunc(3), // fixture method 1
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#&@0&#Widget", code: installer, numVRegs: 5, numArgs: 4},
		lexSlotFixtureMethod{name: "#&@0~@0>#decode", code: inner, numVRegs: 5, numArgs: 4},
		lexSlotFixtureMethod{name: "#&@0~@0=#Widget", code: lexRet(), numVRegs: 1},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "Widget" {
		t.Fatalf("installer capture = %q, want Widget", got)
	}
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile nested class method: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "Widget") {
		t.Fatalf("namespace binding missing from capture read:\n%s", out)
	}
	if strings.Contains(out, "$capture") || strings.Contains(out, "$lex") {
		t.Fatalf("unresolved capture placeholder emitted:\n%s", out)
	}
}

// TestNamespaceInstallerNameRequiresClassGroup ensures an ordinary named
// function with one argument does not get its argument renamed as a namespace.
func TestNamespaceInstallerNameRequiresClassGroup(t *testing.T) {
	installer := lexConcat(
		lexNewEnv(1),
		lexLda(8),
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#&@0&#helper", code: installer, numVRegs: 5, numArgs: 4},
		lexSlotFixtureMethod{name: "#&@0~@0>#use", code: inner, numVRegs: 5, numArgs: 4},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "a3" {
		t.Fatalf("ordinary function capture = %q, want a3", got)
	}
}

// TestResolveLexAliasesNormalizesConstructorReceiverCell checks the render
// path shape `let $lex = a2; super(); $lex = this;` collapses to this.
func TestResolveLexAliasesNormalizesConstructorReceiverCell(t *testing.T) {
	d := newTestDctx()
	d.m = &abc.Method{Name: "#~@0=#Widget", Code: &abc.Code{NumVRegs: 4, NumArgs: 3}}
	d.decls["$lex1_0"] = true
	d.need["$lex1_0"] = true
	d.stmts = []Stmt{
		&Let{Name: "$lex1_0", Decl: true, Value: varExpr("a2")},
		&ExprStmt{Value: &Call{Callee: varExpr("super")}},
		&Assign{Target: varExpr("$lex1_0"), Value: varExpr("this")},
		&Assign{Target: propExpr("$lex1_0", "x"), Value: intExpr(1)},
		&Return{Value: varExpr("$lex1_0")},
	}
	got := StmtsToString(resolveLexAliases(d))
	if strings.Contains(got, "$lex") {
		t.Fatalf("receiver cell leaked:\n%s", got)
	}
	for _, want := range []string{"this.x = 1;", "return this;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if d.decls["$lex1_0"] || d.need["$lex1_0"] {
		t.Fatalf("dropped receiver cell stayed declared: decls=%v need=%v", d.decls, d.need)
	}
}

// TestResolveLexAliasesPropagatesModuleBinding checks a proven module/global
// alias cell is dropped when dead and substituted when read.
func TestResolveLexAliasesPropagatesModuleBinding(t *testing.T) {
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: lexRet(), numVRegs: 2},
	)
	lexAttachTestModule(t, f, c)
	d := newTestDctx()
	d.f, d.m = f, c.Methods[0]
	d.decls["$lex0_0"] = true
	d.decls["$lex0_1"] = true
	d.need["$lex0_0"] = true
	d.need["$lex0_1"] = true
	d.stmts = []Stmt{
		&Let{Name: "$lex0_0", Decl: true},
		&Assign{Target: varExpr("$lex0_0"), Value: varExpr("ns")},
		&Let{Name: "$lex0_1", Decl: true},
		&Assign{Target: varExpr("$lex0_1"), Value: varExpr("ns")},
		&Return{Value: &Prop{Obj: varExpr("$lex0_1"), Name: "Reader"}},
	}
	got := StmtsToString(resolveLexAliases(d))
	if strings.Contains(got, "$lex") {
		t.Fatalf("module alias cell leaked:\n%s", got)
	}
	if !strings.Contains(got, "return ns.Reader;") {
		t.Fatalf("module alias read was not propagated:\n%s", got)
	}
	if d.decls["$lex0_0"] || d.decls["$lex0_1"] || d.need["$lex0_0"] || d.need["$lex0_1"] {
		t.Fatalf("dropped alias cells stayed declared: decls=%v need=%v", d.decls, d.need)
	}
}

// TestResolveLexAliasesKeepsMutableCell checks a genuinely mutable cell is
// preserved.
func TestResolveLexAliasesKeepsMutableCell(t *testing.T) {
	d := newTestDctx()
	d.stmts = []Stmt{
		&Let{Name: "$lex1_0", Decl: true},
		&Assign{Target: varExpr("$lex1_0"), Value: varExpr("a3")},
		&Assign{Target: varExpr("$lex1_0"), Value: varExpr("a4")},
		&Return{Value: &Prop{Obj: varExpr("$lex1_0"), Name: "x"}},
	}
	got := StmtsToString(resolveLexAliases(d))
	if !strings.Contains(got, "$lex1_0") {
		t.Fatalf("mutable lexical cell was removed:\n%s", got)
	}
}

// TestResolveLexAliasesModuleLexicalBinding covers a file-scope lexical
// binding recovered from the func_main_0 capture frame.
func TestResolveLexAliasesModuleLexicalBinding(t *testing.T) {
	main := lexConcat(
		lexNewEnv(1),
		lexLda(0),
		lexStLexVar(0, 0),
		lexDefineFunc(3), // fixture method 1
		lexRet(),
	)
	use := lexConcat(
		lexLdLexVar(0, 0),
		lexSta(0),
		lexHoleGuard(0), // string id 0: "captured"
		lexLda(0),
		lexRet(),
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: main, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@0>#use", code: use, numVRegs: 2},
	)
	d := newTestDctx()
	d.f, d.m = f, c.Methods[1]
	d.decls["$lex0_0"] = true
	d.need["$lex0_0"] = true
	d.stmts = []Stmt{
		&Let{Name: "$lex0_0", Decl: true},
		&Assign{Target: varExpr("$lex0_0"), Value: varExpr("captured")},
		&Return{Value: &Prop{Obj: varExpr("$lex0_0"), Name: "value"}},
	}
	got := StmtsToString(resolveLexAliases(d))
	if strings.Contains(got, "$lex") || !strings.Contains(got, "return captured.value;") {
		t.Fatalf("module lexical alias was not propagated:\n%s", got)
	}
}
