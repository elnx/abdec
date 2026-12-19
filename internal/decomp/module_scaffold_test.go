package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func renderStmtList(stmts []Stmt) string {
	var b strings.Builder
	for _, s := range stmts {
		s.writeStmt(&b, 0)
	}
	return b.String()
}

func perfTempGuardStmt(name string, idx int64, withStates bool) (Stmt, Stmt) {
	let := &Let{Name: name, Decl: true, Value: &Index{Obj: varExpr("$perfTracers"), Idx: intExpr(idx)}}
	args := []Expr{varExpr("a0"), varExpr("a1"), varExpr("a2")}
	if withStates {
		args = append(args, varExpr("$perfTraceStates"))
	}
	then := []Stmt{&ExprStmt{Value: &Call{Callee: varExpr(name), Args: args}}}
	if withStates {
		then = append(then, &Return{Value: undefinedExpr()})
	}
	guard := &If{
		Cond: &Bin{Op: "!==", L: undefinedExpr(), R: varExpr(name)},
		Then: then,
	}
	return let, guard
}

func TestModuleMainCleanupStripsPerfScaffoldAndResourceRef(t *testing.T) {
	c := &abc.Class{ID: 200, Name: "Widget"}
	main := &abc.Method{ID: 201, ClassID: 200, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{main}
	let0, guard0 := perfTempGuardStmt("$t0", 11, true)
	_, tailGuard := perfTempGuardStmt("$t0", 12, false)
	// The tail guard uses a direct indexed tracer call rather than the temp.
	tailGuard = &If{
		Cond: &Bin{Op: "!==", L: undefinedExpr(), R: &Index{Obj: varExpr("$perfTracers"), Idx: intExpr(12)}},
		Then: []Stmt{&ExprStmt{Value: &Call{
			Callee: &Index{Obj: varExpr("$perfTracers"), Idx: intExpr(12)},
			Args:   []Expr{varExpr("a0"), varExpr("a1"), varExpr("a2")},
		}}},
	}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		main: {
			let0,
			guard0,
			&Assign{Target: &Index{Obj: varExpr("$perfTargetClasses"), Idx: intExpr(20)}, Value: varExpr("Widget")},
			&Let{Name: "v", Decl: true, Value: &Call{
				Callee: varExpr("$perfTraceResourceRef"),
				Args: []Expr{&ObjectLit{Fields: []ObjectField{
					{Key: "id", Value: intExpr(1)},
				}}},
			}},
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect"), Args: []Expr{varExpr("v")}}},
			tailGuard,
			&Return{Value: undefinedExpr()},
		},
	})
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain with user side effect was suppressed")
	}
	e := cache.get(f, main)
	text := renderStmtList(e.res.Stmts)
	for _, bad := range []string{"$perfTracers", "$perfTargetClasses", "$perfTraceStates", "$perfTraceResourceRef"} {
		if strings.Contains(text, bad) {
			t.Fatalf("perf scaffold %q remained:\n%s", bad, text)
		}
	}
	if !strings.Contains(text, "sideEffect(v);") || !strings.Contains(text, "let v = { id: 1 };") {
		t.Fatalf("user module work or resource literal lost:\n%s", text)
	}
}

func TestModuleMainCleanupKeepsDeclarationForReusedPerfTemp(t *testing.T) {
	c := &abc.Class{ID: 205, Name: "Widget"}
	main := &abc.Method{ID: 206, ClassID: 205, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{main}
	let0, guard0 := perfTempGuardStmt("$t0", 7, true)
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		main: {
			let0,
			guard0,
			&Assign{Target: varExpr("$t0"), Value: stringExpr("reused")},
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect"), Args: []Expr{varExpr("$t0")}}},
			&Return{Value: undefinedExpr()},
		},
	})
	suppressModuleMainExtra(f, c, cache)
	text := renderStmtList(cache.get(f, main).res.Stmts)
	if strings.Contains(text, "$perfTracers") || strings.Contains(text, "$perfTraceStates") {
		t.Fatalf("perf scaffolding remained:\n%s", text)
	}
	if !strings.Contains(text, "let $t0;") || !strings.Contains(text, `$t0 = "reused";`) {
		t.Fatalf("reused perf temp declaration was not preserved:\n%s", text)
	}
}

func TestModuleMainCleanupIgnoresShadowedArrowTemporary(t *testing.T) {
	c := &abc.Class{ID: 210, Name: "Widget"}
	ctor := &abc.Method{ID: 211, ClassID: 210, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	si := &abc.Method{ID: 212, ClassID: 210, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 213, ClassID: 210, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor, si, main}
	let0, guard0 := perfTempGuardStmt("$t0", 5, true)
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		ctor: {&Return{Value: varExpr("this")}},
		si: {
			&Let{Name: "$t0", Decl: true, Value: &New{Callee: varExpr("Foo")}},
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect"), Args: []Expr{varExpr("$t0")}}},
			&Return{Value: undefinedExpr()},
		},
		main: {
			let0,
			guard0,
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"}, Args: []Expr{varExpr("Widget")}}},
			&Return{Value: undefinedExpr()},
		},
	})
	prepareModuleStaticInitializers(f, c, main, cache)
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain with complex static initializer was suppressed")
	}
	text := renderStmtList(cache.get(f, main).res.Stmts)
	if strings.Contains(text, "$perfTracers") || strings.Contains(text, "$perfTraceStates") {
		t.Fatalf("outer perf temp restored despite arrow-local shadowing:\n%s", text)
	}
	if !strings.Contains(text, "let $t0 = new Foo();") || !strings.Contains(text, "sideEffect($t0);") {
		t.Fatalf("static initializer closure body lost:\n%s", text)
	}
}

func TestModuleMainCleanupDropsDeadPerfTargetBaseAssign(t *testing.T) {
	c := &abc.Class{ID: 220, Name: "Widget"}
	main := &abc.Method{ID: 221, ClassID: 220, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		main: {
			&Let{Name: "v1", Decl: true, Value: undefinedExpr()},
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect"), Args: []Expr{varExpr("v1")}}},
			&Assign{Target: varExpr("v1"), Value: varExpr("$perfTargetClasses")},
			&Return{Value: undefinedExpr()},
		},
	})
	suppressModuleMainExtra(f, c, cache)
	text := renderStmtList(cache.get(f, main).res.Stmts)
	if strings.Contains(text, "$perfTargetClasses") {
		t.Fatalf("dead perfTargetClasses base assignment remained:\n%s", text)
	}
	if !strings.Contains(text, "sideEffect(v1);") {
		t.Fatalf("earlier user code was removed:\n%s", text)
	}
}

func TestModuleStaticInitComplexConditionalClosure(t *testing.T) {
	c := &abc.Class{ID: 230, Name: "Widget"}
	ctor := &abc.Method{ID: 231, ClassID: 230, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	si := &abc.Method{ID: 232, ClassID: 230, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 233, ClassID: 230, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor, si, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		ctor: {&Return{Value: varExpr("this")}},
		si: {
			&If{
				Cond: &Call{Callee: varExpr("shouldInit")},
				Then: []Stmt{
					&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "ready"}, Value: boolExpr(true)},
					&ExprStmt{Value: &Call{Callee: varExpr("sideEffect"), Args: []Expr{varExpr("a2")}}},
				},
			},
			&Return{Value: undefinedExpr()},
		},
		main: {
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"}, Args: []Expr{varExpr("Widget")}}},
			&ExprStmt{Value: &Call{Callee: varExpr("userWork")}},
			&Return{Value: undefinedExpr()},
		},
	})
	prepareModuleStaticInitializers(f, c, main, cache)
	text := renderStmtList(cache.get(f, main).res.Stmts)
	if strings.Contains(text, "static_initializer") {
		t.Fatalf("static_initializer wrapper remained:\n%s", text)
	}
	for _, want := range []string{"if (shouldInit())", "Widget.ready = true;", "sideEffect(Widget);", "userWork();"} {
		if !strings.Contains(text, want) {
			t.Fatalf("missing %q in:\n%s", want, text)
		}
	}
	if strings.Index(text, "Widget.ready") > strings.Index(text, "sideEffect(Widget)") {
		t.Fatalf("static initializer order changed:\n%s", text)
	}
}

func TestModuleStaticInitClosureRejectsHiddenArg(t *testing.T) {
	c := &abc.Class{ID: 240, Name: "Widget"}
	ctor := &abc.Method{ID: 241, ClassID: 240, Name: "#~@0=#Widget", Code: &abc.Code{NumArgs: 3}}
	si := &abc.Method{ID: 242, ClassID: 240, Name: "#~@0>#static_initializer", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 243, ClassID: 240, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{ctor, si, main}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		ctor: {&Return{Value: varExpr("this")}},
		si: {
			&ExprStmt{Value: &Call{Callee: varExpr("sideEffect"), Args: []Expr{varExpr("a0")}}},
			&Return{Value: undefinedExpr()},
		},
		main: {
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"}, Args: []Expr{varExpr("Widget")}}},
			&Return{Value: undefinedExpr()},
		},
	})
	prepareModuleStaticInitializers(f, c, main, cache)
	stmts := cache.get(f, main).res.Stmts
	es, ok := stmts[0].(*ExprStmt)
	if !ok {
		t.Fatalf("unexpected replacement: %#v", stmts[0])
	}
	if className, ok := staticInitializerCallClass(es.Value); !ok || className != "Widget" {
		t.Fatalf("untranslatable static initializer did not fail closed: %s", exprString(es.Value))
	}
}

func TestLegacyStaticInitializerMapping(t *testing.T) {
	c := &abc.Class{ID: 250, Name: "Legacy"}
	main := &abc.Method{ID: 251, ClassID: 250, Name: "func_main_0", Code: &abc.Code{NumArgs: 3}}
	helper := &abc.Method{ID: 252, ClassID: 250, Name: "helper", Code: &abc.Code{}}
	si1 := &abc.Method{ID: 253, ClassID: 250, Name: "static_initializer", Code: &abc.Code{NumArgs: 3}}
	si2 := &abc.Method{ID: 254, ClassID: 250, Name: "#5475115584829310352#static_initializer", Code: &abc.Code{NumArgs: 3}}
	c.Methods = []*abc.Method{main, helper, si1, si2}
	f, cache := scaffoldFixture(c, map[*abc.Method][]Stmt{
		main: {
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("Legacy"), Name: "call"}, Args: []Expr{varExpr("Legacy")}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("static_initializer"), Name: "call"}, Args: []Expr{varExpr("Legacy")}}},
			&Return{Value: undefinedExpr()},
		},
		helper: {},
		si1: {
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "flag"}, Value: boolExpr(true)},
			&Return{Value: undefinedExpr()},
		},
		si2: {
			&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "inst"}, Value: &New{Callee: varExpr("Widget")}},
			&Return{Value: undefinedExpr()},
		},
	})
	if !prepareLegacyStaticInitializers(f, c, cache) {
		t.Fatal("legacy static initializer mapping failed")
	}
	text := renderStmtList(cache.get(f, main).res.Stmts)
	if strings.Contains(text, "static_initializer") || strings.Contains(text, "Legacy.call") {
		t.Fatalf("legacy static_initializer wrapper remained:\n%s", text)
	}
	var fields strings.Builder
	renderClassFields(&fields, f, c, cache, classMethodNames(c))
	if !strings.Contains(fields.String(), "static inst: any = new Widget();") {
		t.Fatalf("legacy static initializer effect was not preserved as a field initializer:\n%s", fields.String())
	}
}

func TestPerfGuardLegacyCallRangeCountRecognized(t *testing.T) {
	b, f, c := newPerfModuleFixture(t, false)
	main := c.Methods[2]
	scope := b.literalID(scopeNamesLit(map[int]string{0: "TAG"}))
	msg := b.stringID("HelloManagerCaller")
	guard := func() []byte {
		code, jumpOff := modPerfTracerGuardPrefix(0, 5154)
		code = modConcat(code,
			modMov(3, 8), modMov(4, 9), modMov(5, 10), modMov(6, 0),
			modLda(2),
			[]byte{0x73, 5, 4, 3}, // callrange with leading count 5, arg count 4
			modLdUndefined(),
			modRet(),
		)
		target := len(code)
		code[jumpOff+1] = byte(target - jumpOff)
		return code
	}()
	code := modConcat(
		modNewLexWithName(1, scope),
		guard,
		modAssign(modLdaStr(msg), 0),
		modRetUndefined(),
	)
	main.Code.Bytes = code
	main.Code.CodeSize = uint32(len(code))

	decls, _ := moduleInitialDecls(f, c, main)
	found := false
	for _, d := range decls {
		if d.name == "TAG" {
			found = true
			if got := exprString(d.value); got != `"HelloManagerCaller"` {
				t.Fatalf("TAG value = %s", got)
			}
		}
	}
	if !found {
		t.Fatalf("module variable after callrange perf guard was not hoisted: %+v", decls)
	}
}

// TestPerfGuardCallSiteMetadataRecognized covers current compiler output where
// the leading callrange immediate is a call-site index unrelated to the
// argument count. The perf guard must still be stripped so module bindings
// stored after it stay unconditional.
func TestPerfGuardCallSiteMetadataRecognized(t *testing.T) {
	b, f, c := newPerfModuleFixture(t, false)
	main := c.Methods[2]
	scope := b.literalID(scopeNamesLit(map[int]string{0: "TAG"}))
	msg := b.stringID("HelloManagerCaller")
	guard := func() []byte {
		code, jumpOff := modPerfTracerGuardPrefix(0, 5154)
		code = modConcat(code,
			modMov(3, 8), modMov(4, 9), modMov(5, 10), modMov(6, 0),
			modLda(2),
			[]byte{0x73, 1, 4, 3}, // callrange callsite 1, arg count 4, start v3
			modLdUndefined(),
			modRet(),
		)
		target := len(code)
		code[jumpOff+1] = byte(target - jumpOff)
		return code
	}()
	code := modConcat(
		modNewLexWithName(1, scope),
		guard,
		modAssign(modLdaStr(msg), 0),
		modRetUndefined(),
	)
	main.Code.Bytes = code
	main.Code.CodeSize = uint32(len(code))

	decls, _ := moduleInitialDecls(f, c, main)
	found := false
	for _, d := range decls {
		if d.name == "TAG" {
			found = true
			if got := exprString(d.value); got != `"HelloManagerCaller"` {
				t.Fatalf("TAG value = %s", got)
			}
		}
	}
	if !found {
		t.Fatalf("module variable after callsite-indexed perf guard was not hoisted: %+v", decls)
	}
}

func TestCollectModuleNamesSeparatesImportAndLocalSlots(t *testing.T) {
	b, f, c := newPerfModuleFixture(t, false)
	main := c.Methods[2]
	tagID := b.stringID("TAG")
	code := modConcat(
		modLdExternalModuleVar(0),
		modSta(0),
		[]byte{0x7d, 0x00}, // ldlocalmodulevar 0
		modSta(1),
		lexHoleGuard(int(tagID)),
		modRetUndefined(),
	)
	main.Code.Bytes = code
	main.Code.CodeSize = uint32(len(code))
	imports := collectModuleNames(f, main)
	if imports[0] != "$perfTracers" {
		t.Fatalf("external import slot name = %q, want $perfTracers", imports[0])
	}
	locals := collectLocalModuleNames(f, main)
	if locals[0] == imports[0] {
		t.Fatal("external import and local module slots collided")
	}
}
