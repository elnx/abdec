package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const forOfFixturePath = "../../testdata/control_flow.abc"

// decompileForOfFixture decompiles one method from the control-flow fixture.
func decompileForOfFixture(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(forOfFixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name != name {
				continue
			}
			res, err := Method(f, m)
			if err != nil {
				t.Fatalf("decompile %s: %v", name, err)
			}
			return StmtsToString(res.Stmts)
		}
	}
	t.Fatalf("method %s not found", name)
	return ""
}

func TestForOfIteratorRecovery(t *testing.T) {
	got := decompileForOfFixture(t, "#*#each")
	// The element register carries the debug name v, so the loop body variable
	// must be a fresh name to stay distinct from it.
	if !strings.Contains(got, "for (const v1 of a3) {") {
		t.Fatalf("for-of not recovered:\n%s", got)
	}
	if !strings.Contains(got, "s = v1 + s;") {
		t.Fatalf("loop body lost:\n%s", got)
	}
	for _, bad := range []string{"getiterator", "getpropiterator", "getnextpropname", ".call(", ".done", ".next"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q in:\n%s", bad, got)
		}
	}
	if strings.Contains(got, "while (") {
		t.Fatalf("iterator loop kept while shape:\n%s", got)
	}
}

func TestForInRecovery(t *testing.T) {
	got := decompileForOfFixture(t, "#*#keys")
	if !strings.Contains(got, "for (const $t1 in a3) {") {
		t.Fatalf("for-in not recovered:\n%s", got)
	}
	if !strings.Contains(got, "s = a3[$t1] + s;") {
		t.Fatalf("loop body lost:\n%s", got)
	}
	for _, bad := range []string{"getpropiterator", "getnextpropname", "while (true)"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q in:\n%s", bad, got)
		}
	}
}

func TestForOfLeavesClassicLoop(t *testing.T) {
	got := decompileForOfFixture(t, "#*#sum")
	if strings.Contains(got, "for (const ") {
		t.Fatalf("classic loop rewritten as for-of/for-in:\n%s", got)
	}
}

// forOfSyntheticIteratorBody builds the iterator protocol around a body that
// also contains a user try statement.
func forOfSyntheticIteratorBody() []Stmt {
	call := &Call{
		Callee: &Prop{Obj: varExpr("$n"), Name: "call"},
		Args:   []Expr{varExpr("$it")},
	}
	return []Stmt{
		&Let{Name: "$r", Value: call, Decl: true},
		&If{
			Cond: &Un{Op: "!!", X: &Prop{Obj: varExpr("$r"), Name: "done"}},
			Then: []Stmt{&Break{}},
		},
		&Try{Body: []Stmt{&Assign{Target: varExpr("real"), Value: &Const{Text: "1"}}}},
		&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")},
		},
		&Assign{Target: varExpr("spill"), Value: varExpr("$r")},
	}
}

func TestForOfKeepsRealStatementsInCloseNoise(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Comment{Text: "unsupported getiterator at 0x1"},
		&Let{Name: "$it", Value: &Raw{Text: "getiterator(xs, 0)"}, Decl: true},
		&Let{Name: "$n", Value: &Prop{Obj: varExpr("$it"), Name: "next"}, Decl: true},
	}}
	st := &While{Body: forOfSyntheticIteratorBody()}
	out := d.recoverForOf(st)
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != "xs" {
		t.Fatalf("iterable = %s, want xs", got)
	}
	body := StmtsToString(loop.Body)
	if !strings.Contains(body, "real = 1;") {
		t.Fatalf("user statement inside close noise dropped:\n%s", body)
	}
	if !strings.Contains(body, "acc = v + acc;") {
		t.Fatalf("value extraction not rewritten:\n%s", body)
	}
	if strings.Contains(body, "$r") || strings.Contains(body, "$it") || strings.Contains(body, "$n") {
		t.Fatalf("protocol temporaries leaked into body:\n%s", body)
	}
	if strings.Contains(body, "spill =") {
		t.Fatalf("dead backedge spill kept:\n%s", body)
	}
}

func TestForOfRejectsUnsafeSetupTry(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Try{
			Body: []Stmt{
				&Let{Name: "$it", Value: &Raw{Text: "getiterator(xs, 0)"}, Decl: true},
				&Assign{Target: varExpr("real"), Value: &Const{Text: "1"}},
			},
			Catches: []Catch{{
				Type:  "any",
				Param: "$exception",
				Body:  []Stmt{&Throw{Value: varExpr("$exception")}},
			}},
		},
		&Let{Name: "$n", Value: &Prop{Obj: varExpr("$it"), Name: "next"}, Decl: true},
	}}
	st := &While{Body: forOfSyntheticIteratorBody()}
	if got := d.recoverForOf(st); got != st {
		t.Fatalf("unsafe setup try was rewritten: %T", got)
	}
	if len(d.stmts) != 2 {
		t.Fatalf("setup statements mutated: %d", len(d.stmts))
	}
}

func TestForOfRejectsGenericWhileTrue(t *testing.T) {
	d := &dctx{}
	st := &While{Body: forOfSyntheticIteratorBody()}
	if got := d.recoverForOf(st); got != st {
		t.Fatalf("generic while(true) was rewritten: %T", got)
	}
	if len(d.stmts) != 0 {
		t.Fatalf("generic while(true) mutated statements: %d", len(d.stmts))
	}
}

func forOfDirectNextBody(call *Call, resultName string) []Stmt {
	return []Stmt{
		&Let{Name: resultName, Value: call, Decl: true},
		&If{
			Cond: &Un{Op: "!!", X: &Prop{Obj: varExpr(resultName), Name: "done"}},
			Then: []Stmt{&Break{}},
		},
		&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr(resultName), Name: "value"}, R: varExpr("acc")},
		},
	}
}

func checkForOfRecovered(t *testing.T, out Stmt, wantIterable string) *ForOf {
	t.Helper()
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != wantIterable {
		t.Fatalf("iterable = %s, want %s", got, wantIterable)
	}
	body := StmtsToString(loop.Body)
	if !strings.Contains(body, "acc = v + acc;") {
		t.Fatalf("value extraction not rewritten:\n%s", body)
	}
	for _, bad := range []string{"getiterator", "getIterator", "$t", ".next", ".call", ".done"} {
		if strings.Contains(body, bad) {
			t.Fatalf("protocol leftover %q in body:\n%s", bad, body)
		}
	}
	return loop
}

func TestForOfDirectNextShapeA(t *testing.T) {
	call := &Call{Callee: &Prop{Obj: &Raw{Text: "getiterator(xs, 0)"}, Name: "next"}}
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$t0", Value: &Raw{Text: "getiterator(xs, 0)"}, Decl: true},
		&Let{Name: "v3", Decl: true},
	}}
	st := &While{Body: forOfDirectNextBody(call, "$t1")}
	out := d.recoverForOf(st)
	checkForOfRecovered(t, out, "xs")
	if len(d.stmts) != 1 {
		t.Fatalf("expected setup removed and declaration kept, got %d statements:\n%s", len(d.stmts), StmtsToString(d.stmts))
	}
	if _, ok := d.stmts[0].(*Let); !ok {
		t.Fatalf("wrong statement kept: %T", d.stmts[0])
	}
}

func TestForOfDirectNextShapeBOneArgCapitalized(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	st := &While{Body: forOfDirectNextBody(call, "$r")}
	out := d.recoverForOf(st)
	checkForOfRecovered(t, out, "xs")
	if len(d.stmts) != 0 {
		t.Fatalf("setup binding not removed:\n%s", StmtsToString(d.stmts))
	}
}

func TestForOfDirectNextIteratorInsideLoop(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$keep", Value: &Raw{Text: "getiterator(other, 0)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	body := append([]Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}, forOfDirectNextBody(call, "$r")...)
	st := &While{Body: body}
	out := d.recoverForOf(st)
	checkForOfRecovered(t, out, "xs")
	if len(d.stmts) != 1 || exprString(d.stmts[0].(*Let).Value) != "getiterator(other, 0)" {
		t.Fatalf("unrelated setup statement changed:\n%s", StmtsToString(d.stmts))
	}
}

func TestForOfDirectNextRawInsideLoopNoSetup(t *testing.T) {
	d := &dctx{}
	call := &Call{Callee: &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"}}
	st := &While{Body: forOfDirectNextBody(call, "$r")}
	out := d.recoverForOf(st)
	checkForOfRecovered(t, out, "xs")
	if len(d.stmts) != 0 {
		t.Fatalf("unexpected setup mutation:\n%s", StmtsToString(d.stmts))
	}
}

func TestForOfRefusesLeftoverProtocolCall(t *testing.T) {
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}}
	body := forOfDirectNextBody(call, "$r")
	body = append(body, &ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("obj"), Name: "next"}}})
	st := &While{Body: body}
	if got := d.recoverForOf(st); got != st {
		t.Fatalf("loop with leftover .next was rewritten: %T", got)
	}
	if len(d.stmts) != 1 {
		t.Fatalf("setup statement mutated on refusal: %d", len(d.stmts))
	}
}

func TestForInCapitalizedHelpers(t *testing.T) {
	d := &dctx{}
	body := []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getPropIterator(obj)"}, Decl: true},
		&Let{Name: "$k", Value: &Raw{Text: "getNextPropName($it)"}, Decl: true},
		&If{
			Cond: &Bin{Op: "==", L: &Const{Text: "undefined"}, R: varExpr("$k")},
			Then: []Stmt{&Break{}},
		},
		&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Index{Obj: varExpr("obj"), Idx: varExpr("$k")}, R: varExpr("acc")},
		},
	}
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok || !loop.Key {
		t.Fatalf("for-in not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != "obj" {
		t.Fatalf("for-in iterable = %s, want obj", got)
	}
	if got := StmtsToString(loop.Body); !strings.Contains(got, "acc = obj[$k] + acc;") {
		t.Fatalf("for-in body lost:\n%s", got)
	}
}

func forOfCloseHandlerBody(closeReceiver string) []Stmt {
	return []Stmt{
		&Comment{Text: "unstructured conditional jump: if (!!false) goto block 15"},
		&Try{
			Body: []Stmt{
				&Comment{Text: "unstructured conditional jump: if (undefined == " + closeReceiver + ".return) goto block 15"},
				&Let{
					Name:  "$close",
					Value: &Call{Callee: &Prop{Obj: varExpr(closeReceiver), Name: "return"}},
				},
			},
			Catches: []Catch{{Type: "any", Param: "$exception"}},
		},
		&Throw{Value: varExpr("$exception")},
		&Throw{Value: varExpr("$exception")},
	}
}

func TestForOfKeepsUserTryCatch(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getiterator(xs, 0)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	userTry := &Try{
		Body: []Stmt{&Let{
			Name:  "$t1",
			Value: &Call{Callee: &Prop{Obj: &Prop{Obj: varExpr("$r"), Name: "value"}, Name: "run"}},
		}},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body: []Stmt{
				&Let{Name: "$t2", Value: &Call{Callee: &Prop{Obj: varExpr("obj"), Name: "return"}}},
				&Throw{Value: varExpr("$exception")},
			},
		}},
	}
	body := append(forOfDirectNextBody(call, "$r"), userTry)
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	got := StmtsToString(loop.Body)
	if !strings.Contains(got, "try {") || !strings.Contains(got, "obj.return();") {
		t.Fatalf("user try/catch was dropped:\n%s", got)
	}

	// A close call on a compiler temporary does not make a handler protocol
	// when the same handler also calls .return() on a user object.
	closeWithUser := &Try{
		Body: []Stmt{&Let{Name: "$t1", Value: &Call{Callee: &Prop{Obj: &Prop{Obj: varExpr("$r2"), Name: "value"}, Name: "run"}}}},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body: append(forOfCloseHandlerBody("$t0"),
				&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("obj"), Name: "return"}}}),
		}},
	}
	directCall := &Call{Callee: &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"}}
	body = append(forOfDirectNextBody(directCall, "$r2"), closeWithUser)
	d2 := &dctx{}
	out = d2.recoverForOf(&While{Body: body})
	loop, ok = out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	got = StmtsToString(loop.Body)
	if !strings.Contains(got, "try {") || !strings.Contains(got, "obj.return();") {
		t.Fatalf("try with user .return() was unwrapped:\n%s", got)
	}
}

func TestForOfUnwrapsPureCloseTry(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Comment{Text: "unsupported getiterator at 0x1"},
		&Let{Name: "$it", Value: &Raw{Text: "getiterator(xs, 0)"}, Decl: true},
		&Let{Name: "$n", Value: &Prop{Obj: varExpr("$it"), Name: "next"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$n"), Name: "call"}, Args: []Expr{varExpr("$it")}}
	userTry := &Try{
		Body: []Stmt{
			&If{
				Cond: &Un{Op: "!", X: &Bin{Op: "instanceof", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("T")}},
				Then: []Stmt{&Continue{}},
			},
			&If{Cond: varExpr("stop"), Then: []Stmt{&Break{}}},
			&If{Cond: varExpr("done"), Then: []Stmt{&Return{Value: &Prop{Obj: varExpr("$r"), Name: "value"}}}},
			&Let{
				Name:  "$t2",
				Value: &Call{Callee: &Prop{Obj: &Prop{Obj: varExpr("$r"), Name: "value"}, Name: "run"}},
			},
		},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body:  forOfCloseHandlerBody("$it"),
		}},
	}
	body := []Stmt{
		&Let{Name: "$r", Value: call, Decl: true},
		&If{Cond: &Un{Op: "!!", X: &Prop{Obj: varExpr("$r"), Name: "done"}}, Then: []Stmt{&Break{}}},
		userTry,
	}
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != "xs" {
		t.Fatalf("iterable = %s, want xs", got)
	}
	got := StmtsToString(loop.Body)
	for _, want := range []string{"continue;", "break;", "return v;", "v.run();"} {
		if !strings.Contains(got, want) {
			t.Fatalf("body missing %q:\n%s", want, got)
		}
	}
	for _, bad := range []string{"try {", "unstructured", "$it", "$n", "$r"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q in body:\n%s", bad, got)
		}
	}
}

func TestForOfCloseTryTempAliasAndRethrowPatterns(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getiterator(xs, 0)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	closeBody := []Stmt{
		&Comment{Text: "unstructured conditional jump: if (!!false) goto block 12"},
		&Try{
			Body: []Stmt{
				&Let{Name: "$c", Value: &Call{Callee: &Prop{Obj: varExpr("v7"), Name: "return"}}},
			},
			Catches: []Catch{{
				Type:  "any",
				Param: "$exception",
				Body: []Stmt{
					&If{
						Cond: &Bin{Op: "!=", L: varExpr("$exception"), R: &Const{Text: "undefined"}},
						Then: []Stmt{&Throw{Value: varExpr("$exception")}},
					},
					&Throw{Value: &Prop{Obj: &Raw{Text: "getIterator($t8)"}, Name: "next"}},
				},
			}},
		},
		&Throw{Value: varExpr("v3")},
		&Throw{Value: varExpr("$exception")},
	}
	userTry := &Try{
		Body: []Stmt{&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")},
		}},
		Catches: []Catch{{Type: "any", Param: "$exception", Body: closeBody}},
	}
	body := append(forOfDirectNextBody(call, "$r"), userTry)
	// The decompiler materializes the iterator temp into v7 at the backedge.
	body = append(body, &Assign{Target: varExpr("v7"), Value: varExpr("$it")})
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	got := StmtsToString(loop.Body)
	if !strings.Contains(got, "acc = v + acc;") {
		t.Fatalf("body lost:\n%s", got)
	}
	if strings.Contains(got, "try {") || strings.Contains(got, "unstructured") || strings.Contains(got, "v7 =") {
		t.Fatalf("protocol noise kept:\n%s", got)
	}
}

func TestForInUnwrapsPureCloseTry(t *testing.T) {
	d := &dctx{}
	body := []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getPropIterator(obj)"}, Decl: true},
		&Let{Name: "$k", Value: &Raw{Text: "getNextPropName($it)"}, Decl: true},
		&If{
			Cond: &Bin{Op: "==", L: &Const{Text: "undefined"}, R: varExpr("$k")},
			Then: []Stmt{&Break{}},
		},
		&Try{
			Body: []Stmt{&Assign{
				Target: varExpr("acc"),
				Value:  &Bin{Op: "+", L: &Index{Obj: varExpr("obj"), Idx: varExpr("$k")}, R: varExpr("acc")},
			}},
			Catches: []Catch{{
				Type:  "any",
				Param: "$exception",
				Body:  []Stmt{&Let{Name: "$c", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "return"}}}},
			}},
		},
	}
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok || !loop.Key {
		t.Fatalf("for-in not recovered: %T", out)
	}
	got := StmtsToString(loop.Body)
	if !strings.Contains(got, "acc = obj[$k] + acc;") {
		t.Fatalf("for-in body lost:\n%s", got)
	}
	if strings.Contains(got, "try {") || strings.Contains(got, "$exception") {
		t.Fatalf("close try kept in for-in body:\n%s", got)
	}
}

func TestForOfProtocolDiscoversNestedTempAliases(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: varExpr("flag"),
			Then: []Stmt{
				&Try{
					Body: []Stmt{
						&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}},
						&Assign{Target: varExpr("v10"), Value: varExpr("$it")},
					},
					Catches: []Catch{{
						Param: "$exception",
						Body: []Stmt{
							&Assign{Target: varExpr("v11"), Value: varExpr("v10")},
						},
					}},
				},
				&Let{Name: "v12", Value: &Raw{Text: "getIterator(xs)"}},
			},
		},
		&Let{Name: "user", Value: &Call{Callee: varExpr("compute")}},
		&Assign{Target: varExpr("v99"), Value: varExpr("user")},
	}
	proto := newForOfProtocol(stmts)
	for _, name := range []string{"$it", "v10", "v11", "v12"} {
		if !proto.tempName(name) {
			t.Fatalf("%s was not discovered as a protocol temporary", name)
		}
	}
	for _, name := range []string{"user", "v99"} {
		if proto.tempName(name) {
			t.Fatalf("user variable %s was mistaken for a protocol temporary", name)
		}
	}
}

func TestForOfUnwrapsNestedCloseHandlerWithShadowedCatch(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	userTry := &Try{
		Body: []Stmt{
			&Try{
				Body: []Stmt{&Let{Name: "$v", Value: &Call{Callee: &Prop{Obj: varExpr("x"), Name: "get"}}}},
				Catches: []Catch{{
					Param: "$exception",
					Body:  []Stmt{&Throw{Value: varExpr("$exception")}},
				}},
			},
			&Assign{
				Target: varExpr("acc"),
				Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")},
			},
		},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body:  forOfCloseHandlerBody("$it"),
		}},
	}
	body := append(forOfDirectNextBody(call, "$r"), userTry)
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	got := StmtsToString(loop.Body)
	if !strings.Contains(got, "acc = v + acc;") {
		t.Fatalf("body lost:\n%s", got)
	}
	if !strings.Contains(got, "try {") || !strings.Contains(got, "throw $exception;") {
		t.Fatalf("user try/catch was dropped:\n%s", got)
	}
	for _, bad := range []string{"unstructured", "$it", "$close", "getIterator", ".return()"} {
		if strings.Contains(got, bad) {
			t.Fatalf("close protocol leftover %q in:\n%s", bad, got)
		}
	}
}

func TestForOfFlatLabeledContinueLoopRecovered(t *testing.T) {
	stmts := []Stmt{
		&ForOf{
			Decl:     "v",
			Iterable: varExpr("outer"),
			Body: []Stmt{
				&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
				&Label{Name: "$L10"},
				&Let{
					Name:  "$r",
					Value: &Call{Callee: &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"}},
					Decl:  true,
				},
				&If{
					Cond: &Un{Op: "!!", X: &Prop{Obj: varExpr("$r"), Name: "done"}},
					Then: []Stmt{&Continue{}},
				},
				&Assign{
					Target: varExpr("acc"),
					Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")},
				},
				&Comment{Text: "unstructured jump to block 10"},
				&Goto{Name: "$L10"},
			},
		},
	}
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(stmts)
	outer, ok := out[0].(*ForOf)
	if !ok || outer.Decl != "v" {
		t.Fatalf("outer loop changed: %T", out[0])
	}
	if len(outer.Body) != 1 {
		t.Fatalf("inner loop not isolated:\n%s", StmtsToString(outer.Body))
	}
	inner, ok := outer.Body[0].(*ForOf)
	if !ok {
		t.Fatalf("inner flat loop not recovered: %T\n%s", outer.Body[0], StmtsToString(outer.Body))
	}
	if got := exprString(inner.Iterable); got != "xs" {
		t.Fatalf("inner iterable = %s, want xs", got)
	}
	if inner.Decl != "v1" {
		t.Fatalf("inner element = %s, want non-colliding v1", inner.Decl)
	}
	body := StmtsToString(inner.Body)
	if !strings.Contains(body, "acc = v1 + acc;") {
		t.Fatalf("inner body lost:\n%s", body)
	}
	for _, bad := range []string{"$L10", "goto", "continue;", "$r", "$it", "unstructured"} {
		if strings.Contains(body, bad) || strings.Contains(StmtsToString(out), bad) {
			t.Fatalf("flat loop leftover %q in:\n%s", bad, StmtsToString(out))
		}
	}
}

func TestForOfStmtsDropsAfterLoopCloseProtocol(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&ForOf{
			Decl:     "v",
			Iterable: varExpr("xs"),
			Body: []Stmt{&Assign{
				Target: varExpr("acc"),
				Value:  &Bin{Op: "+", L: varExpr("v"), R: varExpr("acc")},
			}},
		},
		&Comment{Text: "unstructured conditional jump: if (!!false) goto block 18"},
		&Try{
			Body: []Stmt{
				&Comment{Text: "unstructured conditional jump: if (undefined == $it.return) goto block 18"},
				&Let{Name: "$c", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "return"}}},
			},
			Catches: []Catch{{
				Type:  "any",
				Param: "$exception",
				Body: []Stmt{
					&If{
						Cond: &Bin{Op: "!=", L: varExpr("$exception"), R: &Const{Text: "undefined"}},
						Then: []Stmt{&Throw{Value: varExpr("$exception")}},
					},
				},
			}},
		},
		&Return{Value: varExpr("acc")},
	}}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if !strings.Contains(got, "for (const v of xs) {") || !strings.Contains(got, "return acc;") {
		t.Fatalf("recovered loop/later statement lost:\n%s", got)
	}
	for _, bad := range []string{"unstructured", "$it", "$exception", ".return()", "try {"} {
		if strings.Contains(got, bad) {
			t.Fatalf("after-loop close leftover %q in:\n%s", bad, got)
		}
	}
}

func TestForOfStmtsDropsCloseCatchWithContinuationGoto(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Comment{Text: "unstructured conditional jump: if (!!false) goto block 10"},
		&Try{
			Body: []Stmt{&Let{Name: "$c", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "return"}}}},
			Catches: []Catch{{
				Type:  "any",
				Param: "$exception",
				Body: []Stmt{
					&If{
						Cond: &Bin{Op: "!=", L: varExpr("$exception"), R: &Const{Text: "undefined"}},
						Then: []Stmt{&Throw{Value: varExpr("$exception")}},
					},
					&Goto{Name: "$L20"},
				},
			}},
		},
		&Return{Value: &Const{Text: "1"}},
	}}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if got != "return 1;\n" {
		t.Fatalf("close protocol with continuation goto not fully removed:\n%s", got)
	}
}

func TestForOfStmtsPreservesUserTryCatch(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Try{
			Body: []Stmt{&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("obj"), Name: "return"}}}},
			Catches: []Catch{{
				Param: "$exception",
				Body: []Stmt{
					&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("log"), Name: "warn"}}},
					&Throw{Value: varExpr("$exception")},
				},
			}},
		},
	}}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	for _, want := range []string{"try {", "obj.return();", "} catch ($exception: any) {", "log.warn();", "throw $exception;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("user try/catch missing %q:\n%s", want, got)
		}
	}
}

func TestForOfDirectNextGuardRecovery(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}}
	guard := &If{
		Cond: &Un{Op: "!!", X: &Prop{
			Obj:  &Call{Callee: &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"}},
			Name: "done",
		}},
		Then: []Stmt{&Break{}},
	}
	userTry := &Try{
		Body: []Stmt{&Assign{Target: varExpr("acc"), Value: &Bin{Op: "+", L: &Const{Text: "1"}, R: varExpr("acc")}}},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body: []Stmt{
				&Let{Name: "$c", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "return"}}},
				&Throw{Value: varExpr("$exception")},
			},
		}},
	}
	out := d.recoverForOf(&While{Body: []Stmt{guard, userTry}})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("direct-next guard not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != "xs" {
		t.Fatalf("iterable = %s, want xs", got)
	}
	got := StmtsToString(loop.Body)
	if !strings.Contains(got, "acc = 1 + acc;") {
		t.Fatalf("body lost:\n%s", got)
	}
	if len(d.stmts) != 0 {
		t.Fatalf("setup not removed:\n%s", StmtsToString(d.stmts))
	}
}

func TestForOfUnwrapsStructuredCloseGuards(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	closeTry := &Try{
		Body: []Stmt{
			&If{
				Cond: &Un{Op: "!!", X: &Const{Text: "false"}},
				Then: []Stmt{&Break{}},
			},
			&If{
				Cond: &Bin{
					Op: "==",
					L:  &Const{Text: "undefined"},
					R:  &Prop{Obj: varExpr("$it"), Name: "return"},
				},
				Then: []Stmt{&Break{}},
			},
			&Let{Name: "$c", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "return"}}},
		},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body: []Stmt{
				&If{
					Cond: &Bin{Op: "!=", L: varExpr("$exception"), R: &Const{Text: "undefined"}},
					Then: []Stmt{&Throw{Value: varExpr("$exception")}},
				},
			},
		}},
	}
	body := append(forOfDirectNextBody(call, "$r"), closeTry)
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of not recovered: %T", out)
	}
	got := StmtsToString(loop.Body)
	if !strings.Contains(got, "acc = v + acc;") {
		t.Fatalf("body lost:\n%s", got)
	}
	for _, bad := range []string{"try {", "!!false", ".return", "$it", "$exception", "break;"} {
		if strings.Contains(got, bad) {
			t.Fatalf("structured close guard leftover %q in:\n%s", bad, got)
		}
	}
}

func TestForOfStmtsRecoversLabeledLoopWithTryAndBreak(t *testing.T) {
	// Flat labeled iterator loop with an explicit exit goto, a materialized
	// debug-name binding, a nested try, and a break path.
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Raw{Text: "getIterator(names)"}, Decl: true},
		&Label{Name: "$L1"},
		&Let{Name: "$t1", Value: &Call{Callee: &Prop{Obj: varExpr("$t0"), Name: "next"}}, Decl: true},
		&If{
			Cond: &Un{Op: "!!", X: &Prop{Obj: varExpr("$t1"), Name: "done"}},
			Then: []Stmt{&Goto{Name: "$L2"}},
		},
		&Try{
			Body: []Stmt{
				&Let{Name: "n", Value: &Prop{Obj: varExpr("$t1"), Name: "value"}, Decl: true},
				&If{
					Cond: &Bin{Op: ">=", L: varExpr("shown"), R: intExpr(4)},
					Then: []Stmt{&Goto{Name: "$L2"}},
				},
				&Assign{
					Target: varExpr("acc"),
					Value:  &Bin{Op: "+", L: varExpr("n"), R: varExpr("acc")},
				},
			},
			Catches: []Catch{{
				Type:  "any",
				Param: "$exception",
				Body:  []Stmt{&Throw{Value: varExpr("$exception")}, &Throw{Value: varExpr("$exception")}},
			}},
		},
		&Comment{Text: "unstructured jump to block 1"},
		&Goto{Name: "$L1"},
		&Label{Name: "$L2"},
		&Return{Value: varExpr("acc")},
	}
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(stmts)
	got := StmtsToString(out)
	if !strings.Contains(got, "for (const n of names) {") {
		t.Fatalf("labeled for-of not recovered:\n%s", got)
	}
	for _, want := range []string{"if (shown >= 4) {", "break;", "acc = n + acc;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("recovered body missing %q:\n%s", want, got)
		}
	}
	for _, bad := range []string{"$L1", "$L2", "goto", "unstructured", "$t0", "$t1"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q:\n%s", bad, got)
		}
	}
}

func TestForOfStmtsKeepsLabeledLoopWhenExitLabelNotAdjacent(t *testing.T) {
	// The exit goto would skip real statements between the loop and its label,
	// so converting it to break would change control flow. Recovery must fail
	// closed and keep the original statements.
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
		&Label{Name: "$L1"},
		&Let{Name: "$t1", Value: &Call{Callee: &Prop{Obj: varExpr("$t0"), Name: "next"}}, Decl: true},
		&If{
			Cond: &Un{Op: "!!", X: &Prop{Obj: varExpr("$t1"), Name: "done"}},
			Then: []Stmt{&Goto{Name: "$L9"}},
		},
		&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$t1"), Name: "value"}, R: varExpr("acc")},
		},
		&Goto{Name: "$L1"},
		&Assign{Target: varExpr("after"), Value: varExpr("work")},
		&Label{Name: "$L9"},
		&Return{Value: varExpr("acc")},
	}
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(stmts)
	got := StmtsToString(out)
	if strings.Contains(got, "for (const") {
		t.Fatalf("label with intervening code was recovered:\n%s", got)
	}
	if !strings.Contains(got, "$L9:") || !strings.Contains(got, "after = work;") {
		t.Fatalf("failed-closed loop lost statements:\n%s", got)
	}
}
