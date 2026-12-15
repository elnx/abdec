package decomp

import (
	"strings"
	"testing"
)

// forOfNextCall is the direct iterator next() call the compiler emits when the
// iterator object is not spilled into a named binding.
func forOfNextCall(iterable string) *Call {
	return &Call{Callee: &Prop{Obj: &Raw{Text: "getIterator(" + iterable + ")"}, Name: "next"}}
}

// forOfCloseHandler builds the close/rethrow handler whose receiver is a
// register temporary (v14) that emitted statements never assign. This is the
// real shape of a protected for-of body.
func forOfCloseHandler() Catch {
	return Catch{Type: "any", Param: "$exception", Body: []Stmt{
		&Comment{Text: "unstructured conditional jump: if (!!v14) goto block 95"},
		&Let{Name: "$t3", Value: &Call{Callee: &Prop{Obj: varExpr("v14"), Name: "return"}}},
		&Throw{Value: varExpr("$exception")},
	}}
}

// forOfDoneMarkerLoop is the flat protected for-of shape the compiler leaves
// when the done guard could not be structured.
func forOfDoneMarkerLoop() []Stmt {
	return []Stmt{
		&Let{Name: "$t0", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
		&Label{Name: "$L8"},
		&Let{Name: "$t1", Value: forOfNextCall("xs"), Decl: true},
		&Comment{Text: "unstructured conditional jump: if (!!$t1.done) goto block 96"},
		&Try{
			Body: []Stmt{
				&Let{Name: "$t2", Value: &Call{Callee: &Prop{Obj: &Prop{Obj: varExpr("$t1"), Name: "value"}, Name: "run"}}},
				&If{Cond: varExpr("$t2"), Then: []Stmt{&Goto{Name: "$L8"}}},
				&Return{Value: &Prop{Obj: varExpr("$t1"), Name: "value"}},
			},
			Catches: []Catch{forOfCloseHandler()},
		},
		&Comment{Text: "unstructured jump to block 8"},
		&Goto{Name: "$L8"},
		&Return{},
	}
}

func TestForOfStmtsRecoversDoneMarkerLoop(t *testing.T) {
	d := &dctx{stmts: forOfDoneMarkerLoop()}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if !strings.Contains(got, "for (const v of xs) {") {
		t.Fatalf("done marker loop not recovered:\n%s", got)
	}
	for _, want := range []string{"v.run()", "if ($t2) {", "continue;", "return v;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("recovered body missing %q:\n%s", want, got)
		}
	}
	for _, bad := range []string{"unstructured", "$t1", "$L8", ".return()", "try {"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q:\n%s", bad, got)
		}
	}
}

func TestForOfStmtsKeepsDoneMarkerWithoutBackedge(t *testing.T) {
	stmts := forOfDoneMarkerLoop()
	stmts = stmts[:len(stmts)-2] // drop the backedge and trailing return
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if strings.Contains(got, "for (const v of xs)") {
		t.Fatalf("loop recovered without a backedge:\n%s", got)
	}
	if !strings.Contains(got, "if (!!$t1.done) goto block 96") {
		t.Fatalf("done marker dropped without a recovered loop:\n%s", got)
	}
}

func TestForOfStmtsKeepsDoneMarkerForOtherTemporary(t *testing.T) {
	stmts := forOfDoneMarkerLoop()
	stmts[3] = &Comment{Text: "unstructured conditional jump: if (!!v20.done) goto block 96"}
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if strings.Contains(got, "for (const v of xs)") {
		t.Fatalf("loop recovered from a mismatched done marker:\n%s", got)
	}
	if !strings.Contains(got, "if (!!v20.done) goto block 96") {
		t.Fatalf("mismatched done marker dropped:\n%s", got)
	}
}

func TestForOfStmtsKeepsHeaderGotoInsideNestedLoop(t *testing.T) {
	stmts := forOfDoneMarkerLoop()
	try := stmts[4].(*Try)
	try.Body = append([]Stmt{&ForOf{Decl: "inner", Iterable: varExpr("ys"), Body: []Stmt{
		&Goto{Name: "$L8"},
	}}}, try.Body...)
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if strings.Contains(got, "for (const v of xs)") {
		t.Fatalf("loop recovered although a nested loop owns the header goto:\n%s", got)
	}
	if !strings.Contains(got, "if (!!$t1.done) goto block 96") {
		t.Fatalf("done marker dropped on refusal:\n%s", got)
	}
}

func TestForOfStmtsKeepsLoopLabelReferencedOutside(t *testing.T) {
	stmts := forOfDoneMarkerLoop()
	stmts = append(stmts, &Goto{Name: "$L8"})
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if strings.Contains(got, "for (const v of xs)") {
		t.Fatalf("loop recovered although its label is referenced outside:\n%s", got)
	}
	if !strings.Contains(got, "$L8:") {
		t.Fatalf("required label removed:\n%s", got)
	}
}

func TestForOfStmtsDropsMarkerAndCloseTryWithElidedAlias(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Comment{Text: "unstructured conditional jump: if (!!v10) goto block 114"},
		&Try{
			Body: []Stmt{
				&Comment{Text: "unstructured conditional jump: if (undefined == v9.return) goto block 114"},
				&Let{Name: "$t64", Value: &Call{Callee: &Prop{Obj: varExpr("v9"), Name: "return"}}},
			},
			Catches: []Catch{{Type: "any", Param: "$exception", Body: nil}},
		},
	}}
	out := d.recoverForOfStmts(d.stmts)
	if got := StmtsToString(out); got != "" {
		t.Fatalf("close protocol on an elided iterator temporary not removed:\n%s", got)
	}
}

func TestForOfRecoversLoopWithElidedCloseReceiverAlias(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	body := forOfDirectNextBody(call, "$r")
	body = append(body, &Try{
		Body: []Stmt{&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")},
		}},
		Catches: []Catch{{Type: "any", Param: "$exception", Body: []Stmt{
			&Comment{Text: "unstructured conditional jump: if (!!v18) goto block 112"},
			&Try{
				Body: []Stmt{
					&Comment{Text: "unstructured conditional jump: if (undefined == v18.return) goto block 112"},
					&Let{Name: "$t65", Value: &Call{Callee: &Prop{Obj: varExpr("v18"), Name: "return"}}},
				},
				Catches: []Catch{{Type: "any", Param: "$exception", Body: nil}},
			},
			&Throw{Value: varExpr("$exception")},
		}}},
	})
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("for-of with elided close receiver not recovered: %T", out)
	}
	got := StmtsToString(loop.Body)
	if !strings.Contains(got, "acc = v + acc;") {
		t.Fatalf("loop body lost:\n%s", got)
	}
	for _, bad := range []string{"v18", "unstructured", ".return()", "$exception", "try {"} {
		if strings.Contains(got, bad) {
			t.Fatalf("close protocol leftover %q:\n%s", bad, got)
		}
	}
}

func TestForOfStmtsKeepsUserReturnOnAssignedReceiver(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "v9", Value: &Call{Callee: &Prop{Obj: varExpr("factory"), Name: "make"}}, Decl: true},
		&Try{
			Body: []Stmt{
				&Comment{Text: "unstructured conditional jump: if (undefined == v9.return) goto block 114"},
				&Let{Name: "$t64", Value: &Call{Callee: &Prop{Obj: varExpr("v9"), Name: "return"}}},
			},
			Catches: []Catch{{Type: "any", Param: "$exception", Body: nil}},
		},
	}}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	for _, want := range []string{"let v9 = factory.make();", "v9.return()", "if (undefined == v9.return) goto block 114"} {
		if !strings.Contains(got, want) {
			t.Fatalf("user .return() on an assigned receiver lost %q:\n%s", want, got)
		}
	}
}

func TestForOfStmtsKeepsUserDoneCondition(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "v5", Value: &Raw{Text: "nextJob"}, Decl: true},
		&If{Cond: &Un{Op: "!", X: &Prop{Obj: varExpr("v5"), Name: "done"}}, Then: []Stmt{
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("v5"), Name: "run"}}},
		}},
		&Comment{Text: "unstructured conditional jump: if (!!v5.done) goto block 12"},
		&Throw{Value: &Call{Callee: &Prop{Obj: varExpr("v5"), Name: "next"}}},
	}}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	for _, want := range []string{
		"if (!v5.done) {",
		"if (!!v5.done) goto block 12",
		"v5.next()",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("user .done usage lost %q:\n%s", want, got)
		}
	}
	if strings.Contains(got, "for (const") {
		t.Fatalf("user .done usage folded into a loop:\n%s", got)
	}
}

// forOfExprCloseTry builds the iterator-close try the compiler leaves when the
// iterator receiver is rendered as an expression instead of a name.
func forOfExprCloseTry(markerCond string, ret *Prop, args []Expr, catchBody []Stmt) []Stmt {
	return []Stmt{
		&Comment{Text: "unstructured conditional jump: if (!!v10) goto block 64"},
		&Try{
			Body: []Stmt{
				&Comment{Text: "unstructured conditional jump: if (" + markerCond + ") goto block 64"},
				&Let{Name: "$t33", Value: &Call{Callee: ret, Args: args}},
			},
			Catches: []Catch{{Type: "any", Param: "$exception", Body: catchBody}},
		},
	}
}

func TestForOfStmtsDropsExpressionCloseTryWithMatchingGuard(t *testing.T) {
	obj := &Index{Obj: varExpr("a3"), Idx: &Const{Text: `"external_log"`}}
	ret := &Prop{Obj: obj, Name: "return"}
	stmts := forOfExprCloseTry("undefined == "+exprString(ret), ret, nil, nil)
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	if got := StmtsToString(out); got != "" {
		t.Fatalf("expression close try with matching guard not removed:\n%s", got)
	}
}

func TestForOfStmtsKeepsExpressionCloseTryWhenGuardMismatches(t *testing.T) {
	obj := &Index{Obj: varExpr("a3"), Idx: &Const{Text: `"external_log"`}}
	ret := &Prop{Obj: obj, Name: "return"}
	stmts := forOfExprCloseTry("undefined == a3.return", ret, nil, nil)
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	for _, want := range []string{"a3[\"external_log\"].return()", "undefined == a3.return"} {
		if !strings.Contains(got, want) {
			t.Fatalf("close try removed despite mismatched guard (%q missing):\n%s", want, got)
		}
	}
}

func TestForOfStmtsKeepsExpressionReturnWithArguments(t *testing.T) {
	obj := &Raw{Text: `""`}
	ret := &Prop{Obj: obj, Name: "return"}
	stmts := forOfExprCloseTry("undefined == \"\".return", ret, []Expr{varExpr("v")}, nil)
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if !strings.Contains(got, `"".return(v)`) {
		t.Fatalf("user .return(value) call removed:\n%s", got)
	}
}

func TestForOfStmtsKeepsExpressionCloseTryWithUserCatch(t *testing.T) {
	obj := &Raw{Text: `""`}
	ret := &Prop{Obj: obj, Name: "return"}
	stmts := forOfExprCloseTry("undefined == \"\".return", ret, nil, []Stmt{
		&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("log"), Name: "warn"}}},
		&Throw{Value: varExpr("$exception")},
	})
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	for _, want := range []string{`"".return()`, "log.warn()"} {
		if !strings.Contains(got, want) {
			t.Fatalf("close try with user catch removed (%q missing):\n%s", want, got)
		}
	}
}

func TestForOfStmtsKeepsExpressionCloseTryWithUserBody(t *testing.T) {
	obj := &Raw{Text: `""`}
	ret := &Prop{Obj: obj, Name: "return"}
	marker := "undefined == \"\".return"
	stmts := []Stmt{
		&Try{
			Body: []Stmt{
				&Comment{Text: "unstructured conditional jump: if (" + marker + ") goto block 64"},
				&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("obj"), Name: "touch"}}},
				&Let{Name: "$t33", Value: &Call{Callee: ret}},
			},
			Catches: []Catch{{Type: "any", Param: "$exception", Body: nil}},
		},
	}
	d := &dctx{stmts: stmts}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	for _, want := range []string{`"".return()`, "obj.touch()"} {
		if !strings.Contains(got, want) {
			t.Fatalf("close try with user body removed (%q missing):\n%s", want, got)
		}
	}
}

func TestForOfStructuredResultSpillAndNextWrite(t *testing.T) {
	d := newTestDctx()
	d.stmts = []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("spill"), varExpr("nextFn")}}},
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
		&Assign{Target: varExpr("nextFn"), Value: &Prop{Obj: varExpr("$it"), Name: "next"}},
	}
	d.decls["nextFn"] = true
	body := []Stmt{
		&Let{Name: "$r", Value: &Call{Callee: &Prop{Obj: varExpr("nextFn"), Name: "call"}, Args: []Expr{varExpr("$it")}}, Decl: true},
		&If{Cond: &Prop{Obj: varExpr("$r"), Name: "done"}, Then: []Stmt{&Break{}}},
		&Try{
			Body: []Stmt{
				&Let{Name: "x", Value: &Prop{Obj: varExpr("$r"), Name: "value"}, Decl: true},
				&Assign{Target: varExpr("acc"), Value: &Bin{Op: "+", L: varExpr("x"), R: varExpr("acc")}},
				&Assign{Target: varExpr("nextFn"), Value: &Prop{Obj: varExpr("obj"), Name: "other"}},
			},
			Catches: []Catch{{Type: "any", Param: "$exception", Body: []Stmt{
				&Throw{Value: varExpr("$exception")},
				&Throw{Value: varExpr("$exception")},
			}}},
		},
		&Assign{Target: varExpr("spill"), Value: varExpr("$r")},
	}
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("spilled next/result iterator loop not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != "xs" {
		t.Fatalf("iterable = %s, want xs", got)
	}
	text := StmtsToString(loop.Body)
	for _, want := range []string{"let x = v;", "acc = x + acc;", "nextFn = obj.other;"} {
		if !strings.Contains(text, want) {
			t.Fatalf("recovered body missing %q:\n%s", want, text)
		}
	}
	for _, bad := range []string{"$it", "$r", "spill =", ".call("} {
		if strings.Contains(text, bad) {
			t.Fatalf("protocol leftover %q after recovery:\n%s", bad, text)
		}
	}
	if forOfMentionsStmts(d.stmts, "$it") || forOfHasProtocolCall(d.stmts) {
		t.Fatalf("iterator setup not removed:\n%s", StmtsToString(d.stmts))
	}
	if got := StmtsToString(d.stmts); got != "use(spill, nextFn);\n" {
		t.Fatalf("non-setup statement changed: %q", got)
	}
}

func TestForOfRejectsNextMethodRead(t *testing.T) {
	d := newTestDctx()
	d.stmts = []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
		&Assign{Target: varExpr("nextFn"), Value: &Prop{Obj: varExpr("$it"), Name: "next"}},
	}
	d.decls["nextFn"] = true
	body := []Stmt{
		&Let{Name: "$r", Value: &Call{Callee: &Prop{Obj: varExpr("nextFn"), Name: "call"}, Args: []Expr{varExpr("$it")}}, Decl: true},
		&If{Cond: &Prop{Obj: varExpr("$r"), Name: "done"}, Then: []Stmt{&Break{}}},
		&Let{Name: "keep", Value: varExpr("nextFn"), Decl: true},
		&Assign{Target: varExpr("acc"), Value: &Prop{Obj: varExpr("$r"), Name: "value"}},
	}
	out := d.recoverForOf(&While{Body: body})
	if _, ok := out.(*ForOf); ok {
		t.Fatal("loop reading the next method was recovered as for-of")
	}
	got := StmtsToString([]Stmt{out})
	for _, want := range []string{"while (true)", "nextFn.call($it)", "let keep = nextFn;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("rejected iterator loop lost %q:\n%s", want, got)
		}
	}
}

func TestForOfStructuredBooleanDoneGuard(t *testing.T) {
	d := newTestDctx()
	d.stmts = []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}
	body := []Stmt{
		&Let{Name: "$r", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}, Decl: true},
		&If{
			Cond: &Bin{Op: "===", L: &Prop{Obj: varExpr("$r"), Name: "done"}, R: &Const{Text: "true"}},
			Then: []Stmt{&Break{}},
		},
		&Assign{Target: varExpr("acc"), Value: &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")}},
	}
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("boolean done guard iterator loop not recovered: %T", out)
	}
	if got := StmtsToString(loop.Body); !strings.Contains(got, "acc = v + acc;") {
		t.Fatalf("body lost:\n%s", got)
	}
}

func TestForOfFlatLabeledDeclarationsDeadGuardAndInternalLabel(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
		&Label{Name: "$L1"},
		&Let{Name: "$r", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}, Decl: true},
		&Let{Name: "c", Decl: true},
		&Let{Name: "$acc0", Value: &Un{Op: "!!", X: &Prop{Obj: varExpr("$r"), Name: "done"}}},
		&If{
			Cond: &Un{Op: "!", X: &Prop{Obj: varExpr("$r"), Name: "done"}},
			Then: []Stmt{
				&Try{
					Body: []Stmt{
						&Let{Name: "n", Value: &Prop{Obj: varExpr("$r"), Name: "value"}, Decl: true},
						&If{Cond: &Bin{Op: ">", L: varExpr("n"), R: intExpr(4)}, Then: []Stmt{&Goto{Name: "$L2"}}},
						&Assign{Target: varExpr("acc"), Value: &Bin{Op: "+", L: varExpr("n"), R: varExpr("acc")}},
					},
					Catches: []Catch{{Type: "any", Param: "$exception", Body: []Stmt{
						&Throw{Value: varExpr("$exception")},
						&Throw{Value: varExpr("$exception")},
					}}},
				},
				&Label{Name: "$L2"},
				&Assign{Target: varExpr("tail"), Value: intExpr(1)},
				&Comment{Text: "unstructured jump to block 1"},
				&Goto{Name: "$L1"},
			},
		},
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("tail")}}},
	}
	d := newTestDctx()
	d.stmts = stmts
	out := d.recoverForOfStmts(stmts)
	got := StmtsToString(out)
	if !strings.Contains(got, "for (const v of xs) {") {
		t.Fatalf("flat labeled loop with declarations/internal label not recovered:\n%s", got)
	}
	for _, want := range []string{"let c;", "if (!(n > 4)) {", "acc = n + acc;", "tail = 1;", "use(tail);"} {
		if !strings.Contains(got, want) {
			t.Fatalf("recovered flat loop body missing %q:\n%s", want, got)
		}
	}
	for _, bad := range []string{"$L1", "$it", "$r", "$acc0", "getIterator", "unstructured"} {
		if strings.Contains(got, bad) {
			t.Fatalf("flat loop leftover %q:\n%s", bad, got)
		}
	}
}

func TestForOfMarkerLoopWithSetupBinding(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(urls)"}, Decl: true},
		&Label{Name: "$L1"},
		&Let{Name: "$r", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}, Decl: true},
		&Comment{Text: "unstructured conditional jump: if (!!$r.done) goto block 9"},
		&Try{
			Body: []Stmt{
				&Let{Name: "u", Value: &Prop{Obj: varExpr("$r"), Name: "value"}, Decl: true},
				&Assign{Target: varExpr("acc"), Value: &Bin{Op: "+", L: varExpr("u"), R: varExpr("acc")}},
			},
			Catches: []Catch{{Type: "any", Param: "$exception", Body: []Stmt{
				&Throw{Value: varExpr("$exception")},
				&Throw{Value: varExpr("$exception")},
			}}},
		},
		&Comment{Text: "unstructured jump to block 1"},
		&Goto{Name: "$L1"},
		&Return{Value: varExpr("acc")},
	}
	d := newTestDctx()
	d.stmts = stmts
	out := d.recoverForOfStmts(stmts)
	got := StmtsToString(out)
	if !strings.Contains(got, "for (const v of urls) {") {
		t.Fatalf("marker loop with setup binding not recovered:\n%s", got)
	}
	if !strings.Contains(got, "let u = v;") || !strings.Contains(got, "acc = u + acc;") || !strings.Contains(got, "return acc;") {
		t.Fatalf("marker loop body or continuation lost:\n%s", got)
	}
	for _, bad := range []string{"$L1", "$it", "$r", "getIterator", "unstructured", "goto"} {
		if strings.Contains(got, bad) {
			t.Fatalf("marker loop leftover %q:\n%s", bad, got)
		}
	}
}

func TestForOfStmtsKeepsFlatLoopWithUnknownInternalGoto(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
		&Label{Name: "$L1"},
		&Let{Name: "$r", Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}, Decl: true},
		&If{
			Cond: &Un{Op: "!", X: &Prop{Obj: varExpr("$r"), Name: "done"}},
			Then: []Stmt{
				&If{Cond: varExpr("cond"), Then: []Stmt{&Goto{Name: "$L9"}}},
				&Assign{Target: varExpr("acc"), Value: &Prop{Obj: varExpr("$r"), Name: "value"}},
				&Goto{Name: "$L1"},
			},
		},
	}
	d := newTestDctx()
	d.stmts = stmts
	out := d.recoverForOfStmts(stmts)
	got := StmtsToString(out)
	if strings.Contains(got, "for (const") {
		t.Fatalf("flat loop with unknown internal goto was recovered:\n%s", got)
	}
	for _, want := range []string{"$L1:", "$L9", "$r.value", "getIterator(xs)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("failed-closed flat loop lost %q:\n%s", want, got)
		}
	}
}

func forOfCloseStmt(recv string) Stmt {
	return &ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr(recv), Name: "return"}}}
}

func TestForOfDropsRawBreakCloseGuard(t *testing.T) {
	proto := &forOfProtocol{temps: map[string]bool{"$it": true}}
	stmts := []Stmt{
		&If{Cond: &Un{Op: "!!", X: varExpr("v14")}, Then: []Stmt{&Goto{Name: "$L34"}}},
		&Comment{Text: "unstructured conditional jump: if ($it.return == undefined) goto block 34"},
		&Let{Name: "$t26", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "return"}}},
		&Label{Name: "$L34"},
		&Break{},
	}
	got := StmtsToString(forOfDropRawBreakCloseGuards(stmts, proto))
	if want := "break;\n"; got != want {
		t.Fatalf("raw break close guard = %q, want %q", got, want)
	}

	// The skip label must be targeted only by this guard.
	shared := append([]Stmt{&Goto{Name: "$L34"}}, stmts...)
	got = StmtsToString(forOfDropRawBreakCloseGuards(shared, proto))
	if !strings.Contains(got, "$L34:") || !strings.Contains(got, "$it.return()") {
		t.Fatalf("shared close label guard was dropped:\n%s", got)
	}

	// A user receiver is not a proven iterator temporary.
	user := append([]Stmt(nil), stmts...)
	user[2] = &Let{Name: "$t26", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("obj"), Name: "return"}}}
	got = StmtsToString(forOfDropRawBreakCloseGuards(user, proto))
	if !strings.Contains(got, "obj.return()") || !strings.Contains(got, "$L34:") {
		t.Fatalf("user return call guard was dropped:\n%s", got)
	}
}

func TestForOfDropsStructuredBreakCloseGuard(t *testing.T) {
	proto := &forOfProtocol{temps: map[string]bool{"$it": true}}
	stmts := []Stmt{
		&If{
			Cond: &Un{Op: "!", X: varExpr("v14")},
			Then: []Stmt{
				&Comment{Text: "unstructured conditional jump: if ($it.return == undefined) goto block 34"},
				forOfCloseStmt("$it"),
			},
		},
		&Break{},
	}
	if got := StmtsToString(forOfDropBreakCloseGuards(stmts, proto)); got != "break;\n" {
		t.Fatalf("structured break close guard = %q, want break", got)
	}

	// A close guard followed by real work is not the for-of break protocol.
	stmts[1] = &ExprStmt{Value: &Call{Callee: varExpr("work")}}
	got := StmtsToString(forOfDropBreakCloseGuards(stmts, proto))
	if !strings.Contains(got, "$it.return()") || !strings.Contains(got, "work();") {
		t.Fatalf("non-break close guard was dropped:\n%s", got)
	}

	// A user receiver is preserved even before a break.
	stmts[0].(*If).Then[1] = forOfCloseStmt("obj")
	stmts[1] = &Break{}
	got = StmtsToString(forOfDropBreakCloseGuards(stmts, proto))
	if !strings.Contains(got, "obj.return()") {
		t.Fatalf("user .return() before break was dropped:\n%s", got)
	}
}

func TestForOfDropsMarkerOnlyBreakCloseGuard(t *testing.T) {
	proto := &forOfProtocol{temps: map[string]bool{"$it": true}}
	raw := []Stmt{
		&If{Cond: &Un{Op: "!!", X: varExpr("v14")}, Then: []Stmt{&Goto{Name: "$L34"}}},
		&Comment{Text: "unstructured conditional jump: if ($it.return == undefined) goto block 34"},
		&Label{Name: "$L34"},
		&Break{},
	}
	if got := StmtsToString(forOfDropRawBreakCloseGuards(raw, proto)); got != "break;\n" {
		t.Fatalf("marker-only raw break close guard = %q, want break", got)
	}
	reversed := append([]Stmt(nil), raw...)
	reversed[1] = &Comment{Text: "unstructured conditional jump: if ($it.return === undefined) goto block 34"}
	if got := StmtsToString(forOfDropRawBreakCloseGuards(reversed, proto)); got != "break;\n" {
		t.Fatalf("reversed marker-only close guard = %q, want break", got)
	}
	// A shared label keeps the guard fail-closed.
	shared := append([]Stmt{&Goto{Name: "$L34"}}, raw...)
	if got := StmtsToString(forOfDropRawBreakCloseGuards(shared, proto)); !strings.Contains(got, "$L34:") || !strings.Contains(got, "return == undefined") {
		t.Fatalf("shared label guard was dropped:\n%s", got)
	}
	// A user receiver in the diagnostic is not a iterator close guard.
	user := append([]Stmt(nil), raw...)
	user[1] = &Comment{Text: "unstructured conditional jump: if (obj.return == undefined) goto block 34"}
	if got := StmtsToString(forOfDropRawBreakCloseGuards(user, proto)); !strings.Contains(got, "$L34:") || !strings.Contains(got, "obj.return") {
		t.Fatalf("user receiver guard was dropped:\n%s", got)
	}
	// A guard not followed by break/continue stays fail-closed.
	nonBreak := append([]Stmt(nil), raw...)
	nonBreak[len(nonBreak)-1] = &Return{}
	if got := StmtsToString(forOfDropRawBreakCloseGuards(nonBreak, proto)); !strings.Contains(got, "return == undefined") {
		t.Fatalf("non-break guard was dropped:\n%s", got)
	}

	structured := []Stmt{
		&If{
			Cond: &Un{Op: "!", X: varExpr("v14")},
			Then: []Stmt{&Comment{Text: "unstructured conditional jump: if ($it.return == undefined) goto block 34"}},
		},
		&Break{},
	}
	if got := StmtsToString(forOfDropBreakCloseGuards(structured, proto)); got != "break;\n" {
		t.Fatalf("marker-only structured break close guard = %q, want break", got)
	}
	userStructured := []Stmt{
		&If{
			Cond: &Un{Op: "!", X: varExpr("v14")},
			Then: []Stmt{&Comment{Text: "unstructured conditional jump: if (obj.return == undefined) goto block 34"}},
		},
		&Break{},
	}
	if got := StmtsToString(forOfDropBreakCloseGuards(userStructured, proto)); !strings.Contains(got, "obj.return") {
		t.Fatalf("user receiver structured guard was dropped:\n%s", got)
	}
	nonBreakStructured := []Stmt{
		structured[0],
		&Return{},
	}
	if got := StmtsToString(forOfDropBreakCloseGuards(nonBreakStructured, proto)); !strings.Contains(got, "return == undefined") {
		t.Fatalf("structured guard before non-break was dropped:\n%s", got)
	}
}
