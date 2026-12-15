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
