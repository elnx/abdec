package decomp

import (
	"strings"
	"testing"
)

// TestCapturedReceiverInSameClassGroupRendersThis builds a class-method lambda
// that closes over its defining method's receiver a2 within the same class
// group. The capture must bind to this instead of an uninitialized alias.
func TestCapturedReceiverInSameClassGroupRendersThis(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(7), // a2 with NumVRegs=5, NumArgs=5
		lexStLexVar(0, 0),
		lexDefineFunc(4), // method 2 (inner); method 0 is func_main_0
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: lexRet(), numVRegs: 2, numArgs: 3},
		lexSlotFixtureMethod{name: "#~@0>#outer", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#~@0>@1**#inner", code: inner, numVRegs: 2, numArgs: 4},
	)
	res, err := Method(f, c.Methods[2])
	if err != nil {
		t.Fatalf("decompile inner: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "return this;") {
		t.Fatalf("receiver capture did not render as this:\n%s", out)
	}
	if strings.Contains(out, "$capture") {
		t.Fatalf("receiver capture emitted an alias:\n%s", out)
	}
	for _, d := range res.Decls {
		if strings.Contains(d, "$capture") {
			t.Fatalf("receiver alias declared: %v", res.Decls)
		}
	}
}

// TestCapturedReceiverFailsClosedAcrossTopLevelAndGroups ensures a receiver
// capture is not guessed as this when the origin is a top-level function or a
// different class group.
func TestCapturedReceiverFailsClosedAcrossTopLevelAndGroups(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(7),
		lexStLexVar(0, 0),
		lexDefineFunc(4),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	t.Run("top-level", func(t *testing.T) {
		f, c := lexSlotFixtureFile(t,
			lexSlotFixtureMethod{name: "func_main_0", code: lexRet(), numVRegs: 2, numArgs: 3},
			lexSlotFixtureMethod{name: "#*#outer", code: outer, numVRegs: 5, numArgs: 5},
			lexSlotFixtureMethod{name: "#*@1*#inner", code: inner, numVRegs: 2, numArgs: 4},
		)
		res, err := Method(f, c.Methods[2])
		if err != nil {
			t.Fatalf("decompile inner: %v", err)
		}
		out := StmtsToString(res.Stmts)
		if strings.Contains(out, "this") {
			t.Fatalf("top-level capture was rendered as this:\n%s", out)
		}
		if !strings.Contains(out, "$capture") && !strings.Contains(StmtsToString(res.Stmts), "return a2;") {
			t.Fatalf("top-level capture did not stay explicit:\n%s", out)
		}
	})
	t.Run("cross-group", func(t *testing.T) {
		f, c := lexSlotFixtureFile(t,
			lexSlotFixtureMethod{name: "func_main_0", code: lexRet(), numVRegs: 2, numArgs: 3},
			lexSlotFixtureMethod{name: "#~@0>#outer", code: outer, numVRegs: 5, numArgs: 5},
			lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2, numArgs: 4},
		)
		res, err := Method(f, c.Methods[2])
		if err != nil {
			t.Fatalf("decompile inner: %v", err)
		}
		out := StmtsToString(res.Stmts)
		if strings.Contains(out, "this") {
			t.Fatalf("cross-group capture was rendered as this:\n%s", out)
		}
	})
}

// TestNamespaceInstallerArgumentNamesAdjacentCapture checks the structural
// installer shape where a named function stores its single argument in a
// lexical frame and attaches defined functions to it (exported namespace
// installer). Closures over that frame must resolve the argument to the
// installer's source binding name.
func TestNamespaceInstallerArgumentNamesAdjacentCapture(t *testing.T) {
	installer := lexConcat(
		lexNewEnv(1),
		lexLda(8), // a3 with NumVRegs=5, NumArgs=4
		lexStLexVar(0, 0),
		lexDefineFunc(3), // method 1 (useWidget)
		lexSta(0),
		lexLdLexVar(0, 0),
		lexSta(1),
		[]byte{0x43, 0x00, 0x00, 0x00, 0x01}, // stobjbyname "captured", v1
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#&@0&#makeWidget", code: installer, numVRegs: 5, numArgs: 4},
		lexSlotFixtureMethod{name: "#&@0*#useWidget", code: inner, numVRegs: 2, numArgs: 3},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "makeWidget" {
		t.Fatalf("installer capture = %q, want makeWidget", got)
	}
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile useWidget: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "makeWidget") {
		t.Fatalf("namespace binding missing from capture read:\n%s", out)
	}
	for _, d := range res.Decls {
		if strings.Contains(d, "$capture") {
			t.Fatalf("namespace capture declared as placeholder: %v", res.Decls)
		}
	}
}

// TestEnumInstallerNamesCapturedNamespaceSlot checks the compiler enum
// initialization shape: a namespace object is stored in a frame slot, passed
// to the enum installer, and read by closure methods. The slot must resolve to
// the enum binding name instead of an uninitialized capture alias.
func TestEnumInstallerNamesCapturedNamespaceSlot(t *testing.T) {
	main := lexConcat(
		lexNewEnv(2),
		[]byte{0x00}, // ldundefined
		lexStLexVar(0, 0),
		lexDefineFunc(3), // method 1 (#%#Color)
		lexSta(0),
		lexLdLexVar(0, 0),
		lexSta(1),
		[]byte{0x04}, // createemptyobject
		lexSta(1),
		lexStLexVar(0, 0),
		lexLda(0),
		[]byte{0x2a, 0x00, 0x01}, // callarg1 0, v1
		lexDefineFunc(4),         // method 2 (reader)
		lexRet(),
	)
	reader := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: main, numVRegs: 3, numArgs: 3},
		lexSlotFixtureMethod{name: "#%#Color", code: lexRet(), numVRegs: 2, numArgs: 4},
		lexSlotFixtureMethod{name: "#~@0>#reader", code: reader, numVRegs: 2, numArgs: 3},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[2], 0, 0); got != "Color" {
		t.Fatalf("enum namespace capture = %q, want Color", got)
	}
	res, err := Method(f, c.Methods[2])
	if err != nil {
		t.Fatalf("decompile reader: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "Color") {
		t.Fatalf("enum binding missing from capture read:\n%s", out)
	}
	if strings.Contains(out, "$capture_value") {
		t.Fatalf("enum capture emitted an unknown slot alias:\n%s", out)
	}
}

// TestIRCapturedOwnCellRenamedAroundCapturedSource checks that an IR method
// whose own cell carries the same source name as a captured outer binding keeps
// the captured name free, alpha-renames the own cell, and preserves the own
// cell's assignment for nested closures.
func TestIRCapturedOwnCellRenamedAroundCapturedSource(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(8), // a3 with NumVRegs=5, NumArgs=4
		lexStLexVar(0, 0),
		lexDefineFunc(3), // method 1 (inner)
		lexRet(),
	)
	inner := lexConcat(
		lexNewEnv(1),
		lexLda(8), // inner a3
		lexStLexVar(0, 0),
		lexLdLexVar(1, 0),
		lexSta(0),
		lexHoleGuard(0), // "captured"
		lexLda(0),
		lexStLexVar(0, 0),
		lexLdLexVar(0, 0),
		lexSta(1),
		lexDefineFunc(4), // method 2 (peek), captures inner frame slot 0
		lexLda(1),
		lexRet(),
	)
	peek := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#*#outer", code: outer, numVRegs: 5, numArgs: 4},
		lexSlotFixtureMethod{name: "#*@1*#inner", code: inner, numVRegs: 5, numArgs: 4},
		lexSlotFixtureMethod{name: "#*@2*#peek", code: peek, numVRegs: 2, numArgs: 3},
	)
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile inner: %v", err)
	}
	if !res.IR {
		t.Fatalf("fixture did not use IR; stmts:\n%s", StmtsToString(res.Stmts))
	}
	out := StmtsToString(res.Stmts)
	if strings.Contains(out, "$lex") {
		t.Fatalf("capture collision left a synthetic placeholder:\n%s", out)
	}
	if !strings.Contains(out, "captured_2") {
		t.Fatalf("own cell was not alpha-renamed:\n%s", out)
	}
	// The own cell assignment must survive cleanup because a nested closure
	// captures it; the captured source name remains a free outer reference.
	foundDecl := false
	for _, d := range res.Decls {
		if d == "captured_2" {
			foundDecl = true
		}
	}
	if !foundDecl {
		t.Fatalf("captured own cell not declared at entry: %v", res.Decls)
	}
	if !strings.Contains(out, "captured_2 = ") {
		t.Fatalf("captured own cell store was dropped:\n%s", out)
	}
}
