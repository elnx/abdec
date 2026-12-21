package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestHoleGuardSlotNameOutranksStores covers the q178/g236 slot shape: a
// compiler hole guard names a lexical slot while stores keep copying other
// values into the same slot. The guard names the variable itself, so the slot
// must stay named and never become ambiguous.
func TestHoleGuardSlotNameOutranksStores(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(8), // a3 with NumVRegs=5, NumArgs=5
		lexStLexVar(0, 1),
		lexLdLexVar(0, 1),
		lexStLexVar(0, 0), // slot0 = a3 (generic copy)
		lexLdLexVar(0, 0),
		lexHoleGuard(0),   // string table entry 0 = "captured"
		lexLda(9),         // a4
		lexStLexVar(0, 0), // later store into the same variable slot
		lexDefineFunc(3),  // methods[1]
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	var first string
	for i := range 50 {
		f, c := lexSlotFixtureFile(t,
			lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 5},
			lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2, numArgs: 4},
		)
		graph := buildClosureGraph(f, c)
		key := lexOwnSlotKey{method: c.Methods[0].ID, off: 0, slot: 0}
		info := graph.ownSlots[key]
		if info.bad || info.name != "captured" {
			t.Fatalf("guarded slot not resolved: %+v", info)
		}
		if info.flags&lexNameGuard == 0 {
			t.Fatalf("guarded slot lost its guard provenance: %+v", info)
		}
		got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0)
		if got != "captured" {
			t.Fatalf("captured slot = %q, want captured", got)
		}
		if i == 0 {
			first = got
		} else if got != first {
			t.Fatalf("capture slot is nondeterministic: %q then %q", first, got)
		}
	}
}

// TestRegisterNameDoesNotCrossReturnBlock covers the o72 shape where an early
// return branch assigns a named value to a register and a later branch reads
// the same register number. The stale branch name must not rename a slot in
// the later block.
func TestRegisterNameDoesNotCrossReturnBlock(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		[]byte{0x4f, 0x07}, // off2 jeqz +7 -> off9
		lexLda(8),          // off4 a3
		lexSta(0),          // off6 v0 = a3
		[]byte{0x65},       // off8 returnundefined
		lexLda(0),          // off9 v0 (fresh block, must not reuse a3)
		lexStLexVar(0, 0),  // off11 slot0 = v0
		lexDefineFunc(3),   // off13 methods[1]
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2, numArgs: 4},
	)
	graph := buildClosureGraph(f, c)
	got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0)
	if got == "a3" {
		t.Fatalf("stale register name crossed a return block into slot: %q", got)
	}
	if got != "v0" {
		t.Fatalf("captured slot = %q, want v0 fallback", got)
	}
}

// TestLambdaRawExpressionCaptureInlines verifies that a callback whose body
// contains a compound raw expression (for example an index access) still has
// its free identifiers analyzed and captured when inlined, while raw forms
// that cannot be rewritten safely stay standalone.
func TestLambdaRawExpressionCaptureInlines(t *testing.T) {
	build := func(raw string) lambdaFixture {
		return newLambdaFixture(t, "run", "$lambda", 0, 3,
			[]Stmt{
				&Let{Name: "local", Decl: true, Value: intExpr(1)},
				callStmt("run", varExpr("$lambda")),
				&Return{},
			},
			[]Stmt{
				&ExprStmt{Value: &Raw{Text: raw}},
				&Return{},
			},
			nil,
		)
	}
	fx := build("local + 1")
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("raw-expression callback was not inlined")
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "run(() => {") || !strings.Contains(out, "local + 1;") {
		t.Fatalf("raw-expression callback body missing:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined lambda definition was not suppressed:\n%s", out)
	}
	// Determinism: rebuilding the same fixture yields identical output.
	again := build("local + 1")
	prepareGroupRendering(again.f, []*abc.Class{again.c}, again.cache)
	if againOut := renderLambdaFixture(again); againOut != out {
		t.Fatalf("raw-expression inlining is nondeterministic:\n%s\n---\n%s", out, againOut)
	}
	for _, raw := range []string{"local; cleanup()", "`${local}`", "x => x + 1"} {
		bad := build(raw)
		prepareGroupRendering(bad.f, []*abc.Class{bad.c}, bad.cache)
		if bad.cache.inlined[bad.c.Methods[1]] {
			t.Fatalf("unsafe raw expression %q was inlined", raw)
		}
	}
}

// TestEnumInstallerAcrossConditionalJoinKeepsName covers the z253 module-enum
// shape: a module enum object is stored in a module lexical slot, passed to
// its `#%#Name` installer after a conditional branch join, and read by nested
// methods. Registers live across a conditional join must not be reset, and the
// slot must keep the enum binding name instead of falling back to a generated
// module cell.
func TestEnumInstallerAcrossConditionalJoinKeepsName(t *testing.T) {
	// Layout:
	//  0 newlexenv 2          2 bytes
	//  2 ldundefined          1
	//  3 stlexvar 0,0         2
	//  5 definefunc 3         5  (method 1: #%#Color)
	// 10 sta 0                2
	// 12 ldlexvar 0,0         2
	// 14 sta 1                2
	// 16 jnez +7 -> 23        2
	// 18 createemptyobject    1
	// 19 sta 1                2
	// 21 stlexvar 0,0         2
	// 23 lda 0                2  (conditional join target)
	// 25 callarg1 0, v1       3
	// 28 definefunc 4         5  (method 2: reader)
	// 33 ret                  1
	main := lexConcat(
		lexNewEnv(2),
		[]byte{0x00},
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexSta(0),
		lexLdLexVar(0, 0),
		lexSta(1),
		[]byte{0x51, 0x07},
		[]byte{0x04},
		lexSta(1),
		lexStLexVar(0, 0),
		lexLda(0),
		[]byte{0x2a, 0x00, 0x01},
		lexDefineFunc(4),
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
		t.Fatalf("enum capture across conditional join = %q, want Color", got)
	}
}
