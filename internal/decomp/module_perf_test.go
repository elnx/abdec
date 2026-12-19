package decomp

import (
	"bytes"
	"encoding/binary"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func modLdUndefined() []byte { return []byte{0x00} }

func modLdExternalModuleVar(idx int) []byte { return []byte{0x7e, byte(idx)} }

func modLdObjByIndex(idx int) []byte {
	return []byte{0x3a, 1, byte(idx), byte(idx >> 8)}
}

func modStrictNotEq(reg int) []byte { return []byte{0x27, 3, byte(reg)} }

func modJeqz(from, target int) []byte { return []byte{0x4f, byte(target - from)} }

func modMov(dst, src int) []byte { return []byte{0x45, byte(dst), byte(src)} }

func modCallRange(count, start int) []byte {
	return []byte{0x73, byte(count), byte(count), byte(start)}
}

func modCallArgs3(r1, r2, r3 int) []byte {
	return []byte{0x2c, 0, byte(r1), byte(r2), byte(r3)}
}

func modStObjByIndex(baseReg, idx int) []byte {
	return []byte{0x3b, 1, byte(baseReg), byte(idx), byte(idx >> 8)}
}

// modPerfTracerGuardPrefix emits the exact tracer condition sequence used by
// the compiler: `undefined !== $perfTracers[idx]`, followed by jeqz. The
// returned bytes include the placeholder jump that must be patched by guard.
func modPerfTracerGuardPrefix(tracerImport, tracerIdx int) (code []byte, jumpOff int) {
	code = modConcat(
		modLdUndefined(),
		modSta(1),
		modLdExternalModuleVar(tracerImport),
		modLdObjByIndex(tracerIdx),
		modSta(2),
		modStrictNotEq(1),
	)
	jumpOff = len(code)
	code = append(code, 0x4f, 0)
	return code, jumpOff
}

// modPerfEarlyGuard builds the early-return perf guard shape:
//
//	if (undefined !== $perfTracers[idx]) {
//	  $perfTracers[idx](a0, a1, a2, $perfTraceStates);
//	  return undefined;
//	}
func modPerfEarlyGuard(tracerImport, tracerIdx int) []byte {
	code, jumpOff := modPerfTracerGuardPrefix(tracerImport, tracerIdx)
	code = modConcat(code,
		modMov(3, 8),
		modMov(4, 9),
		modMov(5, 10),
		modMov(6, 0),
		modLda(2),
		modCallRange(4, 3),
		modLdUndefined(),
		modRet(),
	)
	target := len(code)
	code[jumpOff+1] = byte(target - jumpOff)
	return code
}

// modPerfTailGuard builds the trailing call-only guard:
//
//	if (undefined !== $perfTracers[idx]) {
//	  $perfTracers[idx](a0, a1, a2);
//	}
//
// The branch target is the instruction immediately after the returned byte
// slice (normally returnundefined).
func modPerfTailGuard(tracerImport, tracerIdx int) []byte {
	// The trailing guard uses undefined guard register r0 and tracer register r1.
	code := modConcat(
		modLdUndefined(),
		modSta(0),
		modLdExternalModuleVar(tracerImport),
		modLdObjByIndex(tracerIdx),
		modSta(1),
		modStrictNotEq(0),
	)
	jumpOff := len(code)
	code = append(code, 0x4f, 0)
	code = modConcat(code, modLda(1), modCallArgs3(8, 9, 10))
	target := len(code)
	code[jumpOff+1] = byte(target - jumpOff)
	return code
}

// attachPerfModuleRecord writes a module record with the perf-support imports
// and local exports needed by the module-main and module-variable passes.
func attachPerfModuleRecord(t *testing.T, b *modVarFixture, imports, exports []string) {
	t.Helper()
	b.f.Data = append(b.f.Data, make([]byte, 0x800)...)
	b.f.Header.FileSize = uint32(len(b.f.Data))
	var buf bytes.Buffer
	u32 := func(v uint32) {
		var tmp [4]byte
		binary.LittleEndian.PutUint32(tmp[:], v)
		buf.Write(tmp[:])
	}
	u16 := func(v uint16) {
		var tmp [2]byte
		binary.LittleEndian.PutUint16(tmp[:], v)
		buf.Write(tmp[:])
	}
	u32(0) // literal array count prefix
	u32(0) // module requests
	u32(uint32(len(imports)))
	for _, name := range imports {
		off := b.writeString(name)
		u32(off)
		u32(off)
		u16(0)
	}
	u32(0) // namespace imports
	u32(uint32(len(exports)))
	for _, name := range exports {
		off := b.writeString(name)
		u32(off)
		u32(off)
	}
	u32(0) // indirect exports
	u32(0) // star exports
	recOff := b.alloc(buf.Bytes())
	b.c.Fields = append(b.c.Fields, &abc.Field{
		Name:  "moduleRecordIdx",
		Value: &abc.FieldValue{Kind: "u32", Uint: uint64(recOff)},
	})
}

func buildPerfWrappedModuleCode(t *testing.T, b *modVarFixture, scopeLit uint16) []byte {
	t.Helper()
	msgID := b.stringID("HelloManagerCaller")
	code := modConcat(
		modNewLexWithName(1, scopeLit),
		modPerfEarlyGuard(0, 5154), // import 0 = $perfTracers
		modAssign(modLdaStr(msgID), 0),
		modLdExternalModuleVar(1), // import 1 = $perfTargetClasses
		modSta(2),
		modLda(4),
		modStObjByIndex(2, 5480),
		modPerfTailGuard(0, 5155),
		modRetUndefined(),
	)
	return code
}

// modUserEarlyGuard builds an ordinary user conditional guard with the same
// early-return control shape but a global condition. It must keep both CFG
// edges so stores after it stay conditional.
func modUserEarlyGuard(flagID uint16) []byte {
	code := modConcat(
		modLdUndefined(),
		modSta(1),
		modTryLdGlobal(flagID),
		modStrictNotEq(1),
	)
	jumpOff := len(code)
	code = append(code, 0x4f, 0)
	code = modConcat(code, modLdUndefined(), modRet())
	target := len(code)
	code[jumpOff+1] = byte(target - jumpOff)
	return code
}

func newPerfModuleFixture(t *testing.T, withTAG bool) (*modVarFixture, *abc.File, *abc.Class) {
	t.Helper()
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#~@0=#Foo", numVRegs: 0, numArgs: 3},
		lexSlotFixtureMethod{name: "#*#$perfTraceStates", numVRegs: 2, numArgs: 4},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 8, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x700, "probe", "L&probe&;")
	f.Frozen = true
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	attachPerfModuleRecord(t, b, []string{"$perfTracers", "$perfTargetClasses"}, []string{"Foo"})
	if withTAG {
		scope := b.literalID(scopeNamesLit(map[int]string{0: "TAG"}))
		code := buildPerfWrappedModuleCode(t, b, scope)
		main := c.Methods[2]
		main.Code.Bytes = code
		main.Code.CodeSize = uint32(len(code))
		main.Code.NumVRegs = 8
	}
	return b, f, c
}

func perfModuleMainStmts() []Stmt {
	tracerGuardCond := func(idx int) Expr {
		return &Bin{Op: "!==", L: undefinedExpr(), R: &Index{Obj: varExpr("$perfTracers"), Idx: intExpr(int64(idx))}}
	}
	tracerCallee := func(idx int) Expr {
		return &Index{Obj: varExpr("$perfTracers"), Idx: intExpr(int64(idx))}
	}
	return []Stmt{
		&If{
			Cond: tracerGuardCond(5154),
			Then: []Stmt{
				&ExprStmt{Value: &Call{
					Callee: tracerCallee(5154),
					Args:   []Expr{varExpr("a0"), varExpr("a1"), varExpr("a2"), varExpr("$perfTraceStates")},
				}},
				&Return{Value: undefinedExpr()},
			},
		},
		&Assign{Target: varExpr("TAG"), Value: stringExpr("HelloManagerCaller")},
		&Assign{
			Target: &Index{Obj: varExpr("$perfTargetClasses"), Idx: intExpr(5480)},
			Value:  varExpr("Foo"),
		},
		&Assign{
			Target: &Prop{Obj: varExpr("exports"), Name: "Foo"},
			Value:  varExpr("Foo"),
		},
		&If{
			Cond: tracerGuardCond(5155),
			Then: []Stmt{
				&ExprStmt{Value: &Call{
					Callee: tracerCallee(5155),
					Args:   []Expr{varExpr("a0"), varExpr("a1"), varExpr("a2")},
				}},
			},
		},
		&Return{Value: undefinedExpr()},
	}
}

func TestModuleVarsHoistsBindingAfterPerfGuard(t *testing.T) {
	_, f, c := newPerfModuleFixture(t, true)
	main := c.Methods[2]

	decls, _ := moduleInitialDecls(f, c, main)
	var tag *modVarDecl
	for _, d := range decls {
		if d.name == "TAG" {
			tag = d
			break
		}
	}
	if tag == nil {
		t.Fatalf("TAG was not recovered through perf guard: %+v", decls)
	}
	if got := exprString(tag.value); got != `"HelloManagerCaller"` || tag.typ != "string" {
		t.Fatalf("TAG = %s (%s), want string initializer", got, tag.typ)
	}
	out := renderModuleVars(f, []*abc.Class{c}, nil)
	if !strings.Contains(out, `const TAG: string = "HelloManagerCaller";`) {
		t.Fatalf("renderModuleVars missing hoisted TAG:\n%s", out)
	}
}

func TestModuleVarsPerfGuardWithMovesAndAuditScopeVisibility(t *testing.T) {
	b, f, c := newPerfModuleFixture(t, false)
	main := c.Methods[2]
	scopeLit := b.literalID(scopeNamesLit(map[int]string{0: "TAG"}))
	msg := b.stringID("HelloManagerCaller")
	// Condition and guard body carry register-transport moves around the
	// perf tracer load, matching large modules compiled by newer compilers.
	guard := modConcat(
		modLdUndefined(), modSta(1), modMov(5, 1),
		modLdExternalModuleVar(0), modSta(1), modMov(6, 1),
		modLdObjByIndex(5154), modSta(1), modMov(6, 1),
		modMov(1, 5), modStrictNotEq(1),
	)
	jumpOff := len(guard)
	guard = append(guard, 0x4f, 0)
	body := modConcat(modLda(6), modCallRange(4, 3), modLdUndefined(), modRet())
	target := len(guard) + len(body)
	guard[jumpOff+1] = byte(target - jumpOff)
	code := modConcat(
		modNewLexWithName(1, scopeLit),
		guard,
		body,
		modAssign(modLdaStr(msg), 0),
		modRetUndefined(),
	)
	main.Code.Bytes = code
	main.Code.CodeSize = uint32(len(code))
	main.Code.NumVRegs = 8

	decls, _ := moduleInitialDecls(f, c, main)
	found := false
	for _, d := range decls {
		if d.name == "TAG" && exprString(d.value) == `"HelloManagerCaller"` {
			found = true
		}
	}
	if !found {
		t.Fatalf("TAG was not recovered through perf guard with moves: %+v", decls)
	}
	scope := newAuditScope(f, []*abc.Class{c}, nil, nil)
	if !scope.has("TAG") {
		t.Fatal("audit scope omitted recovered module variable TAG")
	}
	res := &Result{Stmts: []Stmt{&ExprStmt{Value: &Arrow{
		Params: []string{"p0"},
		Body:   []Stmt{&ExprStmt{Value: varExpr("TAG")}},
	}}}}
	counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, scope)
	if counts.FreeIdentifier != 0 {
		t.Fatalf("recovered module binding unresolved in nested method: %+v", warnings)
	}
}

func TestModuleVarsUserConditionalGuardStillBlocksHoist(t *testing.T) {
	b, f, c := newPerfModuleFixture(t, true)
	main := c.Methods[2]
	scope := b.literalID(scopeNamesLit(map[int]string{0: "TAG"}))
	flag := b.stringID("flag")
	msg := b.stringID("HelloManagerCaller")
	code := modConcat(
		modNewLexWithName(1, scope),
		modUserEarlyGuard(flag),
		modAssign(modLdaStr(msg), 0),
		modRetUndefined(),
	)
	main.Code.Bytes = code
	main.Code.CodeSize = uint32(len(code))

	decls, _ := moduleInitialDecls(f, c, main)
	for _, d := range decls {
		if d.name == "TAG" {
			t.Fatalf("conditional user guard hoisted TAG: %+v", d)
		}
	}
	if out := renderModuleVars(f, []*abc.Class{c}, nil); out != "" {
		t.Fatalf("conditional user guard emitted module vars:\n%s", out)
	}
}

func TestSuppressModuleMainPerfWrappedPureInit(t *testing.T) {
	_, f, c := newPerfModuleFixture(t, true)
	main := c.Methods[2]
	helper := c.Methods[1]
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	cache.m[helper] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{
			Target: &Prop{Obj: varExpr("exports"), Name: "Foo"},
			Value:  &Index{Obj: varExpr("a3"), Idx: intExpr(0)},
		},
		&Return{Value: undefinedExpr()},
	}}}
	cache.m[main] = &methodEntry{res: &Result{Stmts: perfModuleMainStmts()}}

	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("perf-wrapped pure module init was not suppressed")
	}
	layout := buildModuleLayout(c, nil)
	var out strings.Builder
	renderModuleLayout(&out, f, c, layout, map[string]int{}, cache, &groupBuild{}, nil, nil)
	if strings.Contains(out.String(), "$perfTraceStates") {
		t.Fatalf("compiler perfTraceStates helper was rendered:\n%s", out.String())
	}
	if !strings.Contains(out.String(), "class Foo") {
		t.Fatalf("real class wiring was not rendered:\n%s", out.String())
	}
}

func TestSuppressModuleMainRejectsUserConditionalGuard(t *testing.T) {
	_, f, c := newPerfModuleFixture(t, true)
	main := c.Methods[2]
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	userGuard := &If{
		Cond: &Bin{Op: "!==", L: undefinedExpr(), R: varExpr("flag")},
		Then: []Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("userSideEffect")}},
			&Return{Value: undefinedExpr()},
		},
	}
	cache.m[main] = &methodEntry{res: &Result{Stmts: []Stmt{
		userGuard,
		&Return{Value: undefinedExpr()},
	}}}
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("user conditional guard was accepted as perf scaffolding")
	}

	perfGuardWithUserBody := &If{
		Cond: &Bin{
			Op: "!==",
			L:  undefinedExpr(),
			R:  &Index{Obj: varExpr("$perfTracers"), Idx: intExpr(5154)},
		},
		Then: []Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("userSideEffect")}},
			&Return{Value: undefinedExpr()},
		},
	}
	cache.m[main] = &methodEntry{res: &Result{Stmts: []Stmt{
		perfGuardWithUserBody,
		&Return{Value: undefinedExpr()},
	}}}
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("perf guard with user call body was accepted")
	}
}

func TestPerfTraceStatesHelperOnlySkippedWhenMatchingSignature(t *testing.T) {
	_, f, c := newPerfModuleFixture(t, true)
	helper := c.Methods[1]
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	cache.m[helper] = &methodEntry{res: &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("userSetup")}},
		&Return{Value: undefinedExpr()},
	}}}
	if skipScaffoldMethod(f, c, helper, cache) {
		t.Fatal("unrelated user function named $perfTraceStates was skipped")
	}
	layout := buildModuleLayout(c, nil)
	var out strings.Builder
	renderModuleLayout(&out, f, c, layout, map[string]int{}, cache, &groupBuild{}, nil, nil)
	if !strings.Contains(out.String(), "function $perfTraceStates(") {
		t.Fatalf("unrelated user $perfTraceStates was omitted:\n%s", out.String())
	}
}
