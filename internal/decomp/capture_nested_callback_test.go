package decomp

import (
	"encoding/binary"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestNamedObjectLiteralCallbackInlinesCaptureOrigin reproduces the generated
// callback-object bytecode pattern: a setup method stores its a4 argument into
// a new lexical frame and defines a named object-literal callback method that
// reads that slot. A leading method claims the callback's source suffix first
// so the callback's rendered name is deduplicated, exercising literal
// method-reference resolution through the class name map. Before the fix the
// standalone callback declared an uninitialized $capture alias.
func TestNamedObjectLiteralCallbackInlinesCaptureOrigin(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(9), // setup's a4 argument, NumVRegs=5
		lexStLexVar(0, 0),
		[]byte{0x07, 0x00, 0x05, 0x00}, // createobjectwithbuffer 0, literal id 5
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#&@0*#onMessage", code: lexRet(), numVRegs: 2},
		lexSlotFixtureMethod{name: "#&@1*#setup", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#&@1*@2*#onMessage", code: inner, numVRegs: 2, numArgs: 5},
	)
	const (
		arrayOff  = 0x160
		stringOff = 0x180
	)
	f.Data[stringOff] = byte(len("onMessage")<<1 | 1)
	copy(f.Data[stringOff+1:], "onMessage")
	pos := arrayOff
	binary.LittleEndian.PutUint32(f.Data[pos:], 4)
	pos += 4
	f.Data[pos] = 0x05 // LiteralTag LitString
	binary.LittleEndian.PutUint32(f.Data[pos+1:], stringOff)
	pos += 5
	f.Data[pos] = 0x06 // LiteralTag LitMethod
	binary.LittleEndian.PutUint32(f.Data[pos+1:], 0x1020)
	binary.LittleEndian.PutUint32(f.Data[0x34:], arrayOff)

	callback := c.Methods[2]
	before, err := Method(f, callback)
	if err != nil {
		t.Fatalf("decompile callback: %v", err)
	}
	beforeOut := StmtsToString(before.Stmts)
	if !strings.Contains(beforeOut, "let $capture_a4_e0s0: any;") {
		t.Fatalf("fixture did not reproduce uninitialized capture alias:\n%s", beforeOut)
	}

	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.get(f, m)
	}
	prepareGroupRendering(f, []*abc.Class{c}, cache)
	if !cache.inlined[callback] {
		t.Fatalf("named object-literal callback was not inlined:\n%s", StmtsToString(cache.get(f, c.Methods[1]).res.Stmts))
	}
	parentOut := StmtsToString(cache.get(f, c.Methods[1]).res.Stmts)
	if !strings.Contains(parentOut, "onMessage: (arg0_2, arg1_2) => a4") {
		t.Fatalf("callback did not bind to parent a4 binding:\n%s", parentOut)
	}
	if strings.Contains(parentOut, "$capture_") {
		t.Fatalf("parent kept an uninitialized capture alias:\n%s", parentOut)
	}
}

func TestNamedObjectLiteralCallbackAmbiguousReferenceFailsClosed(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(9),
		lexStLexVar(0, 0),
		[]byte{0x07, 0x00, 0x05, 0x00}, // createobjectwithbuffer 0, literal id 5
		[]byte{0x07, 0x00, 0x05, 0x00}, // duplicate reference to same literal
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#&@0*#onMessage", code: lexRet(), numVRegs: 2},
		lexSlotFixtureMethod{name: "#&@1*#setup", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#&@1*@2*#onMessage", code: inner, numVRegs: 2, numArgs: 5},
	)
	const (
		arrayOff  = 0x160
		stringOff = 0x180
	)
	f.Data[stringOff] = byte(len("onMessage")<<1 | 1)
	copy(f.Data[stringOff+1:], "onMessage")
	pos := arrayOff
	binary.LittleEndian.PutUint32(f.Data[pos:], 4)
	pos += 4
	f.Data[pos] = 0x05 // LiteralTag LitString
	binary.LittleEndian.PutUint32(f.Data[pos+1:], stringOff)
	pos += 5
	f.Data[pos] = 0x06 // LiteralTag LitMethod
	binary.LittleEndian.PutUint32(f.Data[pos+1:], 0x1020)
	binary.LittleEndian.PutUint32(f.Data[0x34:], arrayOff)

	callback := c.Methods[2]
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.get(f, m)
	}
	prepareGroupRendering(f, []*abc.Class{c}, cache)
	if cache.inlined[callback] {
		t.Fatalf("multiply-referenced callback must fail closed")
	}
}
