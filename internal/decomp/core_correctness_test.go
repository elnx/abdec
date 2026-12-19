package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func backendOutputFile(t *testing.T, f *abc.File, m *abc.Method, ir string) string {
	t.Helper()
	t.Setenv("ABDEC_IR", ir)
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	return StmtsToString(res.Stmts)
}

func backendOutputAllowFallback(t *testing.T, m *abc.Method, ir string) string {
	t.Helper()
	return backendOutputFile(t, &abc.File{}, m, ir)
}

// TestSuperCallForwardAllArgsSetsThis covers constructors lowered as
// callruntime.supercallforwardallargs a0; sta v0; stobjbyname state v0:
// the runtime call must leave `this` in the accumulator, otherwise the store
// targets `undefined` and later property stores lose the receiver.
func TestSuperCallForwardAllArgsSetsThis(t *testing.T) {
	code := []byte{
		0xfb, 0x19, 0x04, // callruntime.supercallforwardallargs a0 (v4)
		0x61, 0x00, // sta v0
		0x62, 0x07, 0x00, 0x00, 0x00, // ldai 7
		0x43, 0x00, 0x00, 0x00, 0x00, // stobjbyname "state", v0
		0x64, // return
	}
	m := syntheticMethod(5, "ctor", code)
	f := syntheticStringFile("state")
	for _, ir := range []string{"0", "1"} {
		t.Run("ABDEC_IR="+ir, func(t *testing.T) {
			got := binaryBackendOutput(t, f, m, ir)
			for _, want := range []string{"super(...arguments);", "this.state = 7;"} {
				if !strings.Contains(got, want) {
					t.Fatalf("output missing %q:\n%s", want, got)
				}
			}
			if strings.Contains(got, "undefined") {
				t.Fatalf("super call dropped `this` from the accumulator:\n%s", got)
			}
		})
	}
}

// TestIROrCascadeKeepsAllComparisons reproduces the WeChat u48.ts:29 shape:
// three equality tests chained by short-circuit jumps whose first target
// resumes at the second test's `lda v0`. Fresh Phis at the shared join must
// keep both incoming comparisons instead of sharing one overwritten slice.
func TestIROrCascadeKeepsAllComparisons(t *testing.T) {
	code := []byte{
		0x62, 1, 0, 0, 0, // ldai 1
		0x28, 0, 8, // stricteq 0, a3 (v8)
		0x61, 0, // sta v0
		0xfb, 0x13, 1, // callruntime.istrue 1
		0x51, 12, // jnez +12 -> 0x19 (25)
		0x62, 2, 0, 0, 0, // ldai 2
		0x28, 2, 8, // stricteq 2, a3
		0x61, 0, // sta v0
		0x60, 0, // lda v0
		0xfb, 0x13, 3, // callruntime.istrue 3
		0x51, 12, // jnez +12 -> 0x2a (42)
		0x62, 10, 0, 0, 0, // ldai 10
		0x28, 4, 8, // stricteq 4, a3
		0x61, 0, // sta v0
		0x60, 0, // lda v0
		0x64, // return
	}
	m := syntheticMethod(5, "orCascade", code)
	legacy := binaryBackendOutput(t, &abc.File{}, m, "0")
	if !strings.Contains(legacy, "let v0: boolean = a3 === 1;") ||
		!strings.Contains(legacy, "v0 = a3 === 2;") ||
		!strings.Contains(legacy, "v0 = a3 === 10;") {
		t.Fatalf("legacy output lost a comparison:\n%s", legacy)
	}
	irOut := binaryBackendOutput(t, &abc.File{}, m, "1")
	for _, want := range []string{"a3 === 1", "a3 === 2", "a3 === 10"} {
		if !strings.Contains(irOut, want) {
			t.Fatalf("IR output dropped %q:\n%s", want, irOut)
		}
	}
	if strings.Contains(irOut, "? a3 : a3") || strings.Contains(irOut, "? a3: a3") {
		t.Fatalf("IR ternary copied the compared operand into both arms:\n%s", irOut)
	}
	// Both ternary arms must remain comparisons rather than the copied `a3`
	// operand the shared incoming-slice bug produced.
	if strings.Contains(irOut, "? a3 :") || strings.Contains(irOut, ": a3;") {
		t.Fatalf("IR ternary arm is a copied operand:\n%s", irOut)
	}
}

// TestSharedJoinShortCircuitWithConditionalBody covers the protobuf/optional
// chain shape where two short-circuit tests share a join and the success body
// itself starts with a conditional. The nested body must appear once, with no
// empty inverted else arm.
func TestSharedJoinShortCircuitWithConditionalBody(t *testing.T) {
	cases := []struct {
		name string
		op   byte
		cond string
	}{
		{"or", 0x13, "a3 || a4"},
		{"and", 0x14, "a3 && a4"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			code := []byte{
				0x60, 8, // lda a3
				0xfb, tc.op, 0, // istrue/isfalse
				0x51, 9, // jnez -> BODY (offset 14)
				0x60, 9, // lda a4
				0xfb, 0x14, 1, // isfalse
				0x51, 16, // jnez -> REST (offset 28)
				0x60, 10, // BODY: lda a5
				0xfb, 0x14, 2, // isfalse
				0x51, 9, // jnez -> REST (offset 28)
				0x62, 7, 0, 0, 0, // ldai 7
				0x61, 0, // sta v0
				0x60, 0, // REST: lda v0
				0x64, // return
			}
			// `a3 || a4` uses istrue for the first test and isfalse for the
			// second; `a3 && a4` uses isfalse for both.
			if tc.name == "and" {
				code[3] = 0x14
				code[6] = 23 // first falsy test jumps to REST (offset 28)
			}
			m := syntheticMethod(5, "sharedJoin_"+tc.name, code)
			for _, ir := range []string{"0", "1"} {
				t.Run("ABDEC_IR="+ir, func(t *testing.T) {
					got := backendOutputAllowFallback(t, m, ir)
					if tc.name == "or" {
						if !strings.Contains(got, "if (a3 || a4) {") {
							t.Fatalf("expected combined OR condition in:\n%s", got)
						}
					} else if !strings.Contains(got, "if (a3 && a4) {") &&
						!(strings.Contains(got, "if (a3) {") && strings.Contains(got, "if (a4) {")) {
						t.Fatalf("expected AND condition in:\n%s", got)
					}
					if !strings.Contains(got, "if (a5) {") || !strings.Contains(got, "v0 = 7;") {
						t.Fatalf("nested conditional body was lost:\n%s", got)
					}
					if strings.Contains(got, "if (!a3)") || strings.Contains(got, "if (a4) {\n  }") || strings.Contains(got, "{\n}") {
						t.Fatalf("produced an empty inverted else arm:\n%s", got)
					}
				})
			}
		})
	}
}

// TestSharedJoinRealWeChatShapes reproduces the two WeChat control-flow
// shapes that expose empty-else mis-structuring: an accumulator-only first
// test with a called second operand (b55 encode), and a call-prologue first
// test with a register-only second test (u48 optional chain).
func TestSharedJoinRealWeChatShapes(t *testing.T) {
	t.Run("accumulator_test_call_operand", func(t *testing.T) {
		// if (a3 || a3.hasProperty(0)) { if (a3.body !== undefined) v2 = 7; }
		// return v2;
		code := []byte{
			0x60, 8, // 0: lda a3
			0xfb, 0x13, 0, // 2: callruntime.istrue
			0x4d, 2, // 5: jmp -> 7 (block split)
			0xfb, 0x13, 1, // 7: callruntime.istrue (incoming accumulator)
			0x51, 28, // 10: jnez -> 38 BODY
			0x60, 8, // 12: lda a3
			0x42, 0, 0, 0, // 14: ldobjbyname "hasProperty"
			0x61, 0, // 18: sta v0
			0x62, 0, 0, 0, 0, // 20: ldai 0
			0x61, 1, // 25: sta v1
			0x60, 0, // 27: lda v0
			0x2e, 0, 8, 1, // 29: callthis1 a3, v1
			0xfb, 0x14, 2, // 33: callruntime.isfalse
			0x51, 23, // 36: jnez -> 59 REST
			0x60, 8, // 38: lda a3
			0x42, 0, 1, 0, // 40: ldobjbyname "body"
			0x61, 0, // 44: sta v0
			0x00,       // 46: ldundefined
			0x27, 0, 0, // 47: strictnoteq v0
			0x4f, 9, // 50: jeqz -> 59 REST
			0x62, 7, 0, 0, 0, // 52: ldai 7
			0x61, 2, // 57: sta v2
			0x60, 2, // 59: lda v2
			0x64, // 61: return
		}
		m := syntheticMethod(5, "b55Like", code)
		f := syntheticStringFile("hasProperty", "body")
		for _, ir := range []string{"0", "1"} {
			got := backendOutputFile(t, f, m, ir)
			if !strings.Contains(got, "|| a3.hasProperty(0)") {
				t.Fatalf("IR=%s missing short-circuit call operand:\n%s", ir, got)
			}
			if !strings.Contains(got, "if (a3.body !== undefined)") || !strings.Contains(got, "v2 = 7;") {
				t.Fatalf("IR=%s lost nested conditional body:\n%s", ir, got)
			}
			if strings.Contains(got, "if (a3.hasProperty(0) {\n  }") || strings.Contains(got, "else {") {
				t.Fatalf("IR=%s produced an empty else arm:\n%s", ir, got)
			}
		}
	})

	t.Run("call_prologue_register_test", func(t *testing.T) {
		// v0 = a3.foo(); v0 = v0 !== null && v0 !== undefined ?
		// v0.enable : undefined; if (v0 === null || v0 === undefined) v0 = false;
		// return v0;
		code := []byte{
			0x60, 8, // 0: lda a3
			0x42, 0, 0, 0, // 2: ldobjbyname "foo"
			0x61, 1, // 6: sta v1
			0x60, 1, // 8: lda v1
			0x2d, 0, 8, // 10: callthis0 a3
			0x61, 0, // 13: sta v0
			0x01, 0x27, 0, 0, // 15: ldnull; strictnoteq v0
			0x4f, 8, // 19: jeqz -> 27 FALSE
			0x00, 0x27, 0, 0, // 21: ldundefined; strictnoteq v0
			0x51, 7, // 25: jnez -> 32 TRUE
			0x00, 0x61, 0, // 27: ldundefined; sta v0
			0x4d, 10, // 30: jmp -> 40 JOIN
			0x60, 0, // 32: lda v0
			0x42, 0, 1, 0, // 34: ldobjbyname "enable"
			0x61, 0, // 38: sta v0
			0x01, 0x28, 0, 0, // 40: ldnull; stricteq v0
			0x51, 8, // 44: jnez -> 52 FALSE2
			0x00, 0x28, 0, 0, // 46: ldundefined; stricteq v0
			0x4f, 5, // 50: jeqz -> 55 RETURN
			0x03, 0x61, 0, // 52: ldfalse; sta v0
			0x60, 0, // 55: lda v0
			0x64, // 57: return
		}
		m := syntheticMethod(5, "u48Like", code)
		f := syntheticStringFile("foo", "enable")
		for _, ir := range []string{"0", "1"} {
			got := backendOutputFile(t, f, m, ir)
			if !strings.Contains(got, "!== null && ") || !strings.Contains(got, "!== undefined") {
				t.Fatalf("IR=%s missing optional-chain condition:\n%s", ir, got)
			}
			if !strings.Contains(got, ".enable") || strings.Contains(got, "undefined.enable") {
				t.Fatalf("IR=%s misplaced optional-chain receiver:\n%s", ir, got)
			}
			if strings.Contains(got, "if (v0 !== undefined) {\n  }") || strings.Contains(got, "{\n  }") {
				t.Fatalf("IR=%s produced an empty else arm:\n%s", ir, got)
			}
			if !strings.Contains(got, "v0 === null || v0 === undefined") {
				t.Fatalf("IR=%s lost nullish fallback:\n%s", ir, got)
			}
		}
	})
}
