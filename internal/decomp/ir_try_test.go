package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func irTryFixtureOutput(t *testing.T, path, name string) (string, bool, string) {
	t.Helper()
	f := irOpenFixture(t, path)
	m := irFixtureMethod(t, f, name)
	reason, ok := irSupportReason(f, m)
	if !ok {
		return "", false, reason
	}
	d, ok := decompileIR(f, m)
	if !ok {
		return "", false, "support ok but decompileIR failed"
	}
	return StmtsToString(d.stmts), true, ""
}

func TestIRTryFixtureSupport(t *testing.T) {
	cases := []struct {
		path, name string
		want       string
	}{
		{
			"../../testdata/try_nested.abc", "#*#nested",
			"try {\n  try {\n    return a3.a();\n  } catch ($exception: any) {\n    return a3.b();\n  }\n} catch ($exception: any) {\n  return a3.c();\n}\n",
		},
		{
			"../../testdata/try_nested.abc", "#*#risky",
			"try {\n  if (a3 < 0) {\n    throw \"neg\";\n  }\n  return a3 + 1;\n} catch ($exception: any) {\n  return -1;\n}\n",
		},
		{
			"../../testdata/try_nested.abc", "#*#cont",
			"try {\n  // protected range folded into following statement\n} catch ($exception: any) {\n  return -1;\n}\nreturn (a3 + 1) * 2;\n",
		},
		{
			"../../testdata/finally_probe.abc", "#*#finallyReturnProbe",
			"try {\n  if (a3) {\n    return log(\"work\");\n  }\n  return a3;\n} catch ($exception: any) {\n  return log(\"caught\");\n} finally {\n  log(\"cleanup\");\n}\n",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, ok, reason := irTryFixtureOutput(t, tc.path, tc.name)
			if !ok {
				t.Fatalf("IR rejected %s: %s", tc.name, reason)
			}
			if got != tc.want {
				t.Fatalf("output:\n%s\nwant:\n%s", got, tc.want)
			}
		})
	}
	// The cleanup probe writes its continuation through a finalizer branch
	// that exits the dispatcher span; it fails closed to the legacy backend.
	if _, ok, reason := irTryFixtureOutput(t, "../../testdata/finally_probe.abc", "#*#cleanupProbe"); ok || reason != "finalizer control flow" {
		t.Fatalf("cleanupProbe = ok:%v reason:%q, want finalizer control flow", ok, reason)
	}
}

func TestIRTrySyntheticSimpleCatch(t *testing.T) {
	m := probeTryMethod("simple_catch", []byte{
		0x00,       // ldundefined
		0xfe, 0x00, // throw
		0x61, 0x00, // sta v0 (handler: exception)
		0x60, 0x00, // lda v0
		0x64, // return
	}, []abc.TryBlock{{
		StartPC: 0,
		Length:  3,
		Catches: []abc.CatchBlock{{HandlerPC: 3, CodeSize: 5}},
	}})
	d, ok := decompileIR(&abc.File{}, m)
	if !ok {
		reason, _ := irSupportReason(&abc.File{}, m)
		t.Fatalf("decompileIR rejected simple catch: %s", reason)
	}
	want := "try {\n  throw undefined;\n} catch ($exception: any) {\n  return $exception;\n}\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestIRTryCatchReadsPreTryRegister(t *testing.T) {
	// NumVRegs=1 makes register 1 the first argument a0. The catch reads it
	// after the protected throw, so the handler state must carry the value
	// from before the try instead of inventing an undefined local.
	m := &abc.Method{
		Name: "catch_pretry",
		Code: &abc.Code{
			NumVRegs: 1,
			Bytes: []byte{
				0x60, 0x01, // lda a0
				0xfe, 0x00, // throw
				0x60, 0x01, // lda a0 (handler)
				0x64, // return
			},
			TryBlocks: []abc.TryBlock{{
				StartPC: 0,
				Length:  4,
				Catches: []abc.CatchBlock{{HandlerPC: 4, CodeSize: 3}},
			}},
		},
	}
	m.Code.CodeSize = uint32(len(m.Code.Bytes))
	d, ok := decompileIR(&abc.File{}, m)
	if !ok {
		reason, _ := irSupportReason(&abc.File{}, m)
		t.Fatalf("decompileIR rejected catch_pretry: %s", reason)
	}
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "return a0;") || strings.Contains(got, "undefined") {
		t.Fatalf("catch did not read pre-try argument:\n%s", got)
	}
}

func TestIRTrySyntheticNested(t *testing.T) {
	// try { try { return 1; } catch { return 2; } } catch { return 3; }
	code := []byte{
		0x62, 0x01, 0x00, 0x00, 0x00, // ldai 1
		0x64,                         // return
		0x62, 0x02, 0x00, 0x00, 0x00, // ldai 2 (inner handler)
		0x64,
		0x62, 0x03, 0x00, 0x00, 0x00, // ldai 3 (outer handler)
		0x64,
	}
	m := probeTryMethod("nested_returns", code, []abc.TryBlock{
		{StartPC: 0, Length: 6, Catches: []abc.CatchBlock{{HandlerPC: 6, CodeSize: 6}}},
		{StartPC: 0, Length: 12, Catches: []abc.CatchBlock{{HandlerPC: 12, CodeSize: 6}}},
	})
	d, ok := decompileIR(&abc.File{}, m)
	if !ok {
		reason, _ := irSupportReason(&abc.File{}, m)
		t.Fatalf("decompileIR rejected nested synthetic try: %s", reason)
	}
	want := "try {\n  try {\n    return 1;\n  } catch ($exception: any) {\n    return 2;\n  }\n} catch ($exception: any) {\n  return 3;\n}\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestIRTrySyntheticFinally(t *testing.T) {
	// Protected body returns 42. The finalizer dispatcher runs globalThis()
	// and preserves the pending-exception rethrow check.
	code := []byte{
		0x62, 0x2a, 0x00, 0x00, 0x00, // ldai 42
		0x64,       // return
		0x61, 0x01, // sta v1 (save exception)
		0x6d,       // ldglobal
		0x29, 0x00, // callarg0
		0x70,       // ldhole
		0x61, 0x00, // sta v0
		0x60, 0x01, // lda v1
		0x10, 0x04, 0x00, // noteq v0
		0x4f, 0x06, // jeqz +6 -> returnundefined
		0x60, 0x01, // lda v1
		0xfe, 0x00, // throw
		0x65, // returnundefined
	}
	m := probeTryMethod("simple_finally", code, []abc.TryBlock{{
		StartPC: 0,
		Length:  6,
		Catches: []abc.CatchBlock{{HandlerPC: 6, CodeSize: 20}},
	}})
	reason, ok := irSupportReason(&abc.File{}, m)
	if !ok {
		t.Fatalf("support check rejected simple finally: %s", reason)
	}
	d, ok := decompileIR(&abc.File{}, m)
	if !ok {
		t.Fatal("decompileIR rejected simple finally after support check")
	}
	got := StmtsToString(d.stmts)
	for _, want := range []string{"try {", "return 42;", "} finally {", "globalThis();", "}"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	for _, bad := range []string{"$exception", "if ("} {
		if strings.Contains(got, bad) {
			t.Fatalf("dispatcher leaked %q into finally:\n%s", bad, got)
		}
	}
}

func TestIRTryFailClosedShapes(t *testing.T) {
	t.Run("shared handler", func(t *testing.T) {
		m := probeTryMethod("shared_handlers", []byte{
			0x00,       // ldundefined
			0xfe, 0x00, // throw
			0x61, 0x00, // sta v0 (handler)
			0x60, 0x00, // lda v0
			0x64, // return
		}, []abc.TryBlock{{
			StartPC: 0,
			Length:  3,
			Catches: []abc.CatchBlock{
				{HandlerPC: 3, CodeSize: 5},
				{HandlerPC: 3, CodeSize: 5},
			},
		}})
		if reason, ok := irSupportReason(&abc.File{}, m); ok || reason != "shared handler" {
			t.Fatalf("support = (%q,%v), want shared handler", reason, ok)
		}
	})
	t.Run("finalizer control flow", func(t *testing.T) {
		f := irOpenFixture(t, "../../testdata/finally_probe.abc")
		m := irFixtureMethod(t, f, "#*#cleanupProbe")
		if reason, ok := irSupportReason(f, m); ok || reason != "finalizer control flow" {
			t.Fatalf("support = (%q,%v), want finalizer control flow", reason, ok)
		}
	})
	t.Run("unreachable block", func(t *testing.T) {
		f := irOpenFixture(t, "../../testdata/control_flow.abc")
		m := irFixtureMethod(t, f, "#*#pick")
		if reason, ok := irSupportReason(f, m); ok || reason != "unreachable block" {
			t.Fatalf("support = (%q,%v), want unreachable block", reason, ok)
		}
	})
}

// guardOnlyTryBytes is a compiler super-call guard: a protected range that
// only loads a register and runs throw.ifsupernotcorrectcall, followed by a
// normal return and a pure rethrow handler.
func guardOnlyTryBytes(handlerCode []byte) ([]byte, []abc.TryBlock) {
	code := []byte{
		0x60, 0x01, // lda v1
		0xfe, 0x07, 0x00, // throw.ifsupernotcorrectcall 0
		0x65, // returnundefined
	}
	code = append(code, handlerCode...)
	return code, []abc.TryBlock{{
		StartPC: 0,
		Length:  5,
		Catches: []abc.CatchBlock{{HandlerPC: 6, CodeSize: uint32(len(handlerCode))}},
	}}
}

func TestIRTryGuardOnlyFallsBackLegacy(t *testing.T) {
	code, tries := guardOnlyTryBytes([]byte{
		0x61, 0x00, // sta v0
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
	})
	m := probeTryMethod("guard_only", code, tries)
	if reason, ok := irSupportReason(&abc.File{}, m); ok || reason != "guard-only try" {
		t.Fatalf("guard-only try support = (%q,%v), want guard-only try", reason, ok)
	}
	got, _ := decompileProbeTry(t, m)
	if strings.Contains(got, "try {") || strings.Contains(got, "elided") || strings.Contains(got, "catch") {
		t.Fatalf("guard-only try was not silently elided:\n%s", got)
	}
	if !strings.Contains(got, "return;") {
		t.Fatalf("normal continuation lost:\n%s", got)
	}
}

func TestIRTryGuardOnlyKeepsRealCatch(t *testing.T) {
	// Guard-only protected range with a real catch body must not be elided:
	// the IR rejects it so the legacy emitter preserves the catch statement.
	code, tries := guardOnlyTryBytes([]byte{
		0x62, 0x07, 0x00, 0x00, 0x00, // ldai 7
		0x64, // return
	})
	m := probeTryMethod("guard_only_real_catch", code, tries)
	if reason, ok := irSupportReason(&abc.File{}, m); ok || reason != "guard-only try" {
		t.Fatalf("guard-only real catch support = (%q,%v), want guard-only try", reason, ok)
	}
	got, _ := decompileProbeTry(t, m)
	if !strings.Contains(got, "return 7;") || !strings.Contains(got, "} catch ($exception: any) {") {
		t.Fatalf("real catch body was dropped:\n%s", got)
	}
	if strings.Contains(got, "elided") {
		t.Fatalf("real catch was marked elided:\n%s", got)
	}
}
