package decomp

import (
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestResultFallbackReasonIRSuccessAndRejection checks that the IR backend
// reason is empty for supported methods and matches the support contract for
// rejected ones, deterministically across calls.
func TestResultFallbackReasonIRSuccessAndRejection(t *testing.T) {
	t.Setenv("ABDEC_IR", "1")
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	m := irFixtureMethod(t, f, "#*#pureChain")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	if !res.IR || res.FallbackReason != "" {
		t.Fatalf("IR method reason = %q (IR=%v), want empty", res.FallbackReason, res.IR)
	}

	ff := irOpenFixture(t, "../../testdata/flow_fallback.abc")
	fm := irFixtureMethod(t, ff, "#*#switchLoop")
	wantReason, ok := irSupportReason(ff, fm)
	if ok || wantReason == "" {
		t.Fatalf("fixture method unexpectedly supported: %q", wantReason)
	}
	res1, err := Method(ff, fm)
	if err != nil {
		t.Fatal(err)
	}
	res2, err := Method(ff, fm)
	if err != nil {
		t.Fatal(err)
	}
	if res1.IR || res1.FallbackReason == "" {
		t.Fatalf("fallback reason = %q, want non-empty", res1.FallbackReason)
	}
	if res1.FallbackReason != wantReason || res1.FallbackReason != res2.FallbackReason {
		t.Fatalf("fallback reason not deterministic: %q vs %q vs %q", res1.FallbackReason, wantReason, res2.FallbackReason)
	}
}

// TestResultFallbackReasonAsyncLowering verifies the fallback reason for an
// async-lowered method is populated from the support contract (either the
// bytecode precheck opcode rejection or the CFG generator/async feature test).
func TestResultFallbackReasonAsyncLowering(t *testing.T) {
	t.Setenv("ABDEC_IR", "1")
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	m := irFixtureMethod(t, f, "#*#awaitUse")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	if res.IR {
		t.Fatal("async method unexpectedly used IR")
	}
	if res.FallbackReason == "" {
		t.Fatal("async method fallback reason is empty")
	}
}

// TestResultFallbackReasonUserLessAndDisabled covers the empty reason for a
// method with no code and the explicit disabled-backend reason.
func TestResultFallbackReasonUserLessAndDisabled(t *testing.T) {
	for _, m := range []*abc.Method{
		nil,
		{Name: "empty"},
		{Name: "zero_len", Code: &abc.Code{}},
	} {
		if m == nil {
			continue
		}
		res, err := Method(&abc.File{}, m)
		if err != nil {
			t.Fatal(err)
		}
		if res.FallbackReason != "" {
			t.Fatalf("user-less method reason = %q, want empty", res.FallbackReason)
		}
	}

	t.Setenv("ABDEC_IR", "0")
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	m := irFixtureMethod(t, f, "#*#pureChain")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	if res.IR {
		t.Fatal("disabled IR backend still reported IR")
	}
	if res.FallbackReason != "ir disabled" {
		t.Fatalf("disabled reason = %q, want ir disabled", res.FallbackReason)
	}
}
