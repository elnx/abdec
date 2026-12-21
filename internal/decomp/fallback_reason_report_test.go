package decomp

import "testing"

func TestGroupBuildFallbackReasonBreakdown(t *testing.T) {
	var st groupBuild
	st.addMethodResult(&methodEntry{res: &Result{IR: true}})
	st.addMethodResult(&methodEntry{res: &Result{FallbackReason: "opaque region"}})
	st.addMethodResult(&methodEntry{res: &Result{FallbackReason: "opaque region"}})
	st.addMethodResult(&methodEntry{res: &Result{}})
	st.addMethodResult(&methodEntry{err: errTestFallback})
	st.addFallbackReason("arkui build")

	if st.irMethods != 1 {
		t.Fatalf("irMethods = %d, want 1", st.irMethods)
	}
	want := map[string]int{
		"opaque region":   2,
		"legacy":          1,
		"decompile error": 1,
		"arkui build":     1,
	}
	for reason, n := range want {
		if got := st.fallbackReasons[reason]; got != n {
			t.Fatalf("fallback reason %q = %d, want %d (all=%v)", reason, got, n, st.fallbackReasons)
		}
	}
}

type testFallbackError struct{}

func (testFallbackError) Error() string { return "decompile failure" }

var errTestFallback = testFallbackError{}
