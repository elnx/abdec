package decomp

import (
	"os"
	"reflect"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestAuditSummaryKeepsCompleteCountsBeyondSampleQuota(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	for i := range 20 {
		detail := `unresolved identifier "$t0"`
		if i >= 12 {
			detail = `unresolved identifier "$t1"`
		}
		s.addAt("probe", i, AuditFreeIdentifier, detail)
	}
	s.addAtOrigin("probe", 1, AuditUninitializedCapture, "$capture_a4 is read without an initializer", auditOriginRendered)
	s.addAtOrigin("raw", 2, AuditFreeIdentifier, `unresolved identifier "$t0"`, auditOriginRaw)
	warnings, counts := s.result()
	if len(warnings) > maxAuditWarningsPerFile || counts.FreeIdentifier != 21 {
		t.Fatalf("counts=%+v warnings=%d", counts, len(warnings))
	}
	builder := newAuditSummaryBuilder()
	builder.addFile("entry/src/main/ets/Test.ets", 10, 7, counts, s.summarySnapshot())
	summary := builder.build()
	if summary == nil || summary.Total != counts.Total() {
		t.Fatalf("summary = %+v, counts = %+v", summary, counts)
	}
	if summary.Methods != 10 || summary.IRMethods != 7 || summary.FallbackMethods != 3 {
		t.Fatalf("confidence summary = %+v", summary)
	}
	if summary.RawWarnings != 1 || summary.RenderedWarnings != 1 {
		t.Fatalf("raw/rendered = %d/%d", summary.RawWarnings, summary.RenderedWarnings)
	}
	if len(summary.Kinds) != 2 {
		t.Fatalf("kinds = %+v", summary.Kinds)
	}
	var free, capture *AuditKindSummary
	for i := range summary.Kinds {
		switch summary.Kinds[i].Kind {
		case AuditFreeIdentifier:
			free = &summary.Kinds[i]
		case AuditUninitializedCapture:
			capture = &summary.Kinds[i]
		}
	}
	if free == nil || free.Count != 21 || len(free.TopNames) == 0 ||
		free.TopNames[0].Name != "$t0" || free.TopNames[0].Count != 13 ||
		len(free.TopNames) < 2 || free.TopNames[1].Name != "$t1" || free.TopNames[1].Count != 8 {
		t.Fatalf("free kind summary = %+v", free)
	}
	if capture == nil || capture.Count != 1 || len(capture.TopNames) != 1 ||
		capture.TopNames[0].Name != "$capture_a4" || capture.TopNames[0].Count != 1 {
		t.Fatalf("capture kind summary = %+v", capture)
	}
	if len(summary.TopFiles) != 1 || summary.TopFiles[0].Warnings != 22 ||
		summary.TopFiles[0].FallbackMethods != 3 {
		t.Fatalf("top files = %+v", summary.TopFiles)
	}
	if len(summary.TopMethods) == 0 || summary.TopMethods[0].Method != "probe" || summary.TopMethods[0].Count != 21 {
		t.Fatalf("top methods = %+v", summary.TopMethods)
	}
}

func TestAuditSummaryIgnoredAmbientSeparateFromTotal(t *testing.T) {
	fileA := newAuditSession("entry/src/main/ets/A.ets", nil)
	fileA.addAt("probe", 1, AuditFreeIdentifier, `unresolved identifier "real"`)
	fileA.addAmbientProbe("probe", "AmbientZ")
	fileA.addAmbientProbe("probe", "AmbientZ")
	fileA.addAmbientProbe("other", "AmbientA")

	fileB := newAuditSession("entry/src/main/ets/B.ets", nil)
	fileB.addAmbientProbe("probe", "AmbientZ")

	warningsA, countsA := fileA.result()
	warningsB, countsB := fileB.result()
	if len(warningsA) != 1 || len(warningsB) != 0 {
		t.Fatalf("warnings A=%+v B=%+v", warningsA, warningsB)
	}
	builder := newAuditSummaryBuilder()
	builder.addFile("entry/src/main/ets/A.ets", 4, 3, countsA, fileA.summarySnapshot())
	builder.addFile("entry/src/main/ets/B.ets", 2, 2, countsB, fileB.summarySnapshot())
	summary := builder.build()
	if summary == nil {
		t.Fatal("missing summary")
	}
	if summary.Total != countsA.Total()+countsB.Total() || summary.Total != 1 {
		t.Fatalf("summary total = %d, counts = %d", summary.Total, countsA.Total()+countsB.Total())
	}
	if summary.IgnoredAmbient == nil || summary.IgnoredAmbient.Total != 4 ||
		summary.IgnoredAmbient.GlobalProbe != 4 {
		t.Fatalf("ignored ambient = %+v", summary.IgnoredAmbient)
	}
	if len(summary.IgnoredAmbient.TopNames) != 2 ||
		summary.IgnoredAmbient.TopNames[0].Name != "AmbientZ" || summary.IgnoredAmbient.TopNames[0].Count != 3 ||
		summary.IgnoredAmbient.TopNames[1].Name != "AmbientA" || summary.IgnoredAmbient.TopNames[1].Count != 1 {
		t.Fatalf("ignored ambient names = %+v", summary.IgnoredAmbient.TopNames)
	}
	if len(summary.IgnoredAmbient.TopFiles) != 2 ||
		summary.IgnoredAmbient.TopFiles[0].Name != "entry/src/main/ets/A.ets" ||
		summary.IgnoredAmbient.TopFiles[0].Count != 3 ||
		summary.IgnoredAmbient.TopFiles[1].Name != "entry/src/main/ets/B.ets" ||
		summary.IgnoredAmbient.TopFiles[1].Count != 1 {
		t.Fatalf("ignored ambient files = %+v", summary.IgnoredAmbient.TopFiles)
	}
	if len(summary.IgnoredAmbient.TopMethods) != 3 ||
		summary.IgnoredAmbient.TopMethods[0].File != "entry/src/main/ets/A.ets" ||
		summary.IgnoredAmbient.TopMethods[0].Method != "probe" ||
		summary.IgnoredAmbient.TopMethods[0].Count != 2 ||
		summary.IgnoredAmbient.TopMethods[1].File != "entry/src/main/ets/A.ets" ||
		summary.IgnoredAmbient.TopMethods[1].Method != "other" ||
		summary.IgnoredAmbient.TopMethods[1].Count != 1 ||
		summary.IgnoredAmbient.TopMethods[2].File != "entry/src/main/ets/B.ets" ||
		summary.IgnoredAmbient.TopMethods[2].Method != "probe" ||
		summary.IgnoredAmbient.TopMethods[2].Count != 1 {
		t.Fatalf("ignored ambient methods = %+v", summary.IgnoredAmbient.TopMethods)
	}
	// A file with only ignored-ambient accounting still produces a report
	// summary whose warning total stays zero.
	ambientOnly := newAuditSummaryBuilder()
	_, ambientCounts := fileB.result()
	ambientOnly.addFile("entry/src/main/ets/B.ets", 1, 1, ambientCounts, fileB.summarySnapshot())
	ambientSummary := ambientOnly.build()
	if ambientSummary == nil || ambientSummary.Total != 0 ||
		ambientSummary.IgnoredAmbient == nil || ambientSummary.IgnoredAmbient.Total != 1 {
		t.Fatalf("ambient-only summary = %+v", ambientSummary)
	}
}

func TestAuditSummaryNameExtraction(t *testing.T) {
	cases := []struct {
		kind, detail, want string
	}{
		{AuditFreeIdentifier, `unresolved identifier "$t12"`, "$t12"},
		{AuditUnboundCapture, "$capture_missing is read without a declaration or assignment", "$capture_missing"},
		{AuditUninitializedCapture, "$lex0_0 is read without an initializer (rendered text)", "$lex0_0"},
		{AuditUndefinedPropertyAccess, "property access on undefined: undefined.release", "undefined.release"},
		{AuditUndeclaredBackingMember, "undeclared backing member this.__state", "this.__state"},
		{AuditSuspiciousCondition, "constant comparison: undefined != undefined", "undefined != undefined"},
		{AuditEmptyIfBranch, "if has empty then branch: v8.isNegative()", "v8.isNegative()"},
		{AuditIdenticalTernaryArms, "ternary has identical arms: this.record", "this.record"},
		{AuditUnresolvedLabel, "goto $L9 has no matching label", "$L9"},
		{AuditUnstructuredControlFlow, "// unstructured catch", "unstructured catch"},
		{AuditUnsupportedOpcode, "// unsupported mov at 0x1", "unsupported mov at 0x1"},
	}
	for _, tc := range cases {
		if got := auditSummaryName(tc.kind, tc.detail); got != tc.want {
			t.Errorf("%s name(%q) = %q, want %q", tc.kind, tc.detail, got, tc.want)
		}
	}
	long := strings.Repeat("x", maxAuditSummaryNameLen+20)
	if got := truncateAuditSummaryName(long); len(got) > maxAuditSummaryNameLen || !strings.HasSuffix(got, "...") {
		t.Fatalf("truncated name len=%d name=%q", len(got), got)
	}
}

func TestBuildProjectAuditSummaryDeterministic(t *testing.T) {
	open := func() *abc.File {
		data, err := os.ReadFile("../../testdata/finally_probe.abc")
		if err != nil {
			t.Fatal(err)
		}
		f, err := abc.Open(data)
		if err != nil {
			t.Fatal(err)
		}
		return f
	}
	_, one, _ := BuildProjectWithWorkers(open(), "finally_probe.abc", "entry", 1)
	_, many, _ := BuildProjectWithWorkers(open(), "finally_probe.abc", "entry", 8)
	if one.AuditSummary == nil || many.AuditSummary == nil {
		t.Fatalf("missing audit summary: %+v %+v", one.AuditSummary, many.AuditSummary)
	}
	if !reflect.DeepEqual(one.AuditSummary, many.AuditSummary) {
		t.Fatalf("audit summary differs by worker count:\n%+v\n%+v", one.AuditSummary, many.AuditSummary)
	}
	if one.AuditSummary.Total != one.AuditWarningCounts.Total() {
		t.Fatalf("summary total=%d counts=%d", one.AuditSummary.Total, one.AuditWarningCounts.Total())
	}
	if one.AuditSummary.Methods != one.Methods || one.AuditSummary.IRMethods != one.IRMethods ||
		one.AuditSummary.FallbackMethods != one.Methods-one.IRMethods {
		t.Fatalf("summary confidence mismatch: %+v stats=%+v", one.AuditSummary, one)
	}
	if len(one.AuditSummary.Kinds) == 0 || len(one.AuditSummary.TopFiles) == 0 ||
		len(one.AuditSummary.TopMethods) == 0 {
		t.Fatalf("summary lacks offenders: %+v", one.AuditSummary)
	}
	// Existing sample and count fields stay populated and unchanged.
	if len(one.AuditWarnings) == 0 {
		t.Fatalf("audit warning sample disappeared: %+v", one)
	}
}
