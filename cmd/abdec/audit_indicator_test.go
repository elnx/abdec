package main

import (
	"encoding/json"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/decomp"
)

func TestAuditIndicatorSummaryLine(t *testing.T) {
	if got := auditIndicatorSummaryLine("x.abc", nil); got != "" {
		t.Fatalf("nil summary line = %q", got)
	}
	if got := auditIndicatorSummaryLine("x.abc", &decomp.AuditSummary{}); got != "" {
		t.Fatalf("empty indicator line = %q", got)
	}
	summary := &decomp.AuditSummary{
		Indicators: []decomp.AuditIndicatorSummary{
			{Kind: decomp.AuditIndicatorNativeCall, Count: 3},
			{Kind: decomp.AuditIndicatorFileSink, Count: 2},
		},
	}
	line := auditIndicatorSummaryLine("x.abc", summary)
	if !strings.Contains(line, "audit indicators: 5") ||
		!strings.Contains(line, "napi_call=3") ||
		!strings.Contains(line, "file_sink=2") {
		t.Fatalf("indicator line = %q", line)
	}
}

func TestAuditSummaryNewFieldsJSONOmitEmpty(t *testing.T) {
	raw, err := json.Marshal(decomp.AuditSummary{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(raw), "file_index") || strings.Contains(string(raw), "indicators") {
		t.Fatalf("empty new fields were not omitted: %s", raw)
	}
	summary := decomp.AuditSummary{
		FileIndex: []decomp.AuditFileIndexEntry{{File: "entry/src/main/ets/A.ets", FallbackMethods: 1}},
		Indicators: []decomp.AuditIndicatorSummary{
			{Kind: decomp.AuditIndicatorFileSink, Count: 2,
				TopFiles: []decomp.AuditNameCount{{Name: "entry/src/main/ets/A.ets", Count: 2}}},
		},
	}
	raw, err = json.Marshal(summary)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(raw), `"file_index"`) || !strings.Contains(string(raw), `"indicators"`) ||
		!strings.Contains(string(raw), `"file_sink"`) {
		t.Fatalf("new fields missing from JSON: %s", raw)
	}
}
