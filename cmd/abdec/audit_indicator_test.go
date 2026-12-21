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

func TestAuditIndicatorSitesJSONOmitEmpty(t *testing.T) {
	withoutSites, err := json.Marshal(decomp.AuditIndicatorSummary{
		Kind: decomp.AuditIndicatorFileSink, Count: 1,
	})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(withoutSites), `"sites"`) {
		t.Fatalf("empty sites field was not omitted: %s", withoutSites)
	}

	fileOnly, err := json.Marshal(decomp.AuditIndicatorSite{
		File: "entry/src/main/ets/A.ets", Name: "libfoo.so:doThing",
	})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(fileOnly), `"method"`) || strings.Contains(string(fileOnly), `"line"`) {
		t.Fatalf("file-level site emitted method/line: %s", fileOnly)
	}

	withSites, err := json.Marshal(decomp.AuditIndicatorSummary{
		Kind: decomp.AuditIndicatorFileSink, Count: 2,
		Sites: []decomp.AuditIndicatorSite{
			{File: "entry/src/main/ets/A.ets", Method: "build", Line: 12, Name: "openSync"},
			{File: "entry/src/main/ets/A.ets", Name: "libfoo.so:doThing"},
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	text := string(withSites)
	if !strings.Contains(text, `"sites"`) || !strings.Contains(text, `"line":12`) ||
		!strings.Contains(text, `"method":"build"`) || !strings.Contains(text, `"name":"openSync"`) {
		t.Fatalf("sites missing from JSON: %s", text)
	}

	var decoded decomp.AuditIndicatorSummary
	if err := json.Unmarshal(withSites, &decoded); err != nil {
		t.Fatal(err)
	}
	if len(decoded.Sites) != 2 || decoded.Sites[0].Line != 12 ||
		decoded.Sites[1].Method != "" || decoded.Sites[1].Line != 0 {
		t.Fatalf("decoded sites = %+v", decoded.Sites)
	}

	var legacy decomp.AuditIndicatorSummary
	if err := json.Unmarshal([]byte(`{"kind":"file_sink","count":1}`), &legacy); err != nil {
		t.Fatal(err)
	}
	if legacy.Kind != decomp.AuditIndicatorFileSink || legacy.Count != 1 || legacy.Sites != nil {
		t.Fatalf("legacy indicator JSON = %+v", legacy)
	}
}
