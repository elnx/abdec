package main

import (
	"encoding/json"
	"flag"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/decomp"
	"github.com/elnx/abdec/internal/project"
)

func TestRunDecompilesABC(t *testing.T) {
	out := t.TempDir()
	oldArgs := os.Args
	os.Args = []string{"abdec", "-in", "../../testdata/structure_default_api.abc", "-out", out, "-jobs", "2"}
	defer func() { os.Args = oldArgs }()

	if err := run(); err != nil {
		t.Fatal(err)
	}

	raw, err := os.ReadFile(filepath.Join(out, "abdec-report.json"))
	if err != nil {
		t.Fatal(err)
	}
	var rep report
	if err := json.Unmarshal(raw, &rep); err != nil {
		t.Fatal(err)
	}
	if rep.Kind != "abc" || len(rep.ABC) != 1 {
		t.Fatalf("unexpected report: %+v", rep)
	}
	a := rep.ABC[0]
	if a.Version != "12.0.2.0" || a.Classes != 1 || a.Methods != 9 || a.Files != 1 {
		t.Fatalf("unexpected abc report: %+v", a)
	}
	if len(rep.Outputs) != 2 {
		t.Fatalf("outputs = %v", rep.Outputs)
	}

	src, err := os.ReadFile(filepath.Join(out, "entry", "src", "main", "ets", "_GLOBAL.ets"))
	if err != nil {
		t.Fatal(err)
	}
	golden, err := os.ReadFile("../../testdata/structure_default_api.ets")
	if err != nil {
		t.Fatal(err)
	}
	if string(src) != string(golden) {
		t.Fatalf("generated source differs from golden file:\n%s", src)
	}
}

func TestAuditSummaryAndReportFields(t *testing.T) {
	counts := decomp.AuditWarningCounts{UninitializedCapture: 2, FreeIdentifier: 1}
	line := auditSummaryLine("x.abc", &counts)
	if !strings.Contains(line, "audit warnings: 3") ||
		!strings.Contains(line, "uninitialized_capture=2") ||
		!strings.Contains(line, "free_identifier=1") {
		t.Fatalf("summary line = %q", line)
	}
	if got := auditSummaryLine("x.abc", &decomp.AuditWarningCounts{}); got != "" {
		t.Fatalf("empty summary = %q", got)
	}

	out := t.TempDir()
	w := project.New(out)
	summary := &decomp.AuditSummary{
		Total:    3,
		Kinds:    []decomp.AuditKindSummary{{Kind: decomp.AuditFreeIdentifier, Count: 1, TopNames: []decomp.AuditNameCount{{Name: "$t0", Count: 1}}}},
		TopFiles: []decomp.AuditFileSummary{{File: "entry/src/main/ets/Index.ets", Warnings: 3, Methods: 2, IRMethods: 1, FallbackMethods: 1}},
		IgnoredAmbient: &decomp.AuditAmbientSummary{
			Total:       2,
			GlobalProbe: 2,
			TopNames:    []decomp.AuditNameCount{{Name: "Ambient", Count: 2}},
		},
		Residuals: &decomp.AuditResidualSummary{
			Total: 4,
			Kinds: []decomp.AuditResidualKindSummary{
				{Kind: decomp.AuditResidualElidedCatch, Count: 3},
				{Kind: decomp.AuditResidualTempName, Count: 1},
			},
		},
	}
	if line := auditResidualSummaryLine("x.abc", summary); !strings.Contains(line, "audit residuals: 4") ||
		!strings.Contains(line, "elided_catch=3") {
		t.Fatalf("residual summary line = %q", line)
	}
	if line := auditResidualSummaryLine("x.abc", nil); line != "" {
		t.Fatalf("nil residual summary line = %q", line)
	}
	rep := report{
		Tool: "abdec",
		ABC: []abcReport{{
			Source:             "x.abc",
			AuditWarningCounts: &counts,
			AuditWarnings: []decomp.AuditWarning{{
				File: "entry/src/main/ets/Index.ets", Method: "probe",
				Kind: decomp.AuditUninitializedCapture, Detail: "$capture_a2 is read without an initializer",
			}},
			AuditSummary: summary,
		}},
	}
	if err := writeReport(w, &rep); err != nil {
		t.Fatal(err)
	}
	raw, err := os.ReadFile(filepath.Join(out, "abdec-report.json"))
	if err != nil {
		t.Fatal(err)
	}
	var doc struct {
		ABC []struct {
			Counts  map[string]int `json:"audit_warning_counts"`
			Warning []struct {
				File   string `json:"file"`
				Method string `json:"method"`
				Kind   string `json:"kind"`
				Detail string `json:"detail"`
			} `json:"audit_warnings"`
			Summary *decomp.AuditSummary `json:"audit_summary"`
		} `json:"abc"`
	}
	if err := json.Unmarshal(raw, &doc); err != nil {
		t.Fatal(err)
	}
	if len(doc.ABC) != 1 || doc.ABC[0].Counts["uninitialized_capture"] != 2 ||
		doc.ABC[0].Counts["free_identifier"] != 1 {
		t.Fatalf("report counts = %+v", doc.ABC)
	}
	if len(doc.ABC[0].Warning) != 1 || doc.ABC[0].Warning[0].Method != "probe" ||
		doc.ABC[0].Warning[0].Kind != decomp.AuditUninitializedCapture {
		t.Fatalf("report warnings = %+v", doc.ABC[0].Warning)
	}
	if doc.ABC[0].Summary == nil || doc.ABC[0].Summary.Total != 3 ||
		len(doc.ABC[0].Summary.TopFiles) != 1 || doc.ABC[0].Summary.TopFiles[0].FallbackMethods != 1 {
		t.Fatalf("report summary = %+v", doc.ABC[0].Summary)
	}
	if got := doc.ABC[0].Summary.IgnoredAmbient; got == nil || got.Total != 2 || got.GlobalProbe != 2 ||
		len(got.TopNames) != 1 || got.TopNames[0].Name != "Ambient" {
		t.Fatalf("report ignored ambient = %+v", got)
	}
	if got := doc.ABC[0].Summary.Residuals; got == nil || got.Total != 4 || len(got.Kinds) != 2 ||
		got.Kinds[0].Kind != decomp.AuditResidualElidedCatch || got.Kinds[0].Count != 3 {
		t.Fatalf("report residuals = %+v", got)
	}
	if got := doc.ABC[0].Summary.Total; got != 3 {
		t.Fatalf("residuals inflated warning total: %d", got)
	}

	empty := report{Tool: "abdec", ABC: []abcReport{{Source: "y.abc"}}}
	raw, err = json.Marshal(empty)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(raw), "audit_warning") || strings.Contains(string(raw), "audit_summary") {
		t.Fatalf("empty audit fields were not omitted: %s", raw)
	}
}

func TestRunPrintsAuditSummary(t *testing.T) {
	out := t.TempDir()
	oldArgs := os.Args
	oldStdout := os.Stdout
	oldFlags := flag.CommandLine
	flag.CommandLine = flag.NewFlagSet("abdec-test", flag.ExitOnError)
	defer func() { flag.CommandLine = oldFlags }()
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	os.Args = []string{"abdec", "-in", "../../testdata/finally_probe.abc", "-out", out, "-jobs", "1"}
	os.Stdout = w
	runErr := run()
	w.Close()
	os.Stdout = oldStdout
	os.Args = oldArgs
	data, readErr := io.ReadAll(r)
	r.Close()
	if runErr != nil {
		t.Fatal(runErr)
	}
	if readErr != nil {
		t.Fatal(readErr)
	}
	if !strings.Contains(string(data), "audit warnings: 2 (free_identifier=2)") {
		t.Fatalf("CLI output missing audit summary:\n%s", data)
	}
	raw, err := os.ReadFile(filepath.Join(out, "abdec-report.json"))
	if err != nil {
		t.Fatal(err)
	}
	var rep report
	if err := json.Unmarshal(raw, &rep); err != nil {
		t.Fatal(err)
	}
	if len(rep.ABC) != 1 || rep.ABC[0].AuditWarningCounts == nil ||
		rep.ABC[0].AuditWarningCounts.FreeIdentifier != 2 || len(rep.ABC[0].AuditWarnings) == 0 {
		t.Fatalf("report missing audit fields: %+v", rep.ABC)
	}
	if rep.ABC[0].AuditSummary == nil || rep.ABC[0].AuditSummary.Total != 2 ||
		len(rep.ABC[0].AuditSummary.TopFiles) == 0 {
		t.Fatalf("report missing audit summary: %+v", rep.ABC[0].AuditSummary)
	}
}
