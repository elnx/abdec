package main

import (
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/bench"
)

func TestSummarizeAndReportAuditMetrics(t *testing.T) {
	results := []bench.CaseResult{
		{
			Name: "case-b", Files: 1, MatchedFiles: 1,
			Metrics: bench.FileMetrics{
				Score: 80, TokenF1: 0.8,
				Audit: bench.AuditMetrics{
					OutputBytes: 120, Residuals: 5, ElidedCatch: 2,
					GotoLabels: 1, CaptureCells: 1, TempNames: 1,
					AnyAnnotations: 3, SyntheticTokens: 4, RealTokens: 4,
					SyntheticTokenRatio: 0.5,
				},
			},
			FileResults: []bench.FileResult{{
				Source: "entry/src/main/ets/Index.ets", Matched: true,
				Metrics: bench.FileMetrics{
					Score: 80, TokenF1: 0.8,
					Audit: bench.AuditMetrics{
						OutputBytes: 120, Residuals: 5, ElidedCatch: 2,
						GotoLabels: 1, CaptureCells: 1, TempNames: 1,
						AnyAnnotations: 3, SyntheticTokens: 4, RealTokens: 4,
						SyntheticTokenRatio: 0.5,
					},
				},
			}},
		},
		{
			Name: "case-a", Files: 1, MatchedFiles: 1,
			Metrics: bench.FileMetrics{
				Score: 60, TokenF1: 0.6,
				Audit: bench.AuditMetrics{
					OutputBytes: 80, Residuals: 9, ElidedCatch: 4,
					GotoLabels: 2, ModuleLexCells: 1, TempNames: 2,
					AnyAnnotations: 1, SyntheticTokens: 2, RealTokens: 6,
					SyntheticTokenRatio: 0.25,
				},
			},
			FileResults: []bench.FileResult{{
				Matched: true,
				Metrics: bench.FileMetrics{
					Score: 60, TokenF1: 0.6,
					Audit: bench.AuditMetrics{
						OutputBytes: 80, Residuals: 9, ElidedCatch: 4,
						GotoLabels: 2, ModuleLexCells: 1, TempNames: 2,
						AnyAnnotations: 1, SyntheticTokens: 2, RealTokens: 6,
						SyntheticTokenRatio: 0.25,
					},
				},
			}},
		},
	}
	sum := summarize(results)
	if sum.Cases != 2 || sum.CasesOK != 2 {
		t.Fatalf("summary cases = %+v", sum)
	}
	if sum.Metrics.Audit.OutputBytes != 200 || sum.Metrics.Audit.Residuals != 14 ||
		sum.Metrics.Audit.ElidedCatch != 6 || sum.Metrics.Audit.GotoLabels != 3 ||
		sum.Metrics.Audit.CaptureCells != 1 || sum.Metrics.Audit.ModuleLexCells != 1 ||
		sum.Metrics.Audit.TempNames != 3 || sum.Metrics.Audit.AnyAnnotations != 4 ||
		sum.Metrics.Audit.SyntheticTokens != 6 || sum.Metrics.Audit.RealTokens != 10 {
		t.Fatalf("summary audit = %+v", sum.Metrics.Audit)
	}
	wantRatio := 6.0 / 16.0
	if math.Abs(sum.Metrics.Audit.SyntheticTokenRatio-wantRatio) > 1e-9 {
		t.Fatalf("synthetic ratio = %f, want %f", sum.Metrics.Audit.SyntheticTokenRatio, wantRatio)
	}

	rep := report{Tool: "abbench", Version: "test", Cases: results, Summary: sum}
	dir := t.TempDir()
	md1 := filepath.Join(dir, "one.md")
	md2 := filepath.Join(dir, "two.md")
	if err := writeMarkdown(md1, rep); err != nil {
		t.Fatal(err)
	}
	if err := writeMarkdown(md2, rep); err != nil {
		t.Fatal(err)
	}
	md, err := os.ReadFile(md1)
	if err != nil {
		t.Fatal(err)
	}
	mdAgain, err := os.ReadFile(md2)
	if err != nil {
		t.Fatal(err)
	}
	if string(md) != string(mdAgain) {
		t.Fatal("summary.md is not deterministic")
	}
	text := string(md)
	for _, want := range []string{
		"| 审计残留总数 | 14 |",
		"elided_catch=6",
		"| `: any` 标注 | 4 |",
		"## 审计残留最多的 15 个用例",
		"| case-a | 9 |",
		"| case-b | 5 |",
		"## 审计残留最多的 15 个文件",
		"entry/src/main/ets/Index.ets",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("summary.md missing %q:\n%s", want, text)
		}
	}
	if strings.Index(text, "| case-a | 9 |") > strings.Index(text, "| case-b | 5 |") {
		t.Fatalf("per-case audit table is not sorted by residuals:\n%s", text)
	}

	jsonPath := filepath.Join(dir, "bench.json")
	if err := writeJSON(jsonPath, rep); err != nil {
		t.Fatal(err)
	}
	raw, err := os.ReadFile(jsonPath)
	if err != nil {
		t.Fatal(err)
	}
	var doc struct {
		Cases []struct {
			Metrics struct {
				Audit bench.AuditMetrics `json:"audit"`
			} `json:"metrics"`
			FileResults []struct {
				Metrics struct {
					Audit bench.AuditMetrics `json:"audit"`
				} `json:"metrics"`
			} `json:"file_results"`
		} `json:"cases"`
		Summary struct {
			Metrics struct {
				Audit bench.AuditMetrics `json:"audit"`
			} `json:"metrics"`
		} `json:"summary"`
	}
	if err := json.Unmarshal(raw, &doc); err != nil {
		t.Fatal(err)
	}
	if doc.Summary.Metrics.Audit.Residuals != 14 ||
		doc.Summary.Metrics.Audit.SyntheticTokens != 6 ||
		len(doc.Cases) != 2 || len(doc.Cases[0].FileResults) != 1 ||
		doc.Cases[0].FileResults[0].Metrics.Audit.OutputBytes != 120 ||
		doc.Cases[0].FileResults[0].Metrics.Audit.Residuals != 5 {
		t.Fatalf("bench.json audit fields = %+v", doc)
	}
}
