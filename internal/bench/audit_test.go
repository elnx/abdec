package bench

import (
	"math"
	"testing"
)

func TestMeasureAuditMetrics(t *testing.T) {
	output := `// catch (any) elided: protected range emitted no statements
class Demo {
  value: any;
  build() {
    let $capture_a = $moduleLex_0;
    let $t0 = arg0 + v1;
    let $acc2 = realName;
    goto $L7;
    initialRender();
    observeComponentCreation2(cb);
    const fake = "catch (any) elided goto $L9 $capture_fake $t99";
  }
}
`
	m := measureAuditMetrics(output, lexArkTS([]byte(stripDecompilerArtifacts(output))))
	if m.OutputBytes != len(output) {
		t.Fatalf("output bytes = %d, want %d", m.OutputBytes, len(output))
	}
	if m.ElidedCatch != 1 || m.RawInitialRender != 1 || m.ObserveComponentCreation != 1 ||
		m.CaptureCells != 1 || m.ModuleLexCells != 1 || m.GotoLabels != 1 || m.TempNames != 2 {
		t.Fatalf("audit metrics = %+v", m)
	}
	if m.Residuals != 8 || m.AnyAnnotations != 1 {
		t.Fatalf("residuals/any = %+v", m)
	}
	if m.SyntheticTokens != 7 || m.RealTokens == 0 {
		t.Fatalf("token split = %+v", m)
	}
	wantRatio := float64(m.SyntheticTokens) / float64(m.SyntheticTokens+m.RealTokens)
	if math.Abs(m.SyntheticTokenRatio-wantRatio) > 1e-9 {
		t.Fatalf("ratio = %f, want %f", m.SyntheticTokenRatio, wantRatio)
	}
}

func TestAggregateMetricsAudit(t *testing.T) {
	files := []FileResult{
		{Metrics: FileMetrics{
			Score: 80, TokenF1: 0.8, SourceTokens: 10,
			Audit: AuditMetrics{
				OutputBytes: 100, Residuals: 3, GotoLabels: 2,
				SyntheticTokens: 1, RealTokens: 3, SyntheticTokenRatio: 0.25,
			},
		}},
		{Metrics: FileMetrics{Score: 0}}, // missing file: counted as zero
		{Empty: true, Metrics: FileMetrics{
			Audit: AuditMetrics{OutputBytes: 50, Residuals: 9},
		}},
	}
	m := aggregateMetrics(files)
	if m.Score != 40 || m.TokenF1 != 0.4 || m.SourceTokens != 10 {
		t.Fatalf("existing metrics changed: %+v", m)
	}
	if m.Audit.OutputBytes != 100 || m.Audit.Residuals != 3 || m.Audit.GotoLabels != 2 ||
		m.Audit.SyntheticTokens != 1 || m.Audit.RealTokens != 3 ||
		math.Abs(m.Audit.SyntheticTokenRatio-0.25) > 1e-9 {
		t.Fatalf("aggregated audit = %+v", m.Audit)
	}

	var merged AuditMetrics
	merged.Merge(AuditMetrics{SyntheticTokens: 1, RealTokens: 1})
	merged.Merge(AuditMetrics{SyntheticTokens: 0, RealTokens: 2})
	if merged.SyntheticTokens != 1 || merged.RealTokens != 3 ||
		math.Abs(merged.SyntheticTokenRatio-0.25) > 1e-9 {
		t.Fatalf("merged audit = %+v", merged)
	}
}

func TestCompareTextAuditDoesNotChangeScore(t *testing.T) {
	src := `function run(x) { return x + 1; }`
	base := `function run(x) {
  let y = x + 1;
  return y;
}`
	withMarker := base + "\n// catch (any) elided: protected range emitted no statements\n"
	plain := CompareText(src, base)
	marked := CompareText(src, withMarker)
	if plain.Audit.ElidedCatch != 0 || marked.Audit.ElidedCatch != 1 ||
		marked.Audit.Residuals != 1 || marked.Audit.OutputBytes != len(withMarker) {
		t.Fatalf("audit metrics = %+v / %+v", plain.Audit, marked.Audit)
	}
	if marked.Score != plain.Score || marked.TokenF1 != plain.TokenF1 ||
		marked.NgramDice != plain.NgramDice || marked.DeclRecall != plain.DeclRecall ||
		marked.StringRecall != plain.StringRecall {
		t.Fatalf("audit comment changed score fields: plain=%+v marked=%+v", plain, marked)
	}
}
