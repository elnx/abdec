package bench

import "testing"

func TestAggregateMetrics(t *testing.T) {
	files := []FileResult{
		{Metrics: FileMetrics{Score: 80, TokenF1: 0.8, SourceTokens: 10}},
		{Metrics: FileMetrics{Score: 0}}, // missing file: counted as zero
		{Empty: true, Metrics: FileMetrics{Score: 0, SourceTokens: 0}},
	}
	m := aggregateMetrics(files)
	if m.Score != 40 {
		t.Fatalf("score = %f, want 40", m.Score)
	}
	if m.TokenF1 != 0.4 {
		t.Fatalf("token F1 = %f, want 0.4", m.TokenF1)
	}
	if m.SourceTokens != 10 {
		t.Fatalf("source tokens = %d", m.SourceTokens)
	}
}

func TestFilterCompiledSources(t *testing.T) {
	sources := []SourceFile{
		{Rel: "entry/src/main/ets/pages/Index.ets"},
		{Rel: "entry/src/main/ets/entryability/EntryAbility.ts"},
		{Rel: "entry/src/main/ets/util/dead.ets"},
	}
	got := filterCompiledSources(sources, []string{
		"entry/src/main/ets/pages/Index.ets",
		"entry/src/main/ets/entryability/EntryAbility.ets",
	})
	if len(got) != 2 || got[0].Rel != sources[0].Rel || got[1].Rel != sources[1].Rel {
		t.Fatalf("filtered = %+v", got)
	}
	all := filterCompiledSources(sources, nil)
	if len(all) != len(sources) {
		t.Fatalf("nil compiled = %+v", all)
	}
	fallback := filterCompiledSources(sources, []string{"unrelated/path.ets"})
	if len(fallback) != len(sources) {
		t.Fatalf("fallback = %+v", fallback)
	}
}
