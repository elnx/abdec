package bench

import (
	"path/filepath"
	"time"
)

// FileResult is the comparison of one source file with its decompiled output.
type FileResult struct {
	Source  string      `json:"source"`
	Output  string      `json:"output,omitempty"`
	Matched bool        `json:"matched"`
	Exact   bool        `json:"exact,omitempty"`
	Empty   bool        `json:"empty,omitempty"`
	Error   string      `json:"error,omitempty"`
	Metrics FileMetrics `json:"metrics"`
}

// CaseResult is one corpus case after decompilation and comparison.
type CaseResult struct {
	Name          string       `json:"name"`
	HAP           string       `json:"hap"`
	HAPBundle     string       `json:"hap_bundle,omitempty"`
	Bundle        string       `json:"source_bundle,omitempty"`
	BundleMatched bool         `json:"bundle_matched"`
	SourceRoot    string       `json:"source_root"`
	ProjectFiles  int          `json:"project_files"`
	Files         int          `json:"files"`
	MatchedFiles  int          `json:"matched_files"`
	EmptyFiles    int          `json:"empty_files"`
	Error         string       `json:"error,omitempty"`
	ElapsedMS     int64        `json:"elapsed_ms"`
	Metrics       FileMetrics  `json:"metrics"`
	FileResults   []FileResult `json:"file_results,omitempty"`
}

// EvaluateCase decompiles c.HAP into outDir and compares every source file
// with its decompiled counterpart. Missing files count as zero so that file
// coverage is part of the score.
func EvaluateCase(c *Case, outDir string, workers int) (res CaseResult) {
	start := time.Now()
	res = CaseResult{
		Name:          c.Name,
		HAP:           c.HAP,
		HAPBundle:     c.HAPBundle,
		Bundle:        c.Bundle,
		BundleMatched: c.BundleMatched,
		SourceRoot:    c.SourceRoot,
		ProjectFiles:  len(c.Sources),
	}
	defer func() { res.ElapsedMS = time.Since(start).Milliseconds() }()

	compiled, err := DecompileHAP(c.HAP, outDir, workers)
	if err != nil {
		res.Error = err.Error()
		return
	}
	outputs, err := scanOutputs(outDir)
	if err != nil {
		res.Error = err.Error()
		return
	}
	sources := filterCompiledSources(c.Sources, compiled)
	res.Files = len(sources)

	res.FileResults = make([]FileResult, 0, len(sources))
	for _, src := range sources {
		fr := FileResult{Source: src.Rel}
		outRel, ok := matchOutput(src.Rel, outputs)
		if !ok {
			res.FileResults = append(res.FileResults, fr)
			continue
		}
		fr.Matched = true
		fr.Exact = outRel == src.Rel || outRel == swapExt(src.Rel)
		fr.Output = outRel
		res.MatchedFiles++

		source, err := readSource(src.Abs)
		if err != nil {
			fr.Error = err.Error()
			res.FileResults = append(res.FileResults, fr)
			continue
		}
		decompiled, err := readSource(filepath.Join(outDir, filepath.FromSlash(outRel)))
		if err != nil {
			fr.Error = err.Error()
			res.FileResults = append(res.FileResults, fr)
			continue
		}
		fr.Metrics = CompareText(source, decompiled)
		fr.Empty = fr.Metrics.SourceTokens == 0
		if fr.Empty {
			res.EmptyFiles++
		}
		res.FileResults = append(res.FileResults, fr)
	}
	res.Metrics = aggregateMetrics(res.FileResults)
	return
}

func aggregateMetrics(files []FileResult) FileMetrics {
	var sum FileMetrics
	n := 0
	for _, f := range files {
		if f.Empty {
			continue
		}
		n++
		sum.TokenRecall += f.Metrics.TokenRecall
		sum.TokenPrecision += f.Metrics.TokenPrecision
		sum.TokenF1 += f.Metrics.TokenF1
		sum.NgramDice += f.Metrics.NgramDice
		sum.DeclRecall += f.Metrics.DeclRecall
		sum.StringRecall += f.Metrics.StringRecall
		sum.SourceTokens += f.Metrics.SourceTokens
		sum.OutputTokens += f.Metrics.OutputTokens
		sum.Declarations += f.Metrics.Declarations
		sum.Strings += f.Metrics.Strings
		sum.Score += f.Metrics.Score
		sum.Audit.Merge(f.Metrics.Audit)
	}
	if n == 0 {
		return FileMetrics{}
	}
	sum.TokenRecall /= float64(n)
	sum.TokenPrecision /= float64(n)
	sum.TokenF1 /= float64(n)
	sum.NgramDice /= float64(n)
	sum.DeclRecall /= float64(n)
	sum.StringRecall /= float64(n)
	sum.Score /= float64(n)
	return sum
}

// filterCompiledSources drops project files that were not compiled into the
// HAP (dead code, unused probes, type-only helpers). When no source metadata
// is available, every source file is evaluated.
func filterCompiledSources(sources []SourceFile, compiled []string) []SourceFile {
	if len(compiled) == 0 {
		return sources
	}
	set := make(map[string]bool, len(compiled)*2)
	for _, p := range compiled {
		set[p] = true
		set[swapExt(p)] = true
	}
	out := make([]SourceFile, 0, len(sources))
	for _, s := range sources {
		if set[s.Rel] {
			out = append(out, s)
		}
	}
	if len(out) == 0 {
		return sources
	}
	return out
}
