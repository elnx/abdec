// Command abbench measures how closely abdec's output tracks the original
// ArkTS source of a corpus of HAPs.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/elnx/abdec/internal/bench"
)

var version = "dev"

type summary struct {
	Cases        int               `json:"cases"`
	CasesOK      int               `json:"cases_ok"`
	ProjectFiles int               `json:"project_files"`
	SourceFiles  int               `json:"source_files"`
	MatchedFiles int               `json:"matched_files"`
	ExactMatches int               `json:"exact_matches"`
	EmptyFiles   int               `json:"empty_files"`
	Score        float64           `json:"score"`
	FileScore    float64           `json:"file_score"`
	Metrics      bench.FileMetrics `json:"metrics"`
}

type report struct {
	Tool      string             `json:"tool"`
	Version   string             `json:"version"`
	POCRoot   string             `json:"poc_root"`
	Started   string             `json:"started"`
	ElapsedMS int64              `json:"elapsed_ms"`
	Cases     []bench.CaseResult `json:"cases"`
	Skipped   []string           `json:"skipped,omitempty"`
	Summary   summary            `json:"summary"`
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, "abbench:", err)
		os.Exit(1)
	}
}

func run() error {
	poc := flag.String("poc", "", "corpus root containing case directories")
	out := flag.String("out", "tmp/abbench", "work and report directory")
	filter := flag.String("filter", "", "regular expression matched against case names")
	limit := flag.Int("limit", 0, "maximum number of cases (0 = all)")
	jobs := flag.Int("jobs", runtime.GOMAXPROCS(0), "concurrent cases")
	keep := flag.Bool("keep", false, "keep decompiled output for inspection")
	quiet := flag.Bool("quiet", false, "only print the final summary")
	jsonOut := flag.String("json", "", "JSON report path (default <out>/bench.json)")
	mdOut := flag.String("md", "", "Markdown report path (default <out>/summary.md)")
	showVersion := flag.Bool("version", false, "print version")
	flag.Parse()

	if *showVersion {
		fmt.Println(buildVersion())
		return nil
	}
	if *poc == "" {
		flag.Usage()
		return fmt.Errorf("-poc is required")
	}
	if *jobs < 1 {
		*jobs = runtime.GOMAXPROCS(0)
	}
	var filterRE *regexp.Regexp
	if *filter != "" {
		re, err := regexp.Compile(*filter)
		if err != nil {
			return fmt.Errorf("invalid -filter: %w", err)
		}
		filterRE = re
	}

	cases, skipped, err := bench.Discover(*poc)
	if err != nil {
		return err
	}
	for _, s := range skipped {
		fmt.Fprintln(os.Stderr, "abbench: skipped unpaired project:", s)
	}
	if filterRE != nil {
		kept := cases[:0]
		for _, c := range cases {
			if filterRE.MatchString(c.Name) {
				kept = append(kept, c)
			}
		}
		cases = kept
	}
	if *limit > 0 && len(cases) > *limit {
		cases = cases[:*limit]
	}
	if len(cases) == 0 {
		return fmt.Errorf("no cases found under %s", *poc)
	}
	if err := os.MkdirAll(*out, 0755); err != nil {
		return err
	}

	perCase := min(max(1, runtime.GOMAXPROCS(0) / *jobs), 16)

	started := time.Now()
	results := make([]bench.CaseResult, len(cases))
	var wg sync.WaitGroup
	var mu sync.Mutex
	done := 0
	sem := make(chan struct{}, *jobs)
	for i, c := range cases {
		wg.Add(1)
		sem <- struct{}{}
		go func() {
			defer wg.Done()
			caseOut := filepath.Join(*out, "cases", safeName(c.Name))
			_ = os.RemoveAll(caseOut)
			r := bench.EvaluateCase(c, caseOut, perCase)
			if !*keep {
				_ = os.RemoveAll(caseOut)
			}
			results[i] = r
			<-sem
			if *quiet {
				return
			}
			mu.Lock()
			done++
			fmt.Printf("[%d/%d] %-58s score=%5.1f files=%d/%d\n",
				done, len(cases), c.Name, r.Metrics.Score, r.MatchedFiles, r.Files)
			mu.Unlock()
		}()
	}
	wg.Wait()

	sum := summarize(results)
	rep := report{
		Tool:      "abbench",
		Version:   buildVersion(),
		POCRoot:   *poc,
		Started:   started.Format(time.RFC3339),
		ElapsedMS: time.Since(started).Milliseconds(),
		Cases:     results,
		Skipped:   skipped,
		Summary:   sum,
	}

	if *jsonOut == "" {
		*jsonOut = filepath.Join(*out, "bench.json")
	}
	if *mdOut == "" {
		*mdOut = filepath.Join(*out, "summary.md")
	}
	if err := writeJSON(*jsonOut, rep); err != nil {
		return err
	}
	if err := writeMarkdown(*mdOut, rep); err != nil {
		return err
	}

	fmt.Printf("abbench: %d cases (%d ok), score %.2f, file score %.2f\n",
		sum.Cases, sum.CasesOK, sum.Score, sum.FileScore)
	fmt.Printf("  token_f1=%.3f ngram=%.3f decl=%.3f strings=%.3f\n",
		sum.Metrics.TokenF1, sum.Metrics.NgramDice, sum.Metrics.DeclRecall, sum.Metrics.StringRecall)
	a := sum.Metrics.Audit
	fmt.Printf("  audit: residuals=%d (elided_catch=%d goto=%d capture=%d module_lex=%d temp=%d) any=%d synthetic=%.3f\n",
		a.Residuals, a.ElidedCatch, a.GotoLabels, a.CaptureCells, a.ModuleLexCells,
		a.TempNames, a.AnyAnnotations, a.SyntheticTokenRatio)
	fmt.Printf("  json=%s md=%s\n", *jsonOut, *mdOut)
	return nil
}

func summarize(results []bench.CaseResult) summary {
	s := summary{Cases: len(results)}
	var caseScore float64
	var files, fileScore float64
	var m bench.FileMetrics
	for _, r := range results {
		if r.Error == "" {
			s.CasesOK++
		}
		caseScore += r.Metrics.Score
		s.ProjectFiles += r.ProjectFiles
		s.SourceFiles += r.Files
		s.MatchedFiles += r.MatchedFiles
		s.EmptyFiles += r.EmptyFiles
		for _, f := range r.FileResults {
			if f.Exact {
				s.ExactMatches++
			}
		}
		for _, f := range r.FileResults {
			if f.Empty {
				continue
			}
			files++
			fileScore += f.Metrics.Score
			m.TokenRecall += f.Metrics.TokenRecall
			m.TokenPrecision += f.Metrics.TokenPrecision
			m.TokenF1 += f.Metrics.TokenF1
			m.NgramDice += f.Metrics.NgramDice
			m.DeclRecall += f.Metrics.DeclRecall
			m.StringRecall += f.Metrics.StringRecall
			m.SourceTokens += f.Metrics.SourceTokens
			m.OutputTokens += f.Metrics.OutputTokens
			m.Declarations += f.Metrics.Declarations
			m.Strings += f.Metrics.Strings
			m.Audit.Merge(f.Metrics.Audit)
		}
	}
	if len(results) > 0 {
		s.Score = caseScore / float64(len(results))
	}
	if files > 0 {
		s.FileScore = fileScore / files
		m.TokenRecall /= files
		m.TokenPrecision /= files
		m.TokenF1 /= files
		m.NgramDice /= files
		m.DeclRecall /= files
		m.StringRecall /= files
	}
	m.Score = s.FileScore
	s.Metrics = m
	return s
}

func buildVersion() string {
	if bi, ok := debug.ReadBuildInfo(); ok {
		for _, s := range bi.Settings {
			if s.Key == "vcs.revision" && len(s.Value) >= 12 {
				return s.Value[:12]
			}
		}
		if v := bi.Main.Version; v != "" && v != "(devel)" {
			return v
		}
	}
	return version
}

func writeJSON(p string, rep report) error {
	data, err := json.MarshalIndent(rep, "", "  ")
	if err != nil {
		return err
	}
	if err := os.MkdirAll(filepath.Dir(p), 0755); err != nil {
		return err
	}
	return os.WriteFile(p, append(data, '\n'), 0644)
}

func writeMarkdown(p string, rep report) error {
	var b strings.Builder
	fmt.Fprintf(&b, "# abdec 反编译质量基准\n\n")
	fmt.Fprintf(&b, "- 工具版本：%s\n", rep.Version)
	fmt.Fprintf(&b, "- 语料目录：`%s`\n", rep.POCRoot)
	fmt.Fprintf(&b, "- 用例：%d（成功 %d）；因 bundleName 不匹配跳过 %d 个工程\n",
		rep.Summary.Cases, rep.Summary.CasesOK, len(rep.Skipped))
	fmt.Fprintf(&b, "- 工程源文件：%d；参与评测（已编译）：%d；匹配 %d（精确路径 %d）；空文件 %d\n",
		rep.Summary.ProjectFiles, rep.Summary.SourceFiles,
		rep.Summary.MatchedFiles, rep.Summary.ExactMatches, rep.Summary.EmptyFiles)
	fmt.Fprintf(&b, "- 耗时：%.1f s\n\n", float64(rep.ElapsedMS)/1000)

	fmt.Fprintf(&b, "## 汇总\n\n")
	fmt.Fprintf(&b, "| 指标 | 数值 |\n| --- | ---: |\n")
	fmt.Fprintf(&b, "| 综合得分（用例宏平均） | %.2f |\n", rep.Summary.Score)
	fmt.Fprintf(&b, "| 综合得分（文件微平均） | %.2f |\n", rep.Summary.FileScore)
	fmt.Fprintf(&b, "| Token F1 | %.3f |\n", rep.Summary.Metrics.TokenF1)
	fmt.Fprintf(&b, "| 4-gram Dice | %.3f |\n", rep.Summary.Metrics.NgramDice)
	fmt.Fprintf(&b, "| 声明召回 | %.3f |\n", rep.Summary.Metrics.DeclRecall)
	fmt.Fprintf(&b, "| 字符串召回 | %.3f |\n", rep.Summary.Metrics.StringRecall)
	audit := rep.Summary.Metrics.Audit
	fmt.Fprintf(&b, "| 输出字节数 | %d |\n", audit.OutputBytes)
	fmt.Fprintf(&b, "| 审计残留总数 | %d |\n", audit.Residuals)
	fmt.Fprintf(&b, "| 残留脚手架明细 | elided_catch=%d, initialRender=%d, observeComponentCreation2=%d, goto=%d, capture=%d, moduleLex=%d, temp=%d |\n",
		audit.ElidedCatch, audit.RawInitialRender, audit.ObserveComponentCreation,
		audit.GotoLabels, audit.CaptureCells, audit.ModuleLexCells, audit.TempNames)
	fmt.Fprintf(&b, "| `: any` 标注 | %d |\n", audit.AnyAnnotations)
	fmt.Fprintf(&b, "| 合成标识符比例 | %.3f（%d/%d） |\n\n",
		audit.SyntheticTokenRatio, audit.SyntheticTokens, audit.SyntheticTokens+audit.RealTokens)

	sorted := append([]bench.CaseResult(nil), rep.Cases...)
	sort.Slice(sorted, func(i, j int) bool {
		if sorted[i].Metrics.Score != sorted[j].Metrics.Score {
			return sorted[i].Metrics.Score < sorted[j].Metrics.Score
		}
		return sorted[i].Name < sorted[j].Name
	})

	fmt.Fprintf(&b, "## 最差 15 个用例\n\n")
	fmt.Fprintf(&b, "| 用例 | 得分 | 匹配/源文件 | Token F1 | 声明召回 | 字符串召回 |\n")
	fmt.Fprintf(&b, "| --- | ---: | ---: | ---: | ---: | ---: |\n")
	for i, c := range sorted {
		if i == 15 {
			break
		}
		fmt.Fprintf(&b, "| %s | %.1f | %d/%d | %.3f | %.3f | %.3f |\n",
			c.Name, c.Metrics.Score, c.MatchedFiles, c.Files,
			c.Metrics.TokenF1, c.Metrics.DeclRecall, c.Metrics.StringRecall)
	}

	fmt.Fprintf(&b, "\n## 最好 10 个用例\n\n")
	fmt.Fprintf(&b, "| 用例 | 得分 | 匹配/源文件 | Token F1 | 声明召回 | 字符串召回 |\n")
	fmt.Fprintf(&b, "| --- | ---: | ---: | ---: | ---: | ---: |\n")
	for i := len(sorted) - 1; i >= 0 && i >= len(sorted)-10; i-- {
		c := sorted[i]
		fmt.Fprintf(&b, "| %s | %.1f | %d/%d | %.3f | %.3f | %.3f |\n",
			c.Name, c.Metrics.Score, c.MatchedFiles, c.Files,
			c.Metrics.TokenF1, c.Metrics.DeclRecall, c.Metrics.StringRecall)
	}

	auditSorted := append([]bench.CaseResult(nil), rep.Cases...)
	sort.Slice(auditSorted, func(i, j int) bool {
		ai, aj := auditSorted[i].Metrics.Audit.Residuals, auditSorted[j].Metrics.Audit.Residuals
		if ai != aj {
			return ai > aj
		}
		return auditSorted[i].Name < auditSorted[j].Name
	})
	fmt.Fprintf(&b, "\n## 审计残留最多的 15 个用例\n\n")
	fmt.Fprintf(&b, "| 用例 | 残留 | elided_catch | goto | capture | temp | `: any` | 输出字节 |\n")
	fmt.Fprintf(&b, "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n")
	for i, c := range auditSorted {
		if i == 15 {
			break
		}
		a := c.Metrics.Audit
		fmt.Fprintf(&b, "| %s | %d | %d | %d | %d | %d | %d | %d |\n",
			c.Name, a.Residuals, a.ElidedCatch, a.GotoLabels, a.CaptureCells,
			a.TempNames, a.AnyAnnotations, a.OutputBytes)
	}

	type auditFileRow struct {
		caseName string
		file     string
		audit    bench.AuditMetrics
	}
	var auditFiles []auditFileRow
	for _, c := range rep.Cases {
		for _, f := range c.FileResults {
			if f.Empty {
				continue
			}
			file := f.Output
			if file == "" {
				file = f.Source
			}
			auditFiles = append(auditFiles, auditFileRow{
				caseName: c.Name,
				file:     file,
				audit:    f.Metrics.Audit,
			})
		}
	}
	sort.Slice(auditFiles, func(i, j int) bool {
		ai, aj := auditFiles[i].audit.Residuals, auditFiles[j].audit.Residuals
		if ai != aj {
			return ai > aj
		}
		if auditFiles[i].caseName != auditFiles[j].caseName {
			return auditFiles[i].caseName < auditFiles[j].caseName
		}
		return auditFiles[i].file < auditFiles[j].file
	})
	fmt.Fprintf(&b, "\n## 审计残留最多的 15 个文件\n\n")
	fmt.Fprintf(&b, "| 用例 | 文件 | 残留 | goto | capture | temp | `: any` | 输出字节 |\n")
	fmt.Fprintf(&b, "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |\n")
	for i, row := range auditFiles {
		if i == 15 {
			break
		}
		a := row.audit
		fmt.Fprintf(&b, "| %s | %s | %d | %d | %d | %d | %d | %d |\n",
			row.caseName, row.file, a.Residuals, a.GotoLabels, a.CaptureCells,
			a.TempNames, a.AnyAnnotations, a.OutputBytes)
	}

	var failed []bench.CaseResult
	var partial []bench.CaseResult
	for _, c := range rep.Cases {
		if c.Error != "" {
			failed = append(failed, c)
		}
		if c.MatchedFiles < c.Files {
			partial = append(partial, c)
		}
	}
	if len(failed) > 0 {
		fmt.Fprintf(&b, "\n## 失败用例\n\n")
		fmt.Fprintf(&b, "| 用例 | 错误 |\n| --- | --- |\n")
		for _, c := range failed {
			fmt.Fprintf(&b, "| %s | %s |\n", c.Name, strings.ReplaceAll(c.Error, "|", "\\|"))
		}
	}
	if len(partial) > 0 {
		sort.Slice(partial, func(i, j int) bool {
			mi, mj := partial[i].Files-partial[i].MatchedFiles, partial[j].Files-partial[j].MatchedFiles
			if mi != mj {
				return mi > mj
			}
			return partial[i].Name < partial[j].Name
		})
		fmt.Fprintf(&b, "\n## 源文件未匹配\n\n")
		fmt.Fprintf(&b, "| 用例 | 未匹配/源文件 |\n| --- | ---: |\n")
		for i, c := range partial {
			if i == 20 {
				break
			}
			fmt.Fprintf(&b, "| %s | %d/%d |\n", c.Name, c.Files-c.MatchedFiles, c.Files)
		}
	}

	if err := os.MkdirAll(filepath.Dir(p), 0755); err != nil {
		return err
	}
	return os.WriteFile(p, []byte(b.String()), 0644)
}

func safeName(s string) string {
	s = strings.ReplaceAll(s, "/", "_")
	s = strings.ReplaceAll(s, "\\", "_")
	s = strings.ReplaceAll(s, ":", "_")
	return s
}
