// Command abdec decompiles OpenHarmony ArkTS bytecode (.abc) and HAP/HSP
// archives into an ArkTS-project-shaped source tree.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"time"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/decomp"
	"github.com/elnx/abdec/internal/hap"
	"github.com/elnx/abdec/internal/native"
	"github.com/elnx/abdec/internal/project"
)

var version = "dev"

type abcReport struct {
	Source                string                     `json:"source"`
	Version               string                     `json:"version"`
	Classes               int                        `json:"classes"`
	Methods               int                        `json:"methods"`
	Files                 int                        `json:"files"`
	UnsupportedComments   int                        `json:"unsupported_comments"`
	UnknownOpcodeComments int                        `json:"unknown_opcode_comments"`
	IRMethods             int                        `json:"ir_methods,omitempty"`
	FallbackReasons       map[string]int             `json:"fallback_reasons,omitempty"`
	NativeImports         []decomp.NativeImport      `json:"native_imports,omitempty"`
	Warnings              []string                   `json:"warnings,omitempty"`
	AuditWarningCounts    *decomp.AuditWarningCounts `json:"audit_warning_counts,omitempty"`
	AuditWarnings         []decomp.AuditWarning      `json:"audit_warnings,omitempty"`
	AuditSummary          *decomp.AuditSummary       `json:"audit_summary,omitempty"`
}

type report struct {
	Tool       string        `json:"tool"`
	Version    string        `json:"version"`
	Input      string        `json:"input"`
	Kind       string        `json:"kind"`
	Module     string        `json:"module,omitempty"`
	Started    string        `json:"started"`
	ElapsedMS  int64         `json:"elapsed_ms"`
	ABC        []abcReport   `json:"abc"`
	NativeLibs []native.Info `json:"native_libs,omitempty"`
	Outputs    []string      `json:"outputs"`
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, "abdec:", err)
		os.Exit(1)
	}
}

func run() error {
	in := flag.String("in", "", "input .abc, .hap, .hsp file or directory")
	out := flag.String("out", "", "output project directory")
	module := flag.String("module", "entry", "default module directory when the ABC has no source info")
	jobs := flag.Int("jobs", runtime.GOMAXPROCS(0), "parallel decompilation workers")
	showVersion := flag.Bool("version", false, "print version")
	flag.Parse()
	if *showVersion {
		fmt.Println(version)
		return nil
	}
	if *in == "" || *out == "" {
		flag.Usage()
		return fmt.Errorf("-in and -out are required")
	}
	start := time.Now()
	w := project.New(*out)
	rep := report{Tool: "abdec", Version: version, Input: *in, Started: start.Format(time.RFC3339)}
	info, err := os.Stat(*in)
	if err != nil {
		return err
	}
	if info.IsDir() {
		rep.Kind = "directory"
		if err := decompileDir(*in, w, &rep, *module, *jobs); err != nil {
			return err
		}
	} else {
		head, err := readHeader(*in, 8)
		if err != nil {
			return err
		}
		switch {
		case len(head) >= 8 && string(head[:5]) == "PANDA":
			data, err := os.ReadFile(*in)
			if err != nil {
				return err
			}
			rep.Kind = "abc"
			if err := decompileABC(data, filepath.Base(*in), w, &rep, *module, *jobs); err != nil {
				return err
			}
			_ = w.WriteRaw(filepath.Join("_abc", filepath.Base(*in)), data)
		case hap.IsHAP(head):
			rep.Kind = "hap"
			if err := decompileHAP(*in, w, &rep, *module, *jobs); err != nil {
				return err
			}
		default:
			return fmt.Errorf("unrecognized input (expected PANDA bytecode or ZIP/HAP)")
		}
	}
	rep.ElapsedMS = time.Since(start).Milliseconds()
	rep.Outputs = w.Written()
	if err := writeReport(w, &rep); err != nil {
		return err
	}
	fmt.Printf("abdec: %d abc file(s), %d output file(s), %d ms\n", len(rep.ABC), len(rep.Outputs), rep.ElapsedMS)
	for _, a := range rep.ABC {
		fmt.Printf("  %-40s abc %-10s classes=%-5d methods=%-6d files=%d\n", a.Source, a.Version, a.Classes, a.Methods, a.Files)
		if line := auditSummaryLine(a.Source, a.AuditWarningCounts); line != "" {
			fmt.Println(line)
		}
		if line := auditResidualSummaryLine(a.Source, a.AuditSummary); line != "" {
			fmt.Println(line)
		}
		if line := auditIndicatorSummaryLine(a.Source, a.AuditSummary); line != "" {
			fmt.Println(line)
		}
	}
	return nil
}

func readHeader(p string, n int) ([]byte, error) {
	f, err := os.Open(p)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	buf := make([]byte, n)
	got, err := io.ReadFull(f, buf)
	if err != nil && err != io.ErrUnexpectedEOF && err != io.EOF {
		return nil, err
	}
	return buf[:got], nil
}

func decompileABC(data []byte, name string, w *project.Writer, rep *report, module string, jobs int) error {
	f, err := abc.Open(data)
	if err != nil {
		return fmt.Errorf("%s: %w", name, err)
	}
	files, stats, warnings := decomp.BuildProjectWithWorkers(f, name, module, jobs)
	if err := w.Add(files, name); err != nil {
		return err
	}
	var auditCounts *decomp.AuditWarningCounts
	if stats.AuditWarningCounts.Total() > 0 {
		c := stats.AuditWarningCounts
		auditCounts = &c
	}
	rep.ABC = append(rep.ABC, abcReport{
		Source: name, Version: f.Header.VersionString(), Classes: stats.Classes,
		Methods: stats.Methods, Files: stats.Files,
		UnsupportedComments: stats.UnsupportedComments, UnknownOpcodeComments: stats.UnknownOpcodeComments,
		IRMethods:          stats.IRMethods,
		FallbackReasons:    stats.FallbackReasons,
		NativeImports:      stats.NativeImports,
		Warnings:           warnings,
		AuditWarningCounts: auditCounts,
		AuditWarnings:      stats.AuditWarnings,
		AuditSummary:       stats.AuditSummary,
	})
	fmt.Printf("abdec: decompiled %s (abc %s): %d classes, %d methods (%d via IR)\n", name, f.Header.VersionString(), stats.Classes, stats.Methods, stats.IRMethods)
	return nil
}

func decompileHAP(p string, w *project.Writer, rep *report, module string, jobs int) error {
	a, err := hap.Open(p)
	if err != nil {
		return err
	}
	rep.Module = a.ModuleName
	workers := max(min(jobs, 32), 1)
	if err := a.ExtractWithWorkers(w.Root, workers); err != nil {
		return err
	}
	for _, f := range a.Files {
		low := strings.ToLower(f.Name)
		if strings.Contains(low, "libs/") && strings.HasSuffix(low, ".so") {
			rep.NativeLibs = append(rep.NativeLibs, native.Inspect(f.Name, f.Data))
		}
	}
	for _, e := range a.ABCs {
		if err := decompileABC(e.Data, e.Name, w, rep, a.ModuleName, jobs); err != nil {
			rep.ABC = append(rep.ABC, abcReport{Source: e.Name, Warnings: []string{err.Error()}})
			fmt.Fprintf(os.Stderr, "abdec: skipping %s: %v\n", e.Name, err)
		}
	}
	return nil
}

func decompileDir(dir string, w *project.Writer, rep *report, module string, jobs int) error {
	var paths []string
	err := filepath.WalkDir(dir, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			return nil
		}
		ext := strings.ToLower(filepath.Ext(p))
		if ext == ".abc" || ext == ".hap" || ext == ".hsp" {
			paths = append(paths, p)
		}
		return nil
	})
	if err != nil {
		return err
	}
	sort.Strings(paths)
	for _, p := range paths {
		data, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		switch {
		case len(data) >= 8 && string(data[:5]) == "PANDA":
			if err := decompileABC(data, filepath.Base(p), w, rep, module, jobs); err != nil {
				rep.ABC = append(rep.ABC, abcReport{Source: p, Warnings: []string{err.Error()}})
			}
		case hap.IsHAP(data):
			if err := decompileHAP(p, w, rep, module, jobs); err != nil {
				return err
			}
		}
	}
	return nil
}

// auditSummaryLine renders the concise CLI audit warning summary for one ABC.
// It returns "" when the ABC has no audit warnings.
func auditSummaryLine(source string, counts *decomp.AuditWarningCounts) string {
	if counts == nil {
		return ""
	}
	total := counts.Total()
	if total == 0 {
		return ""
	}
	return fmt.Sprintf("  %-40s audit warnings: %d (%s)", source, total, counts.Summary())
}

// auditResidualSummaryLine renders the concise CLI residual summary for one
// ABC. Residuals are informational and never included in audit warning totals.
func auditResidualSummaryLine(source string, summary *decomp.AuditSummary) string {
	if summary == nil || summary.Residuals == nil || summary.Residuals.Total == 0 {
		return ""
	}
	return fmt.Sprintf("  %-40s audit residuals: %d (%s)", source,
		summary.Residuals.Total, summary.Residuals.Summary())
}

// auditIndicatorSummaryLine renders the concise CLI audit indicator summary
// for one ABC. Indicators are informational and never included in warning
// totals.
func auditIndicatorSummaryLine(source string, summary *decomp.AuditSummary) string {
	if summary == nil || len(summary.Indicators) == 0 {
		return ""
	}
	parts := make([]string, 0, len(summary.Indicators))
	total := 0
	for _, ind := range summary.Indicators {
		if ind.Count == 0 {
			continue
		}
		total += ind.Count
		parts = append(parts, fmt.Sprintf("%s=%d", ind.Kind, ind.Count))
	}
	if total == 0 {
		return ""
	}
	return fmt.Sprintf("  %-40s audit indicators: %d (%s)", source, total, strings.Join(parts, ", "))
}

func writeReport(w *project.Writer, rep *report) error {
	data, err := json.MarshalIndent(rep, "", "  ")
	if err != nil {
		return err
	}
	return w.WriteRaw("abdec-report.json", append(data, '\n'))
}
