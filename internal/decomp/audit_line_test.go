package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestOffsetAuditWarningLines(t *testing.T) {
	warnings := []AuditWarning{{Line: 0}, {Line: 1}, {Line: 12}}
	offsetAuditWarningLines(warnings, 4)
	want := []int{0, 5, 16}
	for i, w := range warnings {
		if w.Line != want[i] {
			t.Fatalf("warning %d line = %d, want %d", i, w.Line, want[i])
		}
	}
}

func TestAuditWarningLinesMatchFinalOutput(t *testing.T) {
	data, err := os.ReadFile("../../testdata/opcodes_generator.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	files, stats, _ := BuildProjectWithWorkers(f, "opcodes_generator.abc", "entry", 1)
	if len(files) == 0 || len(stats.AuditWarnings) == 0 {
		t.Fatalf("fixture produced no audit warnings: files=%d warnings=%+v", len(files), stats.AuditWarnings)
	}
	linesByPath := map[string][]string{}
	for _, sf := range files {
		linesByPath[sf.Path] = strings.Split(string(sf.Content), "\n")
	}
	// The af method has a debug source comment as its body anchor; the audit
	// warning line must point at that line in the final output, not the
	// body-relative builder line.
	const anchor = "// source: gen.ts:1"
	checked := false
	for _, w := range stats.AuditWarnings {
		if w.Method != "af" {
			continue
		}
		lines := linesByPath[w.File]
		if w.Line <= 0 || w.Line > len(lines) {
			t.Fatalf("warning %+v line outside %s (%d lines)", w, w.File, len(lines))
		}
		if strings.TrimSpace(lines[w.Line-1]) != anchor {
			t.Fatalf("warning line %d = %q, want anchor %q (all warnings: %+v)",
				w.Line, lines[w.Line-1], anchor, stats.AuditWarnings)
		}
		checked = true
	}
	if !checked {
		t.Fatalf("no af warning to check: %+v", stats.AuditWarnings)
	}
}
