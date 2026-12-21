package decomp

import (
	"bytes"
	"os"
	"testing"
)

func TestPostPassOrder(t *testing.T) {
	want := []string{
		"finishGenerator",
		"recoverForOfStmts",
		"resolveLexAliases",
		"foldObjectLiterals",
		"cleanup",
		"foldObjectLiteralsPostCleanup",
		"recoverShortCircuit",
		"foldBranchValues",
		"foldOrderedAccDiamonds",
		"reduceTemps",
		"inlineMovableTemps",
		"foldSingleUseTemps",
		"simplifyBoolConditions",
		"foldAccDiamonds",
		"dropDeadLocalStores",
		"dropNoOpExprs",
		"foldObjectLiteralsLate",
		"pruneUnusedSuspensions",
		"recoverArkUIBuilderChains",
		"hoistEscapingLets",
		"dropPureRethrowCatches",
		"simplifyGotoGuards",
	}
	passes := postPasses()
	if len(passes) != len(want) {
		t.Fatalf("pass count = %d, want %d", len(passes), len(want))
	}
	for i, p := range passes {
		if p.name != want[i] {
			t.Fatalf("pass %d = %q, want %q", i, p.name, want[i])
		}
		if p.run == nil {
			t.Fatalf("pass %q has no run function", p.name)
		}
	}
}

func TestPostPassesGoldenOutput(t *testing.T) {
	f := openFixture(t)
	files, _, warnings := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 1)
	if len(warnings) != 0 {
		t.Fatalf("warnings: %v", warnings)
	}
	if len(files) != 1 {
		t.Fatalf("files = %d, want 1", len(files))
	}
	want, err := os.ReadFile("../../testdata/structure_default_api.ets")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(files[0].Content, want) {
		t.Fatalf("output mismatch:\n--- got ---\n%s\n--- want ---\n%s", files[0].Content, want)
	}
}
