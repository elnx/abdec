package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"testing"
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
