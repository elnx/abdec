package bench

import (
	"archive/zip"
	"os"
	"path/filepath"
	"testing"
)

func TestDecompileHAP(t *testing.T) {
	abcData, err := os.ReadFile("../../testdata/structure_default_api.abc")
	if err != nil {
		t.Fatal(err)
	}
	hapPath := filepath.Join(t.TempDir(), "sample.hap")
	f, err := os.Create(hapPath)
	if err != nil {
		t.Fatal(err)
	}
	zw := zip.NewWriter(f)
	w, err := zw.Create("module.json")
	if err != nil {
		t.Fatal(err)
	}
	_, _ = w.Write([]byte(`{"app":{"bundleName":"com.example.sample"},"module":{"name":"entry"}}`))
	w, err = zw.Create("ets/modules.abc")
	if err != nil {
		t.Fatal(err)
	}
	if _, err := w.Write(abcData); err != nil {
		t.Fatal(err)
	}
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}
	if err := f.Close(); err != nil {
		t.Fatal(err)
	}

	out := t.TempDir()
	sources, err := DecompileHAP(hapPath, out, 2)
	if err != nil {
		t.Fatal(err)
	}
	found := false
	for _, s := range sources {
		if s == "entry/src/main/ets/_GLOBAL.ets" {
			found = true
		}
	}
	if !found {
		t.Fatalf("compiled sources = %v", sources)
	}
	data, err := os.ReadFile(filepath.Join(out, "entry", "src", "main", "ets", "_GLOBAL.ets"))
	if err != nil {
		t.Fatal(err)
	}
	if len(data) == 0 {
		t.Fatal("empty decompiled output")
	}
}
