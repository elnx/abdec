package hap

import (
	"archive/zip"
	"os"
	"path/filepath"
	"testing"
)

func TestOpenAndExtract(t *testing.T) {
	dir := t.TempDir()
	p := filepath.Join(dir, "test.hap")
	f, err := os.Create(p)
	if err != nil {
		t.Fatal(err)
	}
	zw := zip.NewWriter(f)
	add := func(name, body string) {
		w, err := zw.Create(name)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := w.Write([]byte(body)); err != nil {
			t.Fatal(err)
		}
	}
	add("module.json", `{"module":{"name":"entry"}}`)
	add("ets/modules.abc", "PANDA")
	add("resources/base/media/icon.png", "png")
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}
	if err := f.Close(); err != nil {
		t.Fatal(err)
	}

	a, err := Open(p)
	if err != nil {
		t.Fatal(err)
	}
	if a.ModuleName != "entry" || len(a.ABCs) != 1 || a.ABCs[0].Name != "ets/modules.abc" {
		t.Fatalf("unexpected archive: %+v", a)
	}
	out := filepath.Join(dir, "out")
	if err := a.Extract(out); err != nil {
		t.Fatal(err)
	}
	for _, rel := range []string{
		"entry/src/main/module.json5",
		"entry/src/main/ets/modules.abc",
		"entry/src/main/resources/base/media/icon.png",
	} {
		if _, err := os.Stat(filepath.Join(out, rel)); err != nil {
			t.Fatalf("%s: %v", rel, err)
		}
	}
}
