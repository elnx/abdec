package bench

import (
	"archive/zip"
	"os"
	"path/filepath"
	"testing"
)

func TestDiscoverAndSelectHAP(t *testing.T) {
	root := t.TempDir()
	write := func(rel, data string) {
		p := filepath.Join(root, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(p), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(data), 0644); err != nil {
			t.Fatal(err)
		}
	}
	write("case/hap/AppScope/app.json5", `{ "app": { "bundleName": "com.example.case" } }`)
	write("case/hap/entry/src/main/ets/pages/Index.ets", `struct Index { build() {} }`)
	write("case/hap/entry/src/main/ets/util/probe.ts", `export function probe(): void {}`)
	write("case/artifact/good-signed.hap", "")
	makeHAP(t, filepath.Join(root, "case/artifact/good-signed.hap"), "com.example.case")
	makeHAP(t, filepath.Join(root, "case/artifact/other-signed.hap"), "com.example.other")
	write("skip/hap/entry/src/main/ets/Only.ets", `class Only {}`)
	write("unpaired/hap/AppScope/app.json5", `{ "app": { "bundleName": "com.example.unpaired" } }`)
	write("unpaired/hap/entry/src/main/ets/Only.ets", `class Only {}`)
	makeHAP(t, filepath.Join(root, "unpaired/artifact/other.hap"), "com.example.other")

	cases, skipped, err := Discover(root)
	if err != nil {
		t.Fatal(err)
	}
	if len(cases) != 1 || len(skipped) != 1 {
		t.Fatalf("cases = %d, skipped = %q; want 1 and 1", len(cases), skipped)
	}
	c := cases[0]
	if c.Name != "case" || c.Bundle != "com.example.case" || !c.BundleMatched {
		t.Fatalf("case = %+v", c)
	}
	if len(c.Sources) != 2 || c.Sources[0].Rel != "entry/src/main/ets/pages/Index.ets" ||
		c.Sources[1].Rel != "entry/src/main/ets/util/probe.ts" {
		t.Fatalf("sources = %+v", c.Sources)
	}
	if filepath.Base(c.HAP) != "good-signed.hap" {
		t.Fatalf("selected hap = %s", c.HAP)
	}
}

func TestMatchOutput(t *testing.T) {
	outputs := map[string]bool{
		"entry/src/main/ets/pages/Index.ets":       true,
		"default/src/main/ets/pages/Index.ets":     true,
		"entry/src/main/ets/components/Button.ets": true,
	}
	tests := []struct {
		source string
		want   string
		ok     bool
	}{
		{"entry/src/main/ets/pages/Index.ets", "entry/src/main/ets/pages/Index.ets", true},
		{"entry/src/main/ets/pages/Index.ts", "entry/src/main/ets/pages/Index.ets", true},
		{"entry/src/main/ets/util/Button.ets", "entry/src/main/ets/components/Button.ets", true},
		{"entry/src/main/ets/util/Missing.ets", "", false},
	}
	for _, tt := range tests {
		got, ok := matchOutput(tt.source, outputs)
		if ok != tt.ok || got != tt.want {
			t.Errorf("matchOutput(%q) = %q, %v; want %q, %v", tt.source, got, ok, tt.want, tt.ok)
		}
	}
}

func TestMatchOutputAmbiguous(t *testing.T) {
	outputs := map[string]bool{
		"a/x/Index.ets": true,
		"b/y/Index.ets": true,
	}
	if got, ok := matchOutput("c/z/Index.ets", outputs); ok {
		t.Fatalf("ambiguous match = %q", got)
	}
}

func makeHAP(t *testing.T, p, bundle string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(p), 0755); err != nil {
		t.Fatal(err)
	}
	f, err := os.Create(p)
	if err != nil {
		t.Fatal(err)
	}
	zw := zip.NewWriter(f)
	w, err := zw.Create("module.json")
	if err != nil {
		t.Fatal(err)
	}
	_, _ = w.Write([]byte(`{"app":{"bundleName":"` + bundle + `"},"module":{"name":"entry"}}`))
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}
	if err := f.Close(); err != nil {
		t.Fatal(err)
	}
}

func TestDiscoverMultiProjectHapDir(t *testing.T) {
	root := t.TempDir()
	write := func(rel, data string) {
		p := filepath.Join(root, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(p), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(data), 0644); err != nil {
			t.Fatal(err)
		}
	}
	write("multi/hap/attacker/AppScope/app.json5", `{ "app": { "bundleName": "com.example.atk" } }`)
	write("multi/hap/attacker/entry/src/main/ets/Attack.ets", `class Attack {}`)
	write("multi/hap/victim/AppScope/app.json5", `{ "app": { "bundleName": "com.example.vic" } }`)
	write("multi/hap/victim/entry/src/main/ets/Victim.ets", `class Victim {}`)
	makeHAP(t, filepath.Join(root, "multi/artifact/atk-signed.hap"), "com.example.atk")
	makeHAP(t, filepath.Join(root, "multi/artifact/vic-signed.hap"), "com.example.vic")

	cases, _, err := Discover(root)
	if err != nil {
		t.Fatal(err)
	}
	if len(cases) != 2 {
		t.Fatalf("cases = %d, want 2: %+v", len(cases), cases)
	}
	byName := map[string]*Case{}
	for _, c := range cases {
		byName[c.Name] = c
	}
	atk := byName["multi/hap/attacker"]
	vic := byName["multi/hap/victim"]
	if atk == nil || vic == nil {
		t.Fatalf("case names = %v", byName)
	}
	if filepath.Base(atk.HAP) != "atk-signed.hap" || filepath.Base(vic.HAP) != "vic-signed.hap" {
		t.Fatalf("hap selection: atk=%s vic=%s", atk.HAP, vic.HAP)
	}
	if !atk.BundleMatched || !vic.BundleMatched {
		t.Fatalf("bundle match flags: atk=%v vic=%v", atk.BundleMatched, vic.BundleMatched)
	}
}
