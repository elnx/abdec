package project

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/elnx/abdec/internal/decomp"
)

func TestSafeJoin(t *testing.T) {
	cases := []struct {
		in   string
		want string
		ok   bool
	}{
		{"entry/src/main/ets/Index.ets", "entry/src/main/ets/Index.ets", true},
		{"/entry/Index.ets", "entry/Index.ets", true},
		{`entry\src\Index.ets`, "entry/src/Index.ets", true},
		{"a/../b.ets", "b.ets", true},
		{"../etc/passwd", "", false},
		{"entry/../../etc/passwd", "", false},
		{"..", "", false},
		{".", "", false},
		{"", "", false},
	}
	for _, c := range cases {
		got, ok := safeJoin(c.in)
		if got != c.want || ok != c.ok {
			t.Fatalf("safeJoin(%q) = %q, %v; want %q, %v", c.in, got, ok, c.want, c.ok)
		}
	}
}

func TestWriterMergesAndDeduplicatesPaths(t *testing.T) {
	dir := t.TempDir()
	w := New(dir)
	if err := w.Add([]decomp.SourceFile{{Path: "entry/Index.ets", Content: []byte("one\n")}}, "a.abc"); err != nil {
		t.Fatal(err)
	}
	if err := w.Add([]decomp.SourceFile{{Path: "entry/Index.ets", Content: []byte("two\n")}}, "b.abc"); err != nil {
		t.Fatal(err)
	}
	got, err := os.ReadFile(filepath.Join(dir, "entry", "Index.ets"))
	if err != nil {
		t.Fatal(err)
	}
	want := "one\n\n// ---- merged from b.abc ----\ntwo\n"
	if string(got) != want {
		t.Fatalf("merged content = %q, want %q", got, want)
	}
	if paths := w.Written(); len(paths) != 1 || paths[0] != "entry/Index.ets" {
		t.Fatalf("Written() = %v", paths)
	}
}

func TestWriterSkipsUnsafePaths(t *testing.T) {
	dir := t.TempDir()
	w := New(dir)
	if err := w.Add([]decomp.SourceFile{{Path: "../escape.ets", Content: []byte("x")}}, "a.abc"); err != nil {
		t.Fatal(err)
	}
	if paths := w.Written(); len(paths) != 0 {
		t.Fatalf("unsafe path was written: %v", paths)
	}
	if err := w.WriteRaw("../escape.ets", []byte("x")); err == nil {
		t.Fatal("WriteRaw accepted an unsafe path")
	}
}
