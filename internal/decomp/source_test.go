package decomp

import (
	"bytes"
	"os"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const fixturePath = "../../testdata/structure_default_api.abc"

func openFixture(t *testing.T) *abc.File {
	t.Helper()
	data, err := os.ReadFile(fixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

func TestClassSourcePath(t *testing.T) {
	cases := []struct {
		name   string
		desc   string
		src    string
		module string
		want   string
	}{
		{
			name: "source info",
			desc: "Lcom/example/ets/pages/Index;",
			src:  "entry|entry|1.0.0|src/main/ets/pages/Index.ts",
			want: "entry/src/main/ets/pages/Index.ets",
		},
		{
			name: "windows separators",
			desc: "Lcom/example/ets/pages/Index;",
			src:  `entry|entry|1.0.0|src\main\ets\pages\Index.ts`,
			want: "entry/src/main/ets/pages/Index.ets",
		},
		{
			name:   "ets prefix",
			desc:   "Lcom/example/ets/pages/Index;",
			src:    "ets/pages/Index.ts",
			module: "entry",
			want:   "entry/src/main/ets/pages/Index.ets",
		},
		{
			name:   "descriptor fallback",
			desc:   "Lcom/example/ets/pages/Index;",
			module: "entry",
			want:   "entry/src/main/ets/pages/Index.ets",
		},
		{
			name:   "traversal is ignored",
			desc:   "Lfoo/Bar;",
			src:    "../../outside/Evil.ts",
			module: "entry",
			want:   "entry/src/main/ets/Bar.ets",
		},
		{
			name:   "global record",
			desc:   "L_GLOBAL;",
			module: "entry",
			want:   "entry/src/main/ets/_GLOBAL.ets",
		},
		{
			name:   "pkg_modules",
			desc:   "Lpkg_modules/foo/bar;",
			module: "entry",
			want:   "pkg_modules/foo/bar.ets",
		},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			got := classSourcePath(&abc.Class{Descriptor: c.desc, SourceFile: c.src}, c.module)
			if got != c.want {
				t.Fatalf("classSourcePath(%q, %q) = %q, want %q", c.src, c.module, got, c.want)
			}
		})
	}
}

func TestBuildProjectFixture(t *testing.T) {
	f := openFixture(t)
	files, stats, warnings := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 1)
	if len(warnings) != 0 {
		t.Fatalf("warnings: %v", warnings)
	}
	if len(files) != 1 || files[0].Path != "entry/src/main/ets/_GLOBAL.ets" {
		t.Fatalf("unexpected files: %+v", files)
	}
	if stats.Classes != 1 || stats.Methods != 9 || stats.Files != 1 {
		t.Fatalf("unexpected stats: %+v", stats)
	}
	want, err := os.ReadFile("../../testdata/structure_default_api.ets")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(files[0].Content, want) {
		t.Fatalf("output mismatch:\n--- got ---\n%s\n--- want ---\n%s", files[0].Content, want)
	}
}

func TestBuildProjectWorkerCountDoesNotChangeOutput(t *testing.T) {
	f := openFixture(t)
	one, _, _ := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 1)
	many, _, _ := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 8)
	if len(one) != len(many) {
		t.Fatalf("file counts differ: %d vs %d", len(one), len(many))
	}
	for i := range one {
		if one[i].Path != many[i].Path || !bytes.Equal(one[i].Content, many[i].Content) {
			t.Fatalf("file %d differs between worker counts", i)
		}
	}
}
