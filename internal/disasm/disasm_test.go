package disasm

import (
	"os"
	"strconv"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestMethodDisassembly(t *testing.T) {
	data, err := os.ReadFile("../../testdata/structure_default_api.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	global := f.Classes[2]
	if global.Name != "_GLOBAL" {
		t.Fatalf("class = %q", global.Name)
	}
	m := global.Methods[0]
	if m.Name != "create" {
		t.Fatalf("method = %q", m.Name)
	}

	want := "" +
		"\tldlexvar 0, 0\n" +
		"\tsta v0\n" +
		"\tthrow.undefinedifholewithname \"BetaModel\"\n" +
		"\tmov v1, v0\n" +
		"\tnewobjrange 0, 1, v1\n" +
		"\treturn\n"
	if got := Method(f, m, false); got != want {
		t.Fatalf("disassembly mismatch:\n--- got ---\n%s--- want ---\n%s", got, want)
	}

	// Jump targets get labels and an arrow annotation.
	main := global.Methods[7]
	if main.Name != "func_main_0" {
		t.Fatalf("method = %q", main.Name)
	}
	text := Method(f, main, true)
	if !strings.Contains(text, "jump_label_") || !strings.Contains(text, "-> 0x") {
		t.Fatalf("missing jump labels:\n%s", text)
	}
	labels := Labels(main)
	if len(labels) == 0 {
		t.Fatal("Labels returned no targets")
	}
	for i := 1; i < len(labels); i++ {
		if labels[i-1] >= labels[i] {
			t.Fatalf("labels are not sorted: %v", labels)
		}
	}
	for _, off := range labels {
		if !strings.Contains(text, "jump_label_"+strconv.Itoa(off)+":") {
			t.Fatalf("missing label for offset %d", off)
		}
	}
}
