package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestModuleLayoutNestedGroupPrefixesAreDistinct(t *testing.T) {
	c := &abc.Class{
		ID: 0x600, Name: "u2", Descriptor: "L&u2&;",
		Methods: []*abc.Method{
			{ID: 0x601, ClassID: 0x600, Name: "#&@0~@a=#FinderObjectBaseInfo"},
			{ID: 0x602, ClassID: 0x600, Name: "#&@0~@a>#id"},
			{ID: 0x603, ClassID: 0x600, Name: "#&@0~@1c9=#Stats"},
			{ID: 0x604, ClassID: 0x600, Name: "#&@0~@1c9>#liveId"},
			{ID: 0x605, ClassID: 0x600, Name: "#&@0&@3f~@43=#MD5Info"},
			{ID: 0x606, ClassID: 0x600, Name: "#&@0&@3f~@43>#md5"},
			{ID: 0x607, ClassID: 0x600, Name: "#&@0&@c0~@c1=#TextBox"},
			{ID: 0x608, ClassID: 0x600, Name: "#&@0&@c0~@c1>#text"},
			{ID: 0x609, ClassID: 0x600, Name: "#&@0~@43=#RootSameIndex"},
			{ID: 0x60a, ClassID: 0x600, Name: "#&@0&@10&@11~@12=#Deep"},
			{ID: 0x60b, ClassID: 0x600, Name: "#&@0&@10&@11~@12<#create"},
			{ID: 0x60c, ClassID: 0x600, Name: "func_main_0"},
		},
	}
	out, layout, _ := renderTestModule(t, c, nil, nil)
	if layout.failSafe {
		t.Fatalf("nested group prefixes fell back: %+v", layout)
	}
	wantGroups := map[string]string{
		"#&@0~@a":          "FinderObjectBaseInfo",
		"#&@0~@1c9":        "Stats",
		"#&@0&@3f~@43":     "MD5Info",
		"#&@0&@c0~@c1":     "TextBox",
		"#&@0~@43":         "RootSameIndex",
		"#&@0&@10&@11~@12": "Deep",
	}
	if len(layout.groups) != len(wantGroups) {
		t.Fatalf("groups = %d, want %d: %+v", len(layout.groups), len(wantGroups), layout.groups)
	}
	seenKeys := map[string]bool{}
	for _, g := range layout.groups {
		if seenKeys[g.key] {
			t.Fatalf("duplicate group key %q", g.key)
		}
		seenKeys[g.key] = true
		if want, ok := wantGroups[g.key]; !ok || g.name != want {
			t.Fatalf("group key %q name = %q, want %q (ok=%v)", g.key, g.name, want, ok)
		}
	}
	for _, want := range []string{
		"class FinderObjectBaseInfo {", "  id(",
		"class Stats {", "  liveId(",
		"class MD5Info {", "  md5(",
		"class TextBox {", "  text(",
		"class RootSameIndex {",
		"class Deep {", "  create(",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in rendered layout:\n%s", want, out)
		}
	}
	if strings.Contains(out, "class u2 {\n") {
		t.Fatalf("module record was flattened into a class:\n%s", out)
	}
}

func TestModuleLayoutNamedGroupAndNestedPrefixes(t *testing.T) {
	c := &abc.Class{
		ID: 0x700, Name: "u2", Descriptor: "L&u2&;",
		Methods: []*abc.Method{
			{ID: 0x701, ClassID: 0x700, Name: "#&@0~@12c=#TabInfo"},
			{ID: 0x702, ClassID: 0x700, Name: "#&@0~@12c>#tabScene"},
			{ID: 0x703, ClassID: 0x700, Name: "#&@0&@264&@265~Icon=#Icon"},
			{ID: 0x704, ClassID: 0x700, Name: "#&@0&@264&@265~Icon>#imageKey"},
			{ID: 0x705, ClassID: 0x700, Name: "#&@0&@264&@265~Icon<#create"},
			{ID: 0x706, ClassID: 0x700, Name: "#&@0&@9*@a*@c^7~@d=#Z"},
			{ID: 0x707, ClassID: 0x700, Name: "#&@0&@9*@a*@c^7~@d>#error"},
			{ID: 0x708, ClassID: 0x700, Name: "#&@0%#EmojiStatus"},
			{ID: 0x709, ClassID: 0x700, Name: "#&@0&@78%#Type"},
			{ID: 0x70a, ClassID: 0x700, Name: "#&@0&#TabInfo"},
			{ID: 0x70b, ClassID: 0x700, Name: "#&@0&@237&#PathInfo"},
			{ID: 0x70c, ClassID: 0x700, Name: "#&@0*#k5332"},
			{ID: 0x70d, ClassID: 0x700, Name: "#&#micromsg_aff"},
			{ID: 0x70e, ClassID: 0x700, Name: "#*#delay"},
			{ID: 0x70f, ClassID: 0x700, Name: "#*@1*#"},
			{ID: 0x710, ClassID: 0x700, Name: "func_main_0"},
		},
	}
	layout := buildModuleLayout(c, nil)
	if layout.failSafe {
		t.Fatalf("nested named declarations fell back: %+v", layout)
	}
	if len(layout.groups) != 3 {
		t.Fatalf("groups = %+v, want TabInfo, Icon, Z", layout.groups)
	}
	wantGroupNames := map[string]string{
		"#&@0~@12c":           "TabInfo",
		"#&@0&@264&@265~Icon": "Icon",
		"#&@0&@9*@a*@c^7~@d":  "Z",
	}
	for _, g := range layout.groups {
		if want, ok := wantGroupNames[g.key]; !ok || g.name != want {
			t.Fatalf("group key %q name = %q, want %q (ok=%v)", g.key, g.name, want, ok)
		}
	}
	if len(layout.enums) != 2 || layout.enums[0].name != "EmojiStatus" || layout.enums[1].name != "Type" {
		t.Fatalf("enums = %+v, want EmojiStatus, Type", layout.enums)
	}
	wantTops := map[string]bool{
		"#&@0&#TabInfo":       true,
		"#&@0&@237&#PathInfo": true,
		"#&@0*#k5332":         true,
		"#&#micromsg_aff":     true,
		"#*#delay":            true,
		"#*@1*#":              false,
	}
	if len(layout.tops) != len(wantTops) {
		t.Fatalf("tops = %d, want %d: %+v", len(layout.tops), len(wantTops), layout.tops)
	}
	for _, top := range layout.tops {
		want, ok := wantTops[top.method.Name]
		if !ok || top.named != want {
			t.Fatalf("top %q named = %v, want %v (ok=%v)", top.method.Name, top.named, want, ok)
		}
	}
}

func TestParseModuleMethodNestedPrefixKinds(t *testing.T) {
	cases := []struct {
		name     string
		kind     moduleMethodKind
		groupKey string
		ctorName string
	}{
		{"#&@0~@a>#id", moduleMethodGroupMethod, "#&@0~@a", ""},
		{"#&@0~@1c9=#Stats", moduleMethodGroupCtor, "#&@0~@1c9", "Stats"},
		{"#&@0&@3f~@43=#MD5Info", moduleMethodGroupCtor, "#&@0&@3f~@43", "MD5Info"},
		{"#&@0&@3f~@43>#md5", moduleMethodGroupMethod, "#&@0&@3f~@43", ""},
		{"#&@0&@264&@265~Icon=#Icon", moduleMethodGroupCtor, "#&@0&@264&@265~Icon", "Icon"},
		{"#&@0&@264&@265~Icon<#create", moduleMethodGroupMethod, "#&@0&@264&@265~Icon", ""},
		{"#~@6>@b~@c=#v6238", moduleMethodGroupCtor, "#~@6>@b~@c", "v6238"},
		{"#~@6>@b~@c>#closeShareSheet", moduleMethodGroupMethod, "#~@6>@b~@c", ""},
		{"#~@6>@b~@c>@d*#", moduleMethodGroupMethod, "#~@6>@b~@c", ""},
		{"#&@0~a=#NamedRoot", moduleMethodGroupCtor, "#&@0~a", "NamedRoot"},
		{"#&@0%#EmojiStatus", moduleMethodEnum, "", "EmojiStatus"},
		{"#&@0&@78%#Type", moduleMethodEnum, "", "Type"},
		{"#%#TopEnum", moduleMethodEnum, "", "TopEnum"},
		{"#&#micromsg_aff", moduleMethodTopNamed, "", ""},
		{"#&@0&#TabInfo", moduleMethodTopNamed, "", ""},
		{"#&@0&@237&#PathInfo", moduleMethodTopNamed, "", ""},
		{"#&@0*#k5332", moduleMethodTopNamed, "", ""},
		{"#*#delay", moduleMethodTopNamed, "", ""},
		{"#*@1*#", moduleMethodTopAnon, "", ""},
		{"#*#^1", moduleMethodTopAnon, "", ""},
		{"func_main_0", moduleMethodSkipped, "", ""},
	}
	for _, tc := range cases {
		got := parseModuleMethod(&abc.Method{Name: tc.name})
		if got.kind != tc.kind || got.groupKey != tc.groupKey || got.ctorName != tc.ctorName {
			t.Fatalf("parseModuleMethod(%q) = %+v, want kind=%v key=%q name=%q", tc.name, got, tc.kind, tc.groupKey, tc.ctorName)
		}
	}
}

func TestModuleLayoutSplitsNestedClassInsideMethodScope(t *testing.T) {
	c := &abc.Class{
		ID: 0x900, Name: "page", Descriptor: "L&entry/src/main/ets/pages/page&;",
		Methods: []*abc.Method{
			{ID: 0x901, ClassID: 0x900, Name: "#~@6=#Outer"},
			{ID: 0x902, ClassID: 0x900, Name: "#~@6>#aboutToAppear"},
			{ID: 0x903, ClassID: 0x900, Name: "#~@6>@b~@c=#Inner"},
			{ID: 0x904, ClassID: 0x900, Name: "#~@6>@b~@c>#run"},
			{ID: 0x905, ClassID: 0x900, Name: "func_main_0"},
		},
	}
	out, layout, _ := renderTestModule(t, c, nil, nil)
	if layout.failSafe {
		t.Fatalf("nested class inside method fell back: %+v", layout)
	}
	if len(layout.groups) != 2 {
		t.Fatalf("groups = %+v, want Outer and Inner", layout.groups)
	}
	want := map[string]string{"#~@6": "Outer", "#~@6>@b~@c": "Inner"}
	for _, g := range layout.groups {
		if name, ok := want[g.key]; !ok || g.name != name {
			t.Fatalf("group key %q name = %q, want %q (ok=%v)", g.key, g.name, name, ok)
		}
	}
	outerAt := strings.Index(out, "class Outer")
	innerAt := strings.Index(out, "class Inner")
	runAt := strings.Index(out, "  run(")
	if outerAt < 0 || innerAt < 0 || runAt < 0 {
		t.Fatalf("missing rendered classes/method:\n%s", out)
	}
	if !(outerAt < innerAt && innerAt < runAt) {
		t.Fatalf("nested class method ran outside Inner (outer=%d inner=%d run=%d):\n%s", outerAt, innerAt, runAt, out)
	}
}

func TestModuleLayoutMalformedNestedPrefixesFailSafe(t *testing.T) {
	malformed := []string{
		"#&@0garbage~@43=#Bad",
		"#&@0&@~@43=#Bad",
		"#&@0&@3f~@=#Bad",
		"#&@0&@3f~@zz=#Bad",
		"#&@0&#",
		"#&@0&#1Bad",
		"#&@0&@#Bad",
		"#&@0~=#Bad",
		"#&@0~Icon~Other=#Bad",
		"#&@0*@*#Bad",
		"#&@0%#",
	}
	for _, bad := range malformed {
		t.Run(bad, func(t *testing.T) {
			if got := parseModuleMethod(&abc.Method{Name: bad}); got.kind != moduleMethodOrdinary {
				t.Fatalf("parseModuleMethod(%q) = %+v, want ordinary", bad, got)
			}
			assertMalformedLayoutFallsBack(t, bad)
		})
	}
	// An empty encoded class name is parsed as a group constructor but still
	// fails layout validation instead of producing an unnamed class.
	if got := parseModuleMethod(&abc.Method{Name: "#&@0&@3f~@43=#"}); got.kind != moduleMethodGroupCtor || got.ctorName != "" {
		t.Fatalf("empty nested constructor name = %+v", got)
	}
	assertMalformedLayoutFallsBack(t, "#&@0&@3f~@43=#")
}

func assertMalformedLayoutFallsBack(t *testing.T, bad string) {
	t.Helper()
	c := &abc.Class{
		ID: 0x800, Name: "Broken", Descriptor: "L&broken&;",
		Methods: []*abc.Method{
			{ID: 0x801, ClassID: 0x800, Name: "#&@0~@1=#Good"},
			{ID: 0x802, ClassID: 0x800, Name: bad},
		},
	}
	if layout := buildModuleLayout(c, nil); !layout.failSafe {
		t.Fatalf("record with malformed method %q did not fail safe: %+v", bad, layout)
	}
}
