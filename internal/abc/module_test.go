package abc

import "testing"

func TestNormalizeModuleRequest(t *testing.T) {
	cases := map[string]string{
		"@normalized:Y&&&libnfcprobe.so&": "libnfcprobe.so",
		"@ohos:hilog":                     "@ohos:hilog",
		"@bundle:com.example/entry/Index": "@bundle:com.example/entry/Index",
	}
	for in, want := range cases {
		if got := NormalizeModuleRequest(in); got != want {
			t.Fatalf("NormalizeModuleRequest(%q) = %q, want %q", in, got, want)
		}
	}
}

func TestExternalModuleSlots(t *testing.T) {
	md := &ModuleData{
		Imports: []ModuleImport{
			{LocalName: "hilog", RequestIndex: 1},
			{LocalName: "native", RequestIndex: 0},
		},
	}
	slots := md.ExternalModuleNames()
	if slots[0] != "hilog" || slots[1] != "native" {
		t.Fatalf("slots = %#v", slots)
	}
}
