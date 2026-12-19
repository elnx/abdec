package abc

import "testing"

func TestIsConstructor(t *testing.T) {
	tests := []struct {
		name   string
		method *Method
		want   bool
	}{
		// Real constructors in encoded ArkTS records.
		{"encoded constructor", &Method{Name: "#~@6=#h4527", AccessFlags: 0x10108}, true},
		{"encoded constructor without flag", &Method{Name: "#~@0=#Index"}, true},

		// Ordinary methods whose records wrongly set ACC_CONSTRUCTOR (0x10000).
		{"group method with flag", &Method{Name: "#~@6>#a4841", AccessFlags: 0x10408}, false},
		{"group lambda with flag", &Method{Name: "#~@6>@7*#", AccessFlags: 0x10208}, false},
		{"group method named init with flag", &Method{Name: "#~@6>#init", AccessFlags: 0x10008}, false},
		{"top-level function with flag", &Method{Name: "#*#foo", AccessFlags: 0x10008}, false},
		{"top-level lambda with flag", &Method{Name: "#*@0*#", AccessFlags: 0x10008}, false},
		{"all-methods-a flag", &Method{Name: "#~@6>#field", AccessFlags: 0xa0008}, false},
		{"all-methods-b flag", &Method{Name: "#~@6>#render", AccessFlags: 0xb0108}, false},

		// Plain methods keep existing behavior.
		{"plain method", &Method{Name: "format", AccessFlags: 0x0001}, false},
		{"plain method with static flag", &Method{Name: "betaHelper", AccessFlags: 0x0008}, false},
		{"plain method with constructor flag", &Method{Name: "Widget", AccessFlags: 0x10000}, true},
		{"synthetic ctor name without flag", &Method{Name: "<ctor>"}, false},
		{"synthetic ctor name with flag", &Method{Name: "<ctor>", AccessFlags: 0x10000}, true},
	}
	for _, tc := range tests {
		if got := tc.method.IsConstructor(); got != tc.want {
			t.Errorf("%s: IsConstructor(%q, %#x) = %v, want %v",
				tc.name, tc.method.Name, tc.method.AccessFlags, got, tc.want)
		}
	}
}
