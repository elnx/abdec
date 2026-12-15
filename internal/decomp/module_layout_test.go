package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func newModuleLayoutFixture(c *abc.Class) (*abc.File, *methodCache) {
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{c},
		ClassByID: map[uint32]*abc.Class{c.ID: c},
	}
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	return f, cache
}

func renderTestModule(t *testing.T, c *abc.Class, refs map[uint32]map[uint32]bool, exported map[string]bool) (string, moduleLayout, map[string]bool) {
	t.Helper()
	for _, m := range c.Methods {
		if m.ClassID == 0 {
			m.ClassID = c.ID
		}
	}
	layout := buildModuleLayout(c, refs)
	f, cache := newModuleLayoutFixture(c)
	var b strings.Builder
	inline := map[string]bool{}
	renderModuleLayout(&b, f, c, layout, map[string]int{}, cache, &groupBuild{}, exported, inline)
	return b.String(), layout, inline
}

func TestModuleLayoutClassWithTopLevelFunctions(t *testing.T) {
	c := &abc.Class{
		ID: 0x100, Name: "EntryAbility",
		Descriptor: "L&entry/src/main/ets/entryability/EntryAbility&;",
		Fields:     []*abc.Field{{Name: "count", TypeText: "number"}},
		Methods: []*abc.Method{
			{ID: 0x101, ClassID: 0x100, Name: "#*#delay"},
			{ID: 0x102, ClassID: 0x100, Name: "#~@1=#EntryAbility"},
			{ID: 0x103, ClassID: 0x100, Name: "#~@1>#onCreate"},
			{ID: 0x104, ClassID: 0x100, Name: "func_main_0"},
		},
	}
	out, layout, _ := renderTestModule(t, c, nil, nil)
	if layout.failSafe {
		t.Fatal("real class with constructor group unexpectedly fell back")
	}
	if len(layout.tops) != 1 || layout.tops[0].method.Name != "#*#delay" {
		t.Fatalf("tops = %+v, want only #*#delay", layout.tops)
	}
	if len(layout.groups) != 1 || layout.groups[0].name != "EntryAbility" || !layout.groups[0].primary {
		t.Fatalf("groups = %+v, want primary EntryAbility", layout.groups)
	}
	for _, want := range []string{
		"function delay(...args: any[]): any {\n",
		"export class EntryAbility {\n",
		"  constructor(...args: any[]) {\n",
		"  onCreate(...args: any[]): any {\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "  delay(") {
		t.Fatalf("top-level delay stayed inside the class:\n%s", out)
	}
}

func TestModuleLayoutModuleFunctionsAndNestedClass(t *testing.T) {
	c := &abc.Class{
		ID: 0x200, Name: "rpcUtil",
		Descriptor: "L&entry/src/main/ets/util/rpcUtil&;",
		Methods: []*abc.Method{
			{ID: 0x201, ClassID: 0x200, Name: "#*#getSA"},
			{ID: 0x202, ClassID: 0x200, Name: "#*@0*#"},
			{ID: 0x203, ClassID: 0x200, Name: "#~@0=#LoadSACallbackStub"},
			{ID: 0x204, ClassID: 0x200, Name: "#~@0>#onRemoteMessageRequest"},
			{ID: 0x205, ClassID: 0x200, Name: "#*#loadSA"},
			{ID: 0x206, ClassID: 0x200, Name: "func_main_0"},
		},
	}
	fixFile, fixCache := newModuleLayoutFixture(c)
	c.Methods[2].Code = &abc.Code{}
	fixCache.m[c.Methods[2]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{Target: &Prop{Obj: varExpr("this"), Name: "saId"}, Value: varExpr("a3")},
		&Assign{Target: &Prop{Obj: varExpr("this"), Name: "resolveFn"}, Value: varExpr("a4")},
	}}}
	refs := map[uint32]map[uint32]bool{0x201: {0x202: true}}
	exported := map[string]bool{"getSA": true}
	layout := buildModuleLayout(c, refs)
	if layout.failSafe {
		t.Fatal("module layout unexpectedly fell back")
	}
	var b strings.Builder
	inline := map[string]bool{}
	renderModuleLayout(&b, fixFile, c, layout, map[string]int{}, fixCache, &groupBuild{}, exported, inline)
	out := b.String()
	if !inline["getSA"] {
		t.Fatalf("getSA was not marked for inline export: %v", inline)
	}
	for _, want := range []string{
		"export function getSA(...args: any[]): any {\n",
		"function loadSA(...args: any[]): any {\n",
		"function $(...args: any[]): any {\n",
		"export class LoadSACallbackStub {\n",
		"  saId: any;\n",
		"  resolveFn: any;\n",
		"  constructor(...args: any[]) {\n",
		"  onRemoteMessageRequest(...args: any[]): any {\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "class rpcUtil") {
		t.Fatalf("synthetic module wrapper class was emitted:\n%s", out)
	}
	if strings.Contains(out, "LoadSACallbackStub({\n") {
		t.Fatalf("unexpected constructor signature:\n%s", out)
	}

	stripped := stripInlineModuleExports([]abc.ModuleExport{
		{Kind: "local", LocalName: "getSA", ExportName: "getSA"},
		{Kind: "local", LocalName: "getSA", ExportName: "aliased"},
		{Kind: "local", LocalName: "loadSA", ExportName: "loadSA"},
	}, inline)
	if len(stripped) != 2 || stripped[0].ExportName != "aliased" || stripped[1].LocalName != "loadSA" {
		t.Fatalf("stripInlineModuleExports = %+v", stripped)
	}
}

func TestModuleLayoutPureFunctionModule(t *testing.T) {
	c := &abc.Class{
		ID: 0x300, Name: "util",
		Descriptor: "L&entry/src/main/ets/util/util&;",
		Methods: []*abc.Method{
			{ID: 0x301, ClassID: 0x300, Name: "#*#one"},
			{ID: 0x302, ClassID: 0x300, Name: "#*#two"},
			{ID: 0x303, ClassID: 0x300, Name: "#*@0*#"},
			{ID: 0x304, ClassID: 0x300, Name: "#*@1*#"},
			{ID: 0x305, ClassID: 0x300, Name: "func_main_0"},
		},
	}
	refs := map[uint32]map[uint32]bool{0x301: {0x303: true}}
	out, layout, _ := renderTestModule(t, c, refs, map[string]bool{"one": true})
	if layout.failSafe {
		t.Fatal("pure function module unexpectedly fell back")
	}
	if len(layout.groups) != 0 {
		t.Fatalf("pure module has class groups: %+v", layout.groups)
	}
	if len(layout.tops) != 4 {
		t.Fatalf("tops = %d, want 4", len(layout.tops))
	}
	wantReachable := map[string]bool{"#*#one": true, "#*#two": true, "#*@0*#": true, "#*@1*#": false}
	for _, top := range layout.tops {
		if top.reachable != wantReachable[top.method.Name] {
			t.Fatalf("%s reachable = %v, want %v", top.method.Name, top.reachable, wantReachable[top.method.Name])
		}
	}
	for _, want := range []string{
		"export function one(...args: any[]): any {\n",
		"function two(...args: any[]): any {\n",
		"function $(...args: any[]): any {\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "function $_2(") {
		t.Fatalf("unreferenced top-level lambda was rendered:\n%s", out)
	}
	if strings.Contains(out, "class util") {
		t.Fatalf("pure function module emitted a synthetic class wrapper:\n%s", out)
	}
}

func TestModuleLayoutEmptySuffixTopLambdasAreAnonymous(t *testing.T) {
	c := &abc.Class{
		ID: 0x500, Name: "Index",
		Descriptor: "L&entry/src/main/ets/pages/Index&;",
		Methods: []*abc.Method{
			{ID: 0x501, ClassID: 0x500, Name: "#*#helper"},
			{ID: 0x502, ClassID: 0x500, Name: "#*#"},
			{ID: 0x503, ClassID: 0x500, Name: "#*#^1"},
			{ID: 0x504, ClassID: 0x500, Name: "func_main_0"},
		},
	}
	refs := map[uint32]map[uint32]bool{0x501: {0x502: true}}
	layout := buildModuleLayout(c, refs)
	if layout.failSafe {
		t.Fatal("layout unexpectedly fell back")
	}
	if len(layout.tops) != 3 {
		t.Fatalf("tops = %d, want 3", len(layout.tops))
	}
	if layout.tops[0].named != true {
		t.Fatal("named top function misclassified")
	}
	if layout.tops[1].named || !layout.tops[1].reachable {
		t.Fatalf("empty-suffix lambda = %+v, want anonymous and reachable", layout.tops[1])
	}
	if layout.tops[2].named || layout.tops[2].reachable {
		t.Fatalf("numeric-suffix lambda = %+v, want anonymous and unreachable", layout.tops[2])
	}
}

func TestModuleLayoutMalformedNamesFallBack(t *testing.T) {
	cases := []struct {
		name    string
		methods []*abc.Method
	}{
		{
			name: "ordinary methods with top-level prefix",
			methods: []*abc.Method{
				{ID: 0x401, ClassID: 0x400, Name: "helper"},
				{ID: 0x402, ClassID: 0x400, Name: "#*#top"},
			},
		},
		{
			name: "class group without constructor",
			methods: []*abc.Method{
				{ID: 0x411, ClassID: 0x400, Name: "#*#delay"},
				{ID: 0x412, ClassID: 0x410, Name: "#~@0>#orphan"},
			},
		},
		{
			name: "anonymous constructor",
			methods: []*abc.Method{
				{ID: 0x421, ClassID: 0x420, Name: "#~@0=@0*#"},
				{ID: 0x422, ClassID: 0x420, Name: "#~@0>#run"},
			},
		},
		{
			name: "empty constructor class name",
			methods: []*abc.Method{
				{ID: 0x431, ClassID: 0x430, Name: "#~@0=#"},
			},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			c := &abc.Class{ID: 0x400, Name: "Broken", Descriptor: "L&broken&;", Methods: tc.methods}
			out, layout, _ := renderTestModule(t, c, nil, nil)
			if !layout.failSafe {
				t.Fatalf("layout did not fall back: %+v", layout)
			}
			if !strings.Contains(out, "export class Broken {\n") {
				t.Fatalf("fail-safe did not keep the record class:\n%s", out)
			}
			for _, m := range tc.methods {
				if m.Name == "func_main_0" {
					continue
				}
				name := methodDisplayName(m, map[string]int{})
				if !strings.Contains(out, name+"(") {
					t.Fatalf("method %q (%s) was dropped from fail-safe output:\n%s", m.Name, name, out)
				}
			}
		})
	}
}

func TestModuleLayoutMethodRefsMatchDefinitions(t *testing.T) {
	c := &abc.Class{
		ID: 0x500, Name: "probe",
		Descriptor: "L&entry/src/main/ets/util/probe&;",
		Methods: []*abc.Method{
			{ID: 0x501, ClassID: 0x500, Name: "#*#log"},
			{ID: 0x502, ClassID: 0x500, Name: "#*#getSA"},
			{ID: 0x503, ClassID: 0x500, Name: "#~@1=#TxResult"},
			{ID: 0x504, ClassID: 0x500, Name: "#~@1>#log"},
			{ID: 0x505, ClassID: 0x500, Name: "#~@1>#log"},
			{ID: 0x506, ClassID: 0x500, Name: "#~@0=#ProbeConfig"},
		},
	}
	out, layout, _ := renderTestModule(t, c, nil, nil)
	if layout.failSafe {
		t.Fatal("module layout unexpectedly fell back")
	}
	for _, want := range []string{
		"function log(...args: any[]): any {\n",
		"function getSA(...args: any[]): any {\n",
		"export class TxResult {\n",
		"  log(...args: any[]): any {\n",
		"  log_2(...args: any[]): any {\n",
		"export class ProbeConfig {\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	f, _ := newModuleLayoutFixture(c)
	refs := []struct {
		name string
		id   uint32
		want string
	}{
		{"#*#log", 0x501, "log"},
		{"#*#getSA", 0x502, "getSA"},
		{"#~@0=#ProbeConfig", 0x506, "ProbeConfig"},
		{"#~@1=#TxResult", 0x503, "TxResult"},
		{"#~@1>#log", 0x504, "log"},
		{"#~@1>#log", 0x505, "log_2"},
	}
	for _, tc := range refs {
		fresh := &abc.Method{ID: tc.id, ClassID: c.ID, Name: tc.name}
		if got := methodRefName(f, fresh); got != tc.want {
			t.Fatalf("reference %q = %q, want %q", tc.name, got, tc.want)
		}
	}
}

func TestModuleLayoutSuppressesEmptyDefaultConstructor(t *testing.T) {
	cases := []struct {
		name  string
		stmts []Stmt
	}{
		{name: "empty body"},
		{name: "trivial return this", stmts: []Stmt{&Return{Value: varExpr("this")}}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			c := &abc.Class{
				ID: 0x600, Name: "Empty",
				Descriptor: "L&entry/src/main/ets/util/empty&;",
				Methods: []*abc.Method{
					{ID: 0x601, ClassID: 0x600, Name: "#~@0=#Empty"},
				},
			}
			f, cache := newModuleLayoutFixture(c)
			c.Methods[0].Code = &abc.Code{}
			cache.m[c.Methods[0]] = &methodEntry{res: &Result{Stmts: tc.stmts}}
			layout := buildModuleLayout(c, nil)
			var b strings.Builder
			renderModuleLayout(&b, f, c, layout, map[string]int{}, cache, &groupBuild{}, nil, nil)
			out := b.String()
			if !strings.Contains(out, "export class Empty {") {
				t.Fatalf("class declaration missing:\n%s", out)
			}
			if strings.Contains(out, "constructor(...args: any[])") {
				t.Fatalf("synthetic default constructor was preserved:\n%s", out)
			}
		})
	}
}
