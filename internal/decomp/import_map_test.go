package decomp

import (
	"reflect"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestRenderModuleImportLinesRelativePaths(t *testing.T) {
	sourcePath := "entry/src/main/ets/entryability/EntryAbility.ets"
	imports := []abc.ModuleImport{
		{LocalName: "ProbeRunner", ImportName: "ProbeRunner", Request: "entry/src/main/ets/util/ProbeRunner"},
		{LocalName: "Probe", ImportName: "default", Request: "entry/src/main/ets/util/Probe.ets"},
		{LocalName: "probeNs", Namespace: true, Request: "entry/src/main/ets/util/probe"},
		{LocalName: "keep", Request: "../already/relative"},
	}
	want := []string{
		"import { ProbeRunner } from '../util/ProbeRunner';",
		"import Probe from '../util/Probe';",
		"import * as probeNs from '../util/probe';",
		"import keep from '../already/relative';",
	}
	if got := renderModuleImportLines(sourcePath, imports); !reflect.DeepEqual(got, want) {
		t.Fatalf("got:\n%v\nwant:\n%v", got, want)
	}

	sameDir := []abc.ModuleImport{
		{LocalName: "Probe", ImportName: "Probe", Request: "entry/src/main/ets/pages/Probe"},
	}
	if got, want := renderModuleImportLines("entry/src/main/ets/pages/Index.ets", sameDir), []string{"import { Probe } from './Probe';"}; !reflect.DeepEqual(got, want) {
		t.Fatalf("same dir got %v, want %v", got, want)
	}
}

func TestRenderModuleImportLinesDirectOhos(t *testing.T) {
	sourcePath := "entry/src/main/ets/pages/Index.ets"
	imports := []abc.ModuleImport{
		{LocalName: "rpc", ImportName: "default", Request: "@ohos:rpc"},
		{LocalName: "fs", ImportName: "default", Request: "@ohos:file.fs"},
		{LocalName: "renamed", ImportName: "orig", Request: "@ohos:some.unknown"},
		{LocalName: "ns", Namespace: true, Request: "@ohos:rpc"},
	}
	want := []string{
		"import rpc from '@ohos.rpc';",
		"import fs from '@ohos.file.fs';",
		"import { orig as renamed } from '@ohos.some.unknown';",
		"import * as ns from '@ohos.rpc';",
	}
	if got := renderModuleImportLines(sourcePath, imports); !reflect.DeepEqual(got, want) {
		t.Fatalf("got:\n%v\nwant:\n%v", got, want)
	}
}

func TestRenderModuleImportLinesKitGroupingAndAliases(t *testing.T) {
	sourcePath := "entry/src/main/ets/pages/Index.ets"
	imports := []abc.ModuleImport{
		{LocalName: "UIAbility", ImportName: "default", Request: "@ohos:app.ability.UIAbility"},
		{LocalName: "hilog", ImportName: "default", Request: "@ohos:hilog"},
		{LocalName: "ConfigurationConstant", ImportName: "default", Request: "@ohos:app.ability.ConfigurationConstant"},
		{LocalName: "appCommon", ImportName: "default", Request: "@ohos:app.ability.common"},
		{LocalName: "Err", ImportName: "BusinessError", Request: "@ohos:base"},
		{LocalName: "process", ImportName: "default", Request: "@ohos:process"},
		{LocalName: "ns", Namespace: true, Request: "@ohos:hilog"},
		{LocalName: "x", ImportName: "NotInKit", Request: "@ohos:app.ability.common"},
	}
	want := []string{
		"import { ConfigurationConstant, UIAbility, common as appCommon } from '@kit.AbilityKit';",
		"import { hilog } from '@kit.PerformanceAnalysisKit';",
		"import { BusinessError as Err } from '@kit.BasicServicesKit';",
		"import { process } from '@kit.ArkTS';",
		"import * as ns from '@kit.PerformanceAnalysisKit';",
		"import { NotInKit as x } from '@ohos.app.ability.common';",
	}
	if got := renderModuleImportLines(sourcePath, imports); !reflect.DeepEqual(got, want) {
		t.Fatalf("got:\n%v\nwant:\n%v", got, want)
	}
}

func TestRenderModuleImportLinesDefaultAliasAndDedup(t *testing.T) {
	sourcePath := "entry/src/main/ets/pages/Index.ets"
	imports := []abc.ModuleImport{
		{LocalName: "acl", ImportName: "default", Request: "@ohos:abilityAccessCtrl"},
		{LocalName: "abilityAccessCtrl", ImportName: "default", Request: "@ohos:abilityAccessCtrl"},
	}
	want := []string{"import { abilityAccessCtrl, abilityAccessCtrl as acl } from '@kit.AbilityKit';"}
	if got := renderModuleImportLines(sourcePath, imports); !reflect.DeepEqual(got, want) {
		t.Fatalf("got:\n%v\nwant:\n%v", got, want)
	}
}

func TestRenderModuleImportLinesUnknownRequestsUnchanged(t *testing.T) {
	sourcePath := "entry/src/main/ets/pages/Index.ets"
	imports := []abc.ModuleImport{
		{LocalName: "pkg", ImportName: "default", Request: "@custom/pkg"},
		{LocalName: "bundle", ImportName: "default", Request: "@bundle:com.example/entry/Foo"},
		{LocalName: "rel", ImportName: "default", Request: "./local"},
	}
	want := []string{
		"import pkg from '@custom/pkg';",
		"import bundle from '@bundle:com.example/entry/Foo';",
		"import rel from './local';",
	}
	if got := renderModuleImportLines(sourcePath, imports); !reflect.DeepEqual(got, want) {
		t.Fatalf("got:\n%v\nwant:\n%v", got, want)
	}
}

func TestRenderModuleExportLinesRewrite(t *testing.T) {
	sourcePath := "entry/src/main/ets/pages/Index.ets"
	exports := []abc.ModuleExport{
		{Kind: "local", LocalName: "foo", ExportName: "foo"},
		{Kind: "star", Request: "entry/src/main/ets/util/Probe"},
		{Kind: "indirect", ImportName: "getSA", ExportName: "getSA", Request: "entry/src/main/ets/pages/rpcUtil"},
		{Kind: "indirect", ImportName: "getSA", ExportName: "getDefaultSA", Request: "entry/src/main/ets/util/rpcUtil"},
		{Kind: "star", Request: "@ohos:rpc"},
		{Kind: "indirect", ImportName: "Want", ExportName: "Want", Request: "@ohos:app.ability.Want"},
		{Kind: "indirect", ImportName: "default", ExportName: "hilog", Request: "@ohos:hilog"},
		{Kind: "star", Request: "@custom/pkg"},
	}
	want := []string{
		"export { foo };",
		"export * from '../util/Probe';",
		"export { getSA } from './rpcUtil';",
		"export { getSA as getDefaultSA } from '../util/rpcUtil';",
		"export * from '@ohos.rpc';",
		"export { Want } from '@kit.AbilityKit';",
		"export { hilog } from '@kit.PerformanceAnalysisKit';",
		"export * from '@custom/pkg';",
	}
	if got := renderModuleExportLines(sourcePath, exports); !reflect.DeepEqual(got, want) {
		t.Fatalf("got:\n%v\nwant:\n%v", got, want)
	}
}
