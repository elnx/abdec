package decomp

import (
	"fmt"
	"os"
	"reflect"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestAuditImportSinkClassification(t *testing.T) {
	cases := []struct {
		imp  abc.ModuleImport
		want string
	}{
		{abc.ModuleImport{LocalName: "fs", Request: "@ohos:file.fs"}, auditSinkFile},
		{abc.ModuleImport{LocalName: "fileIo", Request: "@ohos.file.fs"}, auditSinkFile},
		{abc.ModuleImport{LocalName: "fileUri", Request: "@kit.CoreFileKit", ImportName: "fileUri"}, auditSinkFile},
		{abc.ModuleImport{LocalName: "http", Request: "@ohos:net.http"}, auditSinkNetwork},
		{abc.ModuleImport{LocalName: "http", Request: "@kit.NetworkKit", ImportName: "http"}, auditSinkNetwork},
		{abc.ModuleImport{LocalName: "pasteboard", Request: "@ohos:pasteboard"}, auditSinkClipboard},
		{abc.ModuleImport{LocalName: "pasteboard", Request: "@kit.BasicServicesKit", ImportName: "pasteboard"}, auditSinkClipboard},
		{abc.ModuleImport{LocalName: "cryptoFramework", Request: "@ohos:security.cryptoFramework"}, auditSinkCrypto},
		{abc.ModuleImport{LocalName: "webview", Request: "@ohos:web.webview"}, auditSinkWebView},
		{abc.ModuleImport{LocalName: "util", Request: "@ohos:util"}, ""},
		{abc.ModuleImport{LocalName: "local", Request: "./local"}, ""},
	}
	for _, tc := range cases {
		if got := auditImportSinkCategory(tc.imp); got != tc.want {
			t.Errorf("category(%+v) = %q, want %q", tc.imp, got, tc.want)
		}
	}
}

func TestNewAuditScopeRecordsImportAndNativeMetadata(t *testing.T) {
	scope := newAuditScope(&abc.File{}, nil,
		[]abc.ModuleImport{{LocalName: "fs", Request: "@ohos:file.fs"}},
		[]NativeImport{
			{Local: "napiFn", Import: "exportFn", Request: "libfoo.so", Used: []string{"exportFn"}},
			{Local: "napiNS", Request: "libbar.so", Namespace: true, Used: []string{"make"}},
		})
	if scope.moduleSinks["fs"] != auditSinkFile {
		t.Fatalf("module sinks = %+v", scope.moduleSinks)
	}
	if scope.nativeDirect["napiFn"] != "libfoo.so:exportFn" {
		t.Fatalf("native direct = %+v", scope.nativeDirect)
	}
	if scope.nativeNamespace["napiNS"] != "libbar.so" {
		t.Fatalf("native namespace = %+v", scope.nativeNamespace)
	}
	if len(scope.nativeImports) != 2 {
		t.Fatalf("native imports = %+v", scope.nativeImports)
	}
}

func TestAuditIndicatorsFromRenderedOutputAndNativeImports(t *testing.T) {
	scope := &auditScope{
		names: map[string]bool{
			"napi": true, "napiNS": true, "fs": true, "http": true,
			"pasteboard": true, "cryptoFramework": true, "webview": true,
		},
		moduleSinks: map[string]string{
			"fs":              auditSinkFile,
			"http":            auditSinkNetwork,
			"pasteboard":      auditSinkClipboard,
			"cryptoFramework": auditSinkCrypto,
			"webview":         auditSinkWebView,
		},
		nativeDirect: map[string]string{
			"napi": "libfoo.so:doThing",
		},
		nativeNamespace: map[string]string{
			"napiNS": "libbar.so",
		},
		nativeImports: []NativeImport{{
			Local:   "napi",
			Import:  "doThing",
			Request: "libfoo.so",
			Used:    []string{"doThing"},
		}},
	}
	s := newAuditSession("entry/src/main/ets/Test.ets", scope)
	s.auditMethod(&abc.Method{Name: "probe"}, auditMethodInput{
		stmts: []Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("eval"), Args: []Expr{stringExpr("1")}}},
			&ExprStmt{Value: &New{Callee: varExpr("Function")}},
			&ExprStmt{Value: &Call{Callee: varExpr("napi")}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("napiNS"), Name: "make"}}},
			&ExprStmt{Value: &Call{Callee: &Raw{Text: "import"}, Args: []Expr{stringExpr("@mod")}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("fs"), Name: "writeSync"}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("http"), Name: "createHttp"}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("pasteboard"), Name: "getSystemPasteboard"}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("cryptoFramework"), Name: "createCipher"}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("webview"), Name: "runJavaScript"}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("webview"), Name: "loadUrl"}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("this"), Name: "loadUrl"}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("webview"), Name: "WebviewController"}}},
		},
		line: 1,
	})
	s.auditRenderedTextAt("build", strings.Join([]string{
		`import("@web");`,
		`fs.openSync("path");`,
		`this.runJavaScript("x");`,
		`// eval("not a call")`,
		`const fake = "eval('not a call') loadUrl()";`,
	}, "\n"), 20)

	_, counts := s.result()
	if counts.Total() != 0 {
		t.Fatalf("unexpected warnings for valid scope: %+v", counts)
	}
	builder := newAuditSummaryBuilder()
	builder.addFile("entry/src/main/ets/Test.ets", 2, 1, counts, s.summarySnapshot())
	summary := builder.build()
	if summary == nil {
		t.Fatal("missing indicator-only summary")
	}
	if summary.Total != 0 || len(summary.FileIndex) != 1 ||
		summary.FileIndex[0].FallbackMethods != 1 {
		t.Fatalf("summary = %+v", summary)
	}
	byKind := map[string]AuditIndicatorSummary{}
	for _, ind := range summary.Indicators {
		byKind[ind.Kind] = ind
	}
	want := map[string]struct {
		count int
		name  string
	}{
		AuditIndicatorNativeExport:  {1, "libfoo.so:doThing"},
		AuditIndicatorNativeCall:    {2, "libbar.so:make"},
		AuditIndicatorDynamicImport: {2, "@web"},
		AuditIndicatorDynamicCode:   {2, "Function"},
		AuditIndicatorWebViewLoad:   {2, "loadUrl"},
		AuditIndicatorWebViewScript: {2, "runJavaScript"},
		AuditIndicatorWebViewAPI:    {1, "WebviewController"},
		AuditIndicatorFileSink:      {2, "writeSync"},
		AuditIndicatorNetworkSink:   {1, "createHttp"},
		AuditIndicatorClipboardSink: {1, "getSystemPasteboard"},
		AuditIndicatorCryptoSink:    {1, "createCipher"},
	}
	for kind, want := range want {
		got, ok := byKind[kind]
		if !ok {
			t.Fatalf("missing indicator %s (all=%+v)", kind, summary.Indicators)
		}
		if got.Count != want.count {
			t.Fatalf("%s count = %d, want %d (%+v)", kind, got.Count, want.count, got)
		}
		if len(got.TopNames) == 0 || len(got.TopFiles) != 1 ||
			got.TopFiles[0].Name != "entry/src/main/ets/Test.ets" ||
			got.TopFiles[0].Count != want.count {
			t.Fatalf("%s top files/names = %+v", kind, got)
		}
		topNames := map[string]bool{}
		for _, n := range got.TopNames {
			topNames[n.Name] = true
		}
		if !topNames[want.name] {
			t.Fatalf("%s missing top name %q in %+v", kind, want.name, got.TopNames)
		}
		if kind == AuditIndicatorNativeExport {
			if len(got.TopMethods) != 0 {
				t.Fatalf("module-level export indicator unexpectedly has methods: %+v", got)
			}
			continue
		}
		methodTotal := 0
		for _, m := range got.TopMethods {
			if m.File != "entry/src/main/ets/Test.ets" || m.Method == "" {
				t.Fatalf("%s top methods = %+v", kind, got.TopMethods)
			}
			methodTotal += m.Count
		}
		if len(got.TopMethods) == 0 || methodTotal != want.count {
			t.Fatalf("%s top methods = %+v, want method total %d", kind, got.TopMethods, want.count)
		}
	}
	if len(summary.Indicators) != len(want) {
		t.Fatalf("indicators = %+v", summary.Indicators)
	}
}

func TestAuditIndicatorsBoundsAndDeterminism(t *testing.T) {
	fileA := newAuditSession("entry/src/main/ets/A.ets", nil)
	for i := range maxAuditSummaryNames + 5 {
		name := fmt.Sprintf("call%02d", i)
		for range i + 1 {
			fileA.summary.recordIndicator("m"+fmt.Sprintf("%02d", i%15), AuditIndicatorDynamicCode, name)
		}
	}
	fileB := newAuditSession("entry/src/main/ets/B.ets", nil)
	for range 20 {
		fileB.summary.recordIndicator("other", AuditIndicatorDynamicCode, "call00")
	}
	_, countsA := fileA.result()
	_, countsB := fileB.result()

	build := func(order ...string) *AuditSummary {
		b := newAuditSummaryBuilder()
		for _, f := range order {
			switch f {
			case "A":
				b.addFile("entry/src/main/ets/A.ets", 1, 1, countsA, fileA.summarySnapshot())
			case "B":
				b.addFile("entry/src/main/ets/B.ets", 1, 1, countsB, fileB.summarySnapshot())
			}
		}
		return b.build()
	}
	summary := build("A", "B")
	if summary == nil || len(summary.Indicators) != 1 {
		t.Fatalf("summary = %+v", summary)
	}
	ind := summary.Indicators[0]
	wantTotal := (maxAuditSummaryNames+5)*(maxAuditSummaryNames+6)/2 + 20
	if ind.Kind != AuditIndicatorDynamicCode || ind.Count != wantTotal {
		t.Fatalf("indicator = %+v, want total %d", ind, wantTotal)
	}
	if len(ind.TopNames) != maxAuditSummaryNames || len(ind.TopFiles) != 2 ||
		len(ind.TopMethods) != maxAuditSummaryKindMethods {
		t.Fatalf("bounds not applied: %+v", ind)
	}
	if ind.TopNames[0].Name != "call00" || ind.TopNames[0].Count != 21 {
		t.Fatalf("top names = %+v", ind.TopNames)
	}
	if other := build("B", "A"); !reflect.DeepEqual(summary, other) {
		t.Fatalf("indicator summary depends on file order:\n%+v\n%+v", summary, other)
	}
}

func TestAuditFileIndexCompleteSortedAndBounded(t *testing.T) {
	fileA := newAuditSession("entry/src/main/ets/A.ets", nil)
	fileA.add("probe", AuditFreeIdentifier, `unresolved identifier "x"`)
	fileA.addResidual("probe", AuditResidualTempName, "$t0")
	_, countsA := fileA.result()

	fileB := newAuditSession("entry/src/main/ets/B.ets", nil)
	fileB.addResidual("build", AuditResidualElidedCatch, "any")
	_, countsB := fileB.result()

	fileC := newAuditSession("entry/src/main/ets/C.ets", nil)
	_, countsC := fileC.result()

	builder := newAuditSummaryBuilder()
	// Files are deliberately added out of order.
	builder.addFile("entry/src/main/ets/C.ets", 2, 2, countsC, fileC.summarySnapshot())
	builder.addFile("entry/src/main/ets/A.ets", 5, 3, countsA, fileA.summarySnapshot())
	builder.addFile("entry/src/main/ets/B.ets", 4, 2, countsB, fileB.summarySnapshot())
	builder.addFile("entry/src/main/ets/D.ets", 1, 1, AuditWarningCounts{}, nil)
	summary := builder.build()
	if summary == nil {
		t.Fatal("missing summary")
	}
	if len(summary.TopFiles) != 1 || summary.TopFiles[0].File != "entry/src/main/ets/A.ets" {
		t.Fatalf("top files = %+v", summary.TopFiles)
	}
	if len(summary.FileIndex) != 2 {
		t.Fatalf("file index = %+v", summary.FileIndex)
	}
	wantIndex := []AuditFileIndexEntry{
		{File: "entry/src/main/ets/A.ets", Warnings: 1, FallbackMethods: 2, Residuals: 1},
		{File: "entry/src/main/ets/B.ets", Warnings: 0, FallbackMethods: 2, Residuals: 1},
	}
	for i, want := range wantIndex {
		got := summary.FileIndex[i]
		if got.File != want.File || got.Warnings != want.Warnings ||
			got.FallbackMethods != want.FallbackMethods || got.Residuals != want.Residuals {
			t.Fatalf("file index[%d] = %+v, want %+v", i, got, want)
		}
	}
	if summary.FileIndex[0].Counts == nil || summary.FileIndex[0].Counts.FreeIdentifier != 1 ||
		summary.FileIndex[1].Counts != nil {
		t.Fatalf("file index counts = %+v", summary.FileIndex)
	}
	// C has no warnings, fallback or residuals and must not appear.
	for _, entry := range summary.FileIndex {
		if entry.File == "entry/src/main/ets/C.ets" || entry.File == "entry/src/main/ets/D.ets" {
			t.Fatalf("clean file in index: %+v", entry)
		}
	}
	if summary.Total != 1 || summary.Residuals == nil || summary.Residuals.Total != 2 {
		t.Fatalf("summary totals = %+v", summary)
	}

	// A fallback-only file still yields a summary and index entry.
	fallbackOnly := newAuditSummaryBuilder()
	fallbackOnly.addFile("entry/src/main/ets/B.ets", 4, 2, countsC, fileC.summarySnapshot())
	fallbackSummary := fallbackOnly.build()
	if fallbackSummary == nil || len(fallbackSummary.FileIndex) != 1 ||
		fallbackSummary.FileIndex[0].FallbackMethods != 2 {
		t.Fatalf("fallback-only summary = %+v", fallbackSummary)
	}
}

func TestAuditArkuiBackingFactories(t *testing.T) {
	stmts := []Stmt{
		&Assign{
			Target: &Prop{Obj: varExpr("this"), Name: "__state"},
			Value:  &New{Callee: varExpr("ObservedPropertySimplePU")},
		},
		&Assign{
			Target: &Prop{Obj: varExpr("this"), Name: "__title"},
			Value:  &New{Callee: varExpr("SynchedPropertyObjectOneWayPU")},
		},
		&Assign{
			Target: &Prop{Obj: varExpr("this"), Name: "__consume"},
			Value: &Call{Callee: &Prop{Obj: varExpr("this"), Name: "initializeConsume"},
				Args: []Expr{stringExpr("consume")}},
		},
		&Assign{
			Target: &Prop{Obj: varExpr("this"), Name: "__localLink"},
			Value: &Call{Callee: &Prop{Obj: varExpr("this"), Name: "createLocalStorageLink"},
				Args: []Expr{stringExpr("key")}},
		},
		&Assign{
			Target: &Prop{Obj: varExpr("this"), Name: "__class_brand_9f3a7b"},
			Value:  boolExpr(true),
		},
		&Assign{
			Target: &Prop{Obj: varExpr("this"), Name: "__custom"},
			Value:  &New{Callee: varExpr("CustomThing")},
		},
	}
	backings := map[string]bool{}
	collectCompilerBackingAssignments(stmts, backings)
	if !backings["__state"] || !backings["__title"] || !backings["__consume"] ||
		!backings["__localLink"] || !backings["__class_brand_9f3a7b"] || backings["__custom"] {
		t.Fatalf("backings = %+v", backings)
	}
	m := &abc.Method{Name: "probe"}
	s := newAuditSession("entry/src/main/ets/Test.ets", &auditScope{
		names:        map[string]bool{},
		classContext: true,
		classFields:  map[string]bool{},
		classMethods: map[*abc.Method]bool{m: true},
	})
	s.classBackings = backings
	s.auditMethod(m, auditMethodInput{stmts: []Stmt{
		&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__state"}},
		&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__title"}},
		&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__custom"}},
		&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__missing"}},
	}})
	_, counts := s.result()
	if counts.UndeclaredBackingMember != 2 {
		t.Fatalf("counts = %+v", counts)
	}
}

func TestAuditWarningDetailNeverEmpty(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	s.add("probe", AuditFreeIdentifier, "   ")
	warnings, counts := s.result()
	if counts.FreeIdentifier != 1 || len(warnings) != 1 {
		t.Fatalf("counts=%+v warnings=%+v", counts, warnings)
	}
	if strings.TrimSpace(warnings[0].Detail) == "" {
		t.Fatalf("empty detail: %+v", warnings[0])
	}
	builder := newAuditSummaryBuilder()
	builder.addFile("entry/src/main/ets/Test.ets", 1, 1, counts, s.summarySnapshot())
	summary := builder.build()
	if summary == nil || len(summary.Kinds) != 1 || len(summary.Kinds[0].TopNames) != 1 ||
		summary.Kinds[0].TopNames[0].Name == "" {
		t.Fatalf("summary lost name evidence: %+v", summary)
	}
}

func TestAuditIndicatorSitesLinesAcrossRenderedAndMethodScans(t *testing.T) {
	scopeA := &auditScope{
		names:       map[string]bool{"fs": true, "napi": true},
		moduleSinks: map[string]string{"fs": auditSinkFile},
		nativeDirect: map[string]string{
			"napi": "libfoo.so:doThing",
		},
		nativeImports: []NativeImport{{
			Local:   "napi",
			Import:  "doThing",
			Request: "libfoo.so",
			Used:    []string{"doThing"},
		}},
	}
	sessionA := newAuditSession("entry/src/main/ets/A.ets", scopeA)
	sessionA.auditRenderedTextAt("build", strings.Join([]string{
		`  build() {`,
		`    fs.openSync("a");`,
		`    // fs.closeSync("not a call")`,
		`    const s = "fs.unlinkSync()";`,
		"    const t = `tmp",
		`fs.unlinkSync();` + "`;",
		`    /* fs.rmdirSync();`,
		`       fs.mkdirSync(); */`,
		`    eval("x");`,
		`    napi();`,
		`  }`,
	}, "\n"), 20)

	scopeB := &auditScope{
		names:       map[string]bool{"fs": true},
		moduleSinks: map[string]string{"fs": auditSinkFile},
	}
	methodB := &abc.Method{
		Name:      "probe",
		DebugInfo: &abc.DebugInfo{SourceFile: "probe.ts", LineStart: 3},
	}
	sessionB := newAuditSession("entry/src/main/ets/B.ets", scopeB)
	sessionB.auditMethod(methodB, auditMethodInput{
		stmts: []Stmt{
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("fs"), Name: "writeSync"}}},
			&ExprStmt{Value: &Call{Callee: varExpr("eval")}},
		},
		argBinds: []string{"a0"},
		locals:   []string{"$t0"},
		line:     10,
	})

	_, countsA := sessionA.result()
	_, countsB := sessionB.result()
	builder := newAuditSummaryBuilder()
	// Files are added out of order to verify global file ordering.
	builder.addFile("entry/src/main/ets/B.ets", 1, 1, countsB, sessionB.summarySnapshot())
	builder.addFile("entry/src/main/ets/A.ets", 1, 1, countsA, sessionA.summarySnapshot())
	summary := builder.build()
	if summary == nil {
		t.Fatal("missing summary")
	}
	byKind := map[string]AuditIndicatorSummary{}
	for _, ind := range summary.Indicators {
		byKind[ind.Kind] = ind
	}
	wantSites := map[string][]AuditIndicatorSite{
		AuditIndicatorNativeExport: {
			{File: "entry/src/main/ets/A.ets", Name: "libfoo.so:doThing"},
		},
		AuditIndicatorNativeCall: {
			{File: "entry/src/main/ets/A.ets", Method: "build", Line: 29, Name: "libfoo.so:doThing"},
		},
		AuditIndicatorFileSink: {
			{File: "entry/src/main/ets/A.ets", Method: "build", Line: 21, Name: "openSync"},
			{File: "entry/src/main/ets/B.ets", Method: "probe", Line: 13, Name: "writeSync"},
		},
		AuditIndicatorDynamicCode: {
			{File: "entry/src/main/ets/A.ets", Method: "build", Line: 28, Name: "eval"},
			{File: "entry/src/main/ets/B.ets", Method: "probe", Line: 14, Name: "eval"},
		},
	}
	for kind, want := range wantSites {
		ind, ok := byKind[kind]
		if !ok {
			t.Fatalf("missing indicator %s (all=%+v)", kind, summary.Indicators)
		}
		if !reflect.DeepEqual(ind.Sites, want) {
			t.Fatalf("%s sites = %+v, want %+v", kind, ind.Sites, want)
		}
	}
	if got := byKind[AuditIndicatorDynamicCode].Count; got != 2 {
		t.Fatalf("dynamic_code count = %d, want 2", got)
	}
}

func TestAuditIndicatorSitesSortingBoundsAndDeterminism(t *testing.T) {
	fileA := newAuditSession("entry/src/main/ets/A.ets", nil)
	// Deliberately insert sites out of sorted order.
	fileA.summary.recordIndicatorAt("m2", 5, AuditIndicatorDynamicCode, "eval")
	fileA.summary.recordIndicatorAt("m1", 5, AuditIndicatorDynamicCode, "Function")
	fileA.summary.recordIndicatorAt("m1", 5, AuditIndicatorDynamicCode, "eval")
	fileA.summary.recordIndicatorAt("m0", 2, AuditIndicatorDynamicCode, "eval")

	fileB := newAuditSession("entry/src/main/ets/B.ets", nil)
	fileB.summary.recordIndicatorAt("other", 3, AuditIndicatorDynamicCode, "Function")
	fileB.summary.recordIndicatorAt("other", 1, AuditIndicatorDynamicCode, "eval")

	_, countsA := fileA.result()
	_, countsB := fileB.result()
	build := func(order ...string) *AuditSummary {
		b := newAuditSummaryBuilder()
		for _, f := range order {
			switch f {
			case "A":
				b.addFile("entry/src/main/ets/A.ets", 1, 1, countsA, fileA.summarySnapshot())
			case "B":
				b.addFile("entry/src/main/ets/B.ets", 1, 1, countsB, fileB.summarySnapshot())
			}
		}
		return b.build()
	}
	summary := build("B", "A")
	if summary == nil || len(summary.Indicators) != 1 {
		t.Fatalf("summary = %+v", summary)
	}
	want := []AuditIndicatorSite{
		{File: "entry/src/main/ets/A.ets", Method: "m0", Line: 2, Name: "eval"},
		{File: "entry/src/main/ets/A.ets", Method: "m1", Line: 5, Name: "Function"},
		{File: "entry/src/main/ets/A.ets", Method: "m1", Line: 5, Name: "eval"},
		{File: "entry/src/main/ets/A.ets", Method: "m2", Line: 5, Name: "eval"},
		{File: "entry/src/main/ets/B.ets", Method: "other", Line: 1, Name: "eval"},
		{File: "entry/src/main/ets/B.ets", Method: "other", Line: 3, Name: "Function"},
	}
	ind := summary.Indicators[0]
	if !reflect.DeepEqual(ind.Sites, want) {
		t.Fatalf("sites = %+v, want %+v", ind.Sites, want)
	}
	if other := build("A", "B"); !reflect.DeepEqual(summary, other) {
		t.Fatalf("indicator sites depend on file order:\n%+v\n%+v", summary, other)
	}

	boundedA := newAuditSession("entry/src/main/ets/A.ets", nil)
	for i := range maxAuditSummarySites + 7 {
		boundedA.summary.recordIndicatorAt("m", maxAuditSummarySites+7-i, AuditIndicatorDynamicCode, "call")
	}
	boundedB := newAuditSession("entry/src/main/ets/B.ets", nil)
	for i := range 5 {
		boundedB.summary.recordIndicatorAt("m", i+1, AuditIndicatorDynamicCode, "later")
	}
	_, boundedCountsA := boundedA.result()
	_, boundedCountsB := boundedB.result()
	boundedBuilder := newAuditSummaryBuilder()
	boundedBuilder.addFile("entry/src/main/ets/B.ets", 1, 1, boundedCountsB, boundedB.summarySnapshot())
	boundedBuilder.addFile("entry/src/main/ets/A.ets", 1, 1, boundedCountsA, boundedA.summarySnapshot())
	bounded := boundedBuilder.build()
	if bounded == nil || len(bounded.Indicators) != 1 {
		t.Fatalf("bounded summary = %+v", bounded)
	}
	boundedInd := bounded.Indicators[0]
	if boundedInd.Count != maxAuditSummarySites+12 {
		t.Fatalf("bounded count = %d, want %d", boundedInd.Count, maxAuditSummarySites+12)
	}
	if len(boundedInd.Sites) != maxAuditSummarySites {
		t.Fatalf("sites len = %d, want %d", len(boundedInd.Sites), maxAuditSummarySites)
	}
	for i, site := range boundedInd.Sites {
		if site.File != "entry/src/main/ets/A.ets" || site.Line != i+1 || site.Name != "call" {
			t.Fatalf("bounded site[%d] = %+v", i, site)
		}
	}
}

func TestOffsetAuditSummaryIndicatorLines(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	s.summary.recordIndicatorAt("probe", 3, AuditIndicatorDynamicCode, "eval")
	s.summary.recordIndicator("", AuditIndicatorNativeExport, "libfoo.so:doThing")
	snap := s.summarySnapshot()
	offsetAuditSummaryIndicatorLines(snap, 7)
	builder := newAuditSummaryBuilder()
	builder.addFile("entry/src/main/ets/Test.ets", 1, 1, AuditWarningCounts{}, snap)
	summary := builder.build()
	if summary == nil || len(summary.Indicators) != 2 {
		t.Fatalf("summary = %+v", summary)
	}
	byKind := map[string]AuditIndicatorSummary{}
	for _, ind := range summary.Indicators {
		byKind[ind.Kind] = ind
	}
	wantDynamic := []AuditIndicatorSite{
		{File: "entry/src/main/ets/Test.ets", Method: "probe", Line: 10, Name: "eval"},
	}
	if got := byKind[AuditIndicatorDynamicCode].Sites; !reflect.DeepEqual(got, wantDynamic) {
		t.Fatalf("dynamic sites = %+v, want %+v", got, wantDynamic)
	}
	wantExport := []AuditIndicatorSite{
		{File: "entry/src/main/ets/Test.ets", Name: "libfoo.so:doThing"},
	}
	if got := byKind[AuditIndicatorNativeExport].Sites; !reflect.DeepEqual(got, wantExport) {
		t.Fatalf("export sites = %+v, want %+v", got, wantExport)
	}
}

func TestAuditIndicatorSiteLinesMatchFinalOutput(t *testing.T) {
	data, err := os.ReadFile("../../testdata/opcodes_value.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	files, stats, _ := BuildProjectWithWorkers(f, "opcodes_value.abc", "entry", 1)
	if stats.AuditSummary == nil {
		t.Fatal("missing audit summary")
	}
	linesByFile := map[string][]string{}
	for _, sf := range files {
		linesByFile[sf.Path] = strings.Split(string(sf.Content), "\n")
	}
	var dyn *AuditIndicatorSummary
	for i := range stats.AuditSummary.Indicators {
		if stats.AuditSummary.Indicators[i].Kind == AuditIndicatorDynamicImport {
			dyn = &stats.AuditSummary.Indicators[i]
		}
	}
	if dyn == nil || len(dyn.Sites) == 0 {
		t.Fatalf("fixture produced no dynamic_import sites: %+v", stats.AuditSummary.Indicators)
	}
	for _, site := range dyn.Sites {
		lines := linesByFile[site.File]
		if site.Line <= 0 || site.Line > len(lines) {
			t.Fatalf("site %+v line outside %s (%d lines)", site, site.File, len(lines))
		}
		if !strings.Contains(lines[site.Line-1], "import(") {
			t.Fatalf("site %+v line = %q, want import call", site, lines[site.Line-1])
		}
	}
}
