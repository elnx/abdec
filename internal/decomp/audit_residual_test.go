package decomp

import (
	"reflect"
	"strconv"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestAuditResidualSummarySeparateFromWarnings(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	text := "  build() {\n" +
		"    let $capture_x: any;\n" +
		"    let $t0 = foo($moduleLex_1);\n" +
		"    $t0 = Math.max(1, 2);\n" +
		"    goto $L4;\n" +
		"    $L4:\n" +
		"    initialRender();\n" +
		"    observeComponentCreation2(cb, { elmtId: 1 });\n" +
		"    // catch (any) elided: protected range emitted no statements\n" +
		"    const fake = \"$capture_fake goto $L9 $t99\";\n" +
		"  }\n"
	s.auditRenderedTextAt("build", text, 1)
	warnings, counts := s.result()
	if counts.Total() != 0 || len(warnings) != 0 {
		t.Fatalf("residuals leaked into warnings: counts=%+v warnings=%+v", counts, warnings)
	}
	builder := newAuditSummaryBuilder()
	builder.addFile("entry/src/main/ets/Test.ets", 3, 2, counts, s.summarySnapshot())
	summary := builder.build()
	if summary == nil || summary.Total != 0 {
		t.Fatalf("summary = %+v", summary)
	}
	res := summary.Residuals
	if res == nil || res.Total != 8 {
		t.Fatalf("residual summary = %+v", res)
	}
	want := map[string]int{
		AuditResidualElidedCatch:      1,
		AuditResidualInitialRender:    1,
		AuditResidualObserveComponent: 1,
		AuditResidualCaptureCell:      1,
		AuditResidualModuleLexCell:    1,
		AuditResidualGotoLabel:        1,
		AuditResidualTempName:         2,
	}
	if len(res.Kinds) != len(auditResidualKinds) {
		t.Fatalf("residual kinds = %+v", res.Kinds)
	}
	for _, kind := range res.Kinds {
		if want[kind.Kind] != kind.Count {
			t.Fatalf("residual %s = %d, want %d", kind.Kind, kind.Count, want[kind.Kind])
		}
	}
	if len(res.TopFiles) != 1 || res.TopFiles[0].Name != "entry/src/main/ets/Test.ets" ||
		res.TopFiles[0].Count != 8 {
		t.Fatalf("residual top files = %+v", res.TopFiles)
	}
	if len(res.TopMethods) != 1 || res.TopMethods[0].Method != "build" ||
		res.TopMethods[0].Count != 8 {
		t.Fatalf("residual top methods = %+v", res.TopMethods)
	}
	if got := res.Summary(); !strings.Contains(got, "temp_name=2") ||
		!strings.Contains(got, "elided_catch=1") {
		t.Fatalf("residual summary string = %q", got)
	}
}

func TestAuditResidualQuotasAndTopOffenders(t *testing.T) {
	fileA := newAuditSession("entry/src/main/ets/A.ets", nil)
	for i := range 20 {
		name := "$t" + strconv.Itoa(i)
		count := i + 1
		for range count {
			fileA.addResidual("method", AuditResidualTempName, name)
		}
	}
	for i := range 30 {
		fileA.addResidual("m"+strconv.Itoa(i), AuditResidualGotoLabel, "$L"+strconv.Itoa(i))
	}
	fileB := newAuditSession("entry/src/main/ets/B.ets", nil)
	for range 9 {
		fileB.addResidual("other", AuditResidualTempName, "$t0")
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
	if summary == nil || summary.Total != 0 || summary.Residuals == nil {
		t.Fatalf("summary = %+v", summary)
	}
	res := summary.Residuals
	if res.Total != 20*21/2+30+9 {
		t.Fatalf("residual total = %d", res.Total)
	}
	var temp, gotoKind *AuditResidualKindSummary
	for i := range res.Kinds {
		switch res.Kinds[i].Kind {
		case AuditResidualTempName:
			temp = &res.Kinds[i]
		case AuditResidualGotoLabel:
			gotoKind = &res.Kinds[i]
		}
	}
	if temp == nil || temp.Count != 20*21/2+9 {
		t.Fatalf("temp kind = %+v", temp)
	}
	if len(temp.TopNames) != maxAuditSummaryNames || temp.TopNames[0].Name != "$t19" ||
		temp.TopNames[0].Count != 20 || temp.TopNames[11].Name != "$t9" ||
		temp.TopNames[11].Count != 10 {
		t.Fatalf("temp top names = %+v", temp.TopNames)
	}
	if len(temp.TopMethods) != 2 || temp.TopMethods[0].Method != "method" ||
		temp.TopMethods[0].Count != 210 || temp.TopMethods[1].Method != "other" ||
		temp.TopMethods[1].Count != 9 {
		t.Fatalf("temp top methods = %+v", temp.TopMethods)
	}
	if gotoKind == nil || gotoKind.Count != 30 {
		t.Fatalf("goto kind = %+v", gotoKind)
	}
	if len(gotoKind.TopNames) != maxAuditSummaryNames || gotoKind.TopNames[0].Name != "$L0" ||
		gotoKind.TopNames[0].Count != 1 {
		t.Fatalf("goto top names = %+v", gotoKind.TopNames)
	}
	if len(res.TopFiles) != 2 || res.TopFiles[0].Name != "entry/src/main/ets/A.ets" ||
		res.TopFiles[0].Count != 240 || res.TopFiles[1].Count != 9 {
		t.Fatalf("residual top files = %+v", res.TopFiles)
	}
	if len(res.TopMethods) != maxAuditSummaryKindMethods {
		t.Fatalf("residual top methods = %+v", res.TopMethods)
	}
	if other := build("B", "A"); !reflect.DeepEqual(summary, other) {
		t.Fatalf("residual summary depends on file order:\n%+v\n%+v", summary, other)
	}
}

func TestAuditMethodResidualsFromStatements(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	s.auditMethod(&abc.Method{Name: "probe"}, auditMethodInput{
		stmts: []Stmt{
			&Goto{Name: "$L1"},
			&Label{Name: "$L1"},
			&Comment{Text: "catch (any) elided: protected range emitted no statements"},
			&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("initialRender")}},
			&ExprStmt{Value: &Call{Callee: varExpr("observeComponentCreation2")}},
			&Let{Name: "$capture_a", Decl: true, Value: intExpr(1)},
		},
		line: 1,
	})
	_, counts := s.result()
	builder := newAuditSummaryBuilder()
	builder.addFile("entry/src/main/ets/Test.ets", 1, 0, counts, s.summarySnapshot())
	summary := builder.build()
	if summary == nil || summary.Total != counts.Total() || summary.Residuals == nil {
		t.Fatalf("summary=%+v counts=%+v", summary, counts)
	}
	got := map[string]int{}
	for _, kind := range summary.Residuals.Kinds {
		got[kind.Kind] = kind.Count
	}
	want := map[string]int{
		AuditResidualElidedCatch:      1,
		AuditResidualGotoLabel:        1,
		AuditResidualTempName:         1,
		AuditResidualInitialRender:    1,
		AuditResidualObserveComponent: 1,
		AuditResidualCaptureCell:      1,
	}
	for kind, count := range want {
		if got[kind] != count {
			t.Fatalf("residual %s = %d, want %d (all=%+v)", kind, got[kind], count, got)
		}
	}
}

func TestAuditUndeclaredBackingMemberWarning(t *testing.T) {
	m := &abc.Method{Name: "probe"}
	scope := &auditScope{
		names:        map[string]bool{},
		classContext: true,
		classFields:  map[string]bool{"__known": true, "field": true, "__field": true},
		classMethods: map[*abc.Method]bool{m: true},
	}
	s := newAuditSession("entry/src/main/ets/Test.ets", scope)
	s.auditMethod(m, auditMethodInput{
		stmts: []Stmt{
			&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__missing"}},
			&Assign{Target: &Prop{Obj: varExpr("this"), Name: "__missing"}, Value: intExpr(1)},
			&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__missing2"}},
			&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__known"}},
			&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__field"}},
			&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__proto__"}},
			&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "normal"}},
		},
	})
	warnings, counts := s.result()
	if counts.UndeclaredBackingMember != 2 || counts.Total() != 2 || len(warnings) != 2 {
		t.Fatalf("counts=%+v warnings=%+v", counts, warnings)
	}
	for _, w := range warnings {
		if w.Kind != AuditUndeclaredBackingMember ||
			(!strings.Contains(w.Detail, "this.__missing") && !strings.Contains(w.Detail, "this.__missing2")) {
			t.Fatalf("unexpected warning: %+v", w)
		}
	}
	builder := newAuditSummaryBuilder()
	builder.addFile("entry/src/main/ets/Test.ets", 1, 1, counts, s.summarySnapshot())
	summary := builder.build()
	if summary == nil || summary.Total != 2 {
		t.Fatalf("summary = %+v", summary)
	}
	var kind *AuditKindSummary
	for i := range summary.Kinds {
		if summary.Kinds[i].Kind == AuditUndeclaredBackingMember {
			kind = &summary.Kinds[i]
		}
	}
	if kind == nil || kind.Count != 2 || len(kind.TopNames) != 2 ||
		kind.TopNames[0].Name != "this.__missing" {
		t.Fatalf("backing kind = %+v", kind)
	}

	t.Run("no class context stays silent", func(t *testing.T) {
		m2 := &abc.Method{Name: "top"}
		s2 := newAuditSession("entry/src/main/ets/Top.ets", &auditScope{names: map[string]bool{}})
		s2.auditMethod(m2, auditMethodInput{stmts: []Stmt{
			&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__missing"}},
		}})
		_, c2 := s2.result()
		if c2.UndeclaredBackingMember != 0 {
			t.Fatalf("warning without class context: %+v", c2)
		}
	})
	t.Run("method outside class record stays silent", func(t *testing.T) {
		m3 := &abc.Method{Name: "top"}
		s3 := newAuditSession("entry/src/main/ets/Top.ets", &auditScope{
			names:        map[string]bool{},
			classContext: true,
			classFields:  map[string]bool{},
			classMethods: map[*abc.Method]bool{},
		})
		s3.auditMethod(m3, auditMethodInput{stmts: []Stmt{
			&ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: "__missing"}},
		}})
		_, c3 := s3.result()
		if c3.UndeclaredBackingMember != 0 {
			t.Fatalf("warning outside class method: %+v", c3)
		}
	})
}
