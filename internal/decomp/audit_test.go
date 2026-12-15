package decomp

import (
	"os"
	"reflect"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func auditTestMethod(name string) *abc.Method {
	return &abc.Method{Name: name}
}

func renderAuditTest(t *testing.T, m *abc.Method, res *Result, scope *auditScope) (AuditWarningCounts, []AuditWarning, string) {
	t.Helper()
	cache := newMethodCache()
	cache.audit = newAuditSession("entry/src/main/ets/Test.ets", scope)
	cache.m[m] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	warnings, counts := cache.audit.result()
	return counts, warnings, b.String()
}

func TestAuditCaptureValidation(t *testing.T) {
	cases := []struct {
		name      string
		res       *Result
		wantKind  string
		wantCount int
	}{
		{
			name: "uninitialized capture declaration with property read",
			res: &Result{
				Decls: []string{"$capture_a2"},
				Stmts: []Stmt{&Assign{
					Target: &Prop{Obj: varExpr("$capture_a2"), Name: "status"},
					Value:  intExpr(1),
				}},
			},
			wantKind:  AuditUninitializedCapture,
			wantCount: 1,
		},
		{
			name: "unbound capture",
			res: &Result{
				Stmts: []Stmt{&Return{Value: varExpr("$capture_missing")}},
			},
			wantKind:  AuditUnboundCapture,
			wantCount: 1,
		},
		{
			name: "uninitialized lex",
			res: &Result{
				Decls: []string{"$lex0_0"},
				Stmts: []Stmt{&Return{Value: varExpr("$lex0_0")}},
			},
			wantKind:  AuditUninitializedCapture,
			wantCount: 1,
		},
		{
			name: "capture assigned before read",
			res: &Result{
				Decls: []string{"$capture_a2"},
				Stmts: []Stmt{
					&Assign{Target: varExpr("$capture_a2"), Value: intExpr(1)},
					&Return{Value: varExpr("$capture_a2")},
				},
			},
		},
		{
			name: "capture let initialized",
			res: &Result{
				Stmts: []Stmt{
					&Let{Name: "$capture_a2", Decl: true, Value: intExpr(1)},
					&Return{Value: varExpr("$capture_a2")},
				},
			},
		},
		{
			name: "lex assigned before read",
			res: &Result{
				Decls: []string{"$lex0_0"},
				Stmts: []Stmt{
					&Assign{Target: varExpr("$lex0_0"), Value: intExpr(2)},
					&Return{Value: &Bin{Op: "+", L: varExpr("$lex0_0"), R: intExpr(1)}},
				},
			},
		},
		{
			name: "conditional assignment is not definite",
			res: &Result{
				Decls: []string{"$capture_x"},
				Stmts: []Stmt{
					&If{
						Cond: &Prop{Obj: varExpr("this"), Name: "flag"},
						Then: []Stmt{&Assign{Target: varExpr("$capture_x"), Value: intExpr(1)}},
					},
					&Return{Value: varExpr("$capture_x")},
				},
			},
			wantKind:  AuditUninitializedCapture,
			wantCount: 1,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), tc.res, nil)
			got := map[string]int{
				AuditUnboundCapture:       counts.UnboundCapture,
				AuditUninitializedCapture: counts.UninitializedCapture,
			}
			if tc.wantKind == "" {
				if got[AuditUnboundCapture] != 0 || got[AuditUninitializedCapture] != 0 {
					t.Fatalf("unexpected capture warnings: %+v (%+v)", counts, warnings)
				}
				return
			}
			if got[tc.wantKind] != tc.wantCount {
				t.Fatalf("counts = %+v, want %s=%d; warnings=%+v", counts, tc.wantKind, tc.wantCount, warnings)
			}
			if len(warnings) != 1 || warnings[0].Kind != tc.wantKind || warnings[0].Method != "probe" ||
				warnings[0].File != "entry/src/main/ets/Test.ets" {
				t.Fatalf("unexpected warnings: %+v", warnings)
			}
			if !strings.Contains(warnings[0].Detail, "$capture_") && !strings.Contains(warnings[0].Detail, "$lex") {
				t.Fatalf("detail lacks capture name: %+v", warnings[0])
			}
		})
	}
}

func TestAuditLabelsAndControlFlowMarkers(t *testing.T) {
	res := &Result{Stmts: []Stmt{
		&Goto{Name: "$L9"},
		&Label{Name: "$L1", Note: "unstructured entry"},
		&Goto{Name: "$L1"},
		&Comment{Text: "unstructured jump to block 3"},
		&Comment{Text: "unsupported mov at 0x1"},
		&Comment{Text: "unknown opcode 0xff"},
	}}
	counts, warnings, _ := renderAuditTest(t, auditTestMethod("flow"), res, nil)
	if counts.UnresolvedLabel != 1 || counts.UnstructuredControlFlow != 2 ||
		counts.UnsupportedOpcode != 1 || counts.UnknownOpcode != 1 {
		t.Fatalf("unexpected counts: %+v", counts)
	}
	var details []string
	for _, w := range warnings {
		details = append(details, w.Kind+":"+w.Detail)
	}
	joined := strings.Join(details, "\n")
	for _, want := range []string{"unresolved_label:goto $L9 has no matching label", "unstructured jump to block 3", "unsupported mov at 0x1", "unknown opcode 0xff"} {
		if !strings.Contains(joined, want) {
			t.Fatalf("missing %q in warnings:\n%s", want, joined)
		}
	}
}

func TestAuditFreeIdentifiersAndGlobals(t *testing.T) {
	t.Run("unresolved local identifier", func(t *testing.T) {
		res := &Result{Stmts: []Stmt{&Return{Value: varExpr("missingLocal")}}}
		counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, nil)
		if counts.FreeIdentifier != 1 || len(warnings) != 1 || warnings[0].Kind != AuditFreeIdentifier {
			t.Fatalf("counts=%+v warnings=%+v", counts, warnings)
		}
		if !strings.Contains(warnings[0].Detail, "missingLocal") {
			t.Fatalf("detail = %q", warnings[0].Detail)
		}
	})

	t.Run("globals and type-only identifiers are ignored", func(t *testing.T) {
		res := &Result{
			Decls: []string{"x"},
			Stmts: []Stmt{
				&Let{Name: "x", Decl: true, Value: intExpr(1)},
				&Let{Name: "y", Decl: true, Type: "SomeType", Value: &Cast{X: varExpr("x"), Type: "OtherType"}},
				&ExprStmt{Value: &Call{
					Callee: &Prop{Obj: varExpr("Math"), Name: "max"},
					Args:   []Expr{varExpr("x"), &New{Callee: varExpr("Date"), Args: []Expr{varExpr("x")}}},
				}},
				&ExprStmt{Value: &Call{
					Callee: &Prop{Obj: varExpr("JSON"), Name: "stringify"},
					Args:   []Expr{&Prop{Obj: varExpr("Column"), Name: "id"}},
				}},
				&ExprStmt{Value: &Call{
					Callee: &Prop{Obj: varExpr("FontWeight"), Name: "Bold"},
				}},
				&ExprStmt{Value: &New{Callee: varExpr("Text"), Args: []Expr{&Prop{Obj: varExpr("Color"), Name: "Red"}}}},
				&Return{Value: varExpr("y")},
			},
		}
		counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, nil)
		if counts.FreeIdentifier != 0 {
			t.Fatalf("unexpected free identifier warnings: %+v", warnings)
		}
	})

	t.Run("file scope bindings are accepted", func(t *testing.T) {
		scope := &auditScope{names: map[string]bool{
			"importedFn": true, "DOMAIN": true, "EntryAbility": true,
		}}
		res := &Result{Stmts: []Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("importedFn"), Args: []Expr{varExpr("DOMAIN")}}},
			&Return{Value: &New{Callee: varExpr("EntryAbility")}},
		}}
		counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, scope)
		if counts.FreeIdentifier != 0 {
			t.Fatalf("unexpected free identifier warnings: %+v", warnings)
		}
	})

	t.Run("unresolved internal name", func(t *testing.T) {
		res := &Result{Stmts: []Stmt{&Return{Value: varExpr("$t0")}}}
		counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, nil)
		if counts.FreeIdentifier != 1 || !strings.Contains(warnings[0].Detail, "$t0") {
			t.Fatalf("counts=%+v warnings=%+v", counts, warnings)
		}
	})
}

func TestAuditSuspiciousConditions(t *testing.T) {
	cases := []struct {
		name       string
		stmts      []Stmt
		wantCount  int
		wantDetail string
	}{
		{
			name: "constant comparison 0 <= 0",
			stmts: []Stmt{&If{
				Cond: &Bin{Op: "<=", L: intExpr(0), R: intExpr(0)},
				Then: []Stmt{&Return{Value: intExpr(1)}},
			}},
			wantCount:  1,
			wantDetail: "0 <= 0",
		},
		{
			name: "constant comparison with unary literal",
			stmts: []Stmt{&If{
				Cond: &Bin{Op: "<=", L: &Un{Op: "!", X: intExpr(0)}, R: intExpr(0)},
				Then: []Stmt{&Return{Value: intExpr(1)}},
			}},
			wantCount:  1,
			wantDetail: "!0 <= 0",
		},
		{
			name: "literal false condition",
			stmts: []Stmt{&If{
				Cond: boolExpr(false),
				Then: []Stmt{&Return{Value: intExpr(1)}},
			}},
			wantCount:  1,
			wantDetail: "false",
		},
		{
			name: "variable comparison is fine",
			stmts: []Stmt{
				&Let{Name: "x", Decl: true, Value: intExpr(1)},
				&If{
					Cond: &Bin{Op: "<=", L: varExpr("x"), R: intExpr(0)},
					Then: []Stmt{&Return{Value: intExpr(1)}},
				},
			},
		},
		{
			name: "while true is not noisy",
			stmts: []Stmt{&While{
				Cond: boolExpr(true),
				Body: []Stmt{&Break{}},
			}},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res := &Result{Stmts: tc.stmts}
			counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, nil)
			if tc.wantCount == 0 {
				if counts.SuspiciousCondition != 0 {
					t.Fatalf("unexpected warnings: %+v", warnings)
				}
				return
			}
			if counts.SuspiciousCondition != tc.wantCount {
				t.Fatalf("counts=%+v warnings=%+v", counts, warnings)
			}
			found := false
			for _, w := range warnings {
				if w.Kind == AuditSuspiciousCondition && strings.Contains(w.Detail, tc.wantDetail) {
					found = true
				}
			}
			if !found {
				t.Fatalf("detail %q not in warnings: %+v", tc.wantDetail, warnings)
			}
		})
	}
}

func TestAuditWarningCapsAndCounts(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	for i := range maxAuditWarningsPerFile + 25 {
		detail := "unresolved identifier \"x"
		if i >= 10 {
			detail += "y"
		}
		detail += "\""
		s.add("probe", AuditFreeIdentifier, detail)
	}
	warnings, counts := s.result()
	if len(warnings) != maxAuditWarningsPerFile {
		t.Fatalf("warnings = %d, want cap %d", len(warnings), maxAuditWarningsPerFile)
	}
	if counts.FreeIdentifier != maxAuditWarningsPerFile+25 {
		t.Fatalf("count = %d", counts.FreeIdentifier)
	}
	if counts.Total() != maxAuditWarningsPerFile+25 {
		t.Fatalf("total = %d", counts.Total())
	}
}

func TestAuditRenderedTextFallback(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	text := "  build() {\n" +
		"    let $capture_x: any;\n" +
		"    $capture_x.run();\n" +
		"    goto $Lbad;\n" +
		"    // unstructured jump to block 2\n" +
		"  }\n"
	s.auditRenderedText("build", text)
	warnings, counts := s.result()
	if counts.UninitializedCapture != 1 || counts.UnresolvedLabel != 1 || counts.UnstructuredControlFlow != 1 {
		t.Fatalf("counts=%+v warnings=%+v", counts, warnings)
	}
	for _, w := range warnings {
		if w.Method != "build" {
			t.Fatalf("method = %q", w.Method)
		}
	}
}

func TestAuditWarningLineNumbers(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	text := "  build() {\n" +
		"    let $capture_x: any;\n" +
		"    $capture_x.run();\n" +
		"    goto $Lbad;\n" +
		"    // unstructured jump to block 2\n" +
		"  }\n"
	s.auditRenderedTextAt("build", text, 10)
	warnings, _ := s.result()
	if len(warnings) != 3 {
		t.Fatalf("warnings=%+v", warnings)
	}
	wantLines := map[string]int{
		AuditUninitializedCapture:    12,
		AuditUnresolvedLabel:         13,
		AuditUnstructuredControlFlow: 14,
	}
	for _, w := range warnings {
		if want := wantLines[w.Kind]; w.Line != want {
			t.Fatalf("%s line=%d want %d (warning=%+v)", w.Kind, w.Line, want, w)
		}
	}

	s2 := newAuditSession("entry/src/main/ets/Test.ets", nil)
	s2.auditMethod(&abc.Method{Name: "#*#probe"}, auditMethodInput{
		stmts: []Stmt{&ExprStmt{Value: varExpr("missingName")}},
		line:  7,
	})
	warnings2, _ := s2.result()
	if len(warnings2) != 1 || warnings2[0].Kind != AuditFreeIdentifier || warnings2[0].Line != 7 {
		t.Fatalf("method warning line mismatch: %+v", warnings2)
	}
}

func TestAuditWarningsDeterministicAcrossWorkers(t *testing.T) {
	open := func() *abc.File {
		data, err := os.ReadFile("../../testdata/closure.abc")
		if err != nil {
			t.Fatal(err)
		}
		f, err := abc.Open(data)
		if err != nil {
			t.Fatal(err)
		}
		return f
	}
	_, one, _ := BuildProjectWithWorkers(open(), "closure.abc", "entry", 1)
	_, many, _ := BuildProjectWithWorkers(open(), "closure.abc", "entry", 8)
	if one.AuditWarningCounts.Total() == 0 {
		t.Fatal("closure fixture produced no audit warnings to compare")
	}
	if !reflect.DeepEqual(one.AuditWarningCounts, many.AuditWarningCounts) ||
		!reflect.DeepEqual(one.AuditWarnings, many.AuditWarnings) {
		t.Fatalf("audit warnings differ by worker count:\n%+v\n%+v", one.AuditWarnings, many.AuditWarnings)
	}
}

func TestBuildProjectFixtureHasNoAuditWarnings(t *testing.T) {
	f := openFixture(t)
	_, stats, warnings := BuildProjectWithWorkers(f, "structure_default_api.abc", "entry", 1)
	if len(warnings) != 0 {
		t.Fatalf("build warnings: %v", warnings)
	}
	if stats.AuditWarningCounts.Total() != 0 || len(stats.AuditWarnings) != 0 {
		t.Fatalf("unexpected audit warnings: counts=%+v samples=%+v", stats.AuditWarningCounts, stats.AuditWarnings)
	}
}
