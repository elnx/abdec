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

	t.Run("ambient ArkUI globals stay classified and user names still warn", func(t *testing.T) {
		res := &Result{Stmts: []Stmt{
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("If"), Name: "create"}}},
			&ExprStmt{Value: &Call{Callee: varExpr("vp2px"), Args: []Expr{intExpr(10)}}},
			&ExprStmt{Value: &Call{Callee: varExpr("px2vp"), Args: []Expr{intExpr(10)}}},
			&ExprStmt{Value: &Prop{Obj: varExpr("EllipsisMode"), Name: "END"}},
			&ExprStmt{Value: &Prop{Obj: varExpr("RouteType"), Name: "Push"}},
			&ExprStmt{Value: &Prop{Obj: varExpr("PlaybackSpeed"), Name: "Normal"}},
			&ExprStmt{Value: &Call{Callee: varExpr("px2lpx"), Args: []Expr{intExpr(10)}}},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("msCrypto"), Name: "getRandomValues"}}},
			&ExprStmt{Value: &Call{Callee: varExpr("y3386")}},
			&Return{},
		}}
		counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, nil)
		if counts.FreeIdentifier != 1 || len(warnings) != 1 || !strings.Contains(warnings[0].Detail, "y3386") {
			t.Fatalf("counts=%+v warnings=%+v", counts, warnings)
		}
	})
}

func TestAuditAmbientGlobalProbes(t *testing.T) {
	probe := func(name string) Stmt {
		return &Assign{
			Target: &Prop{Obj: varExpr("$t0"), Name: name},
			Value:  varExpr(name),
		}
	}
	probeTry := func(stmts ...Stmt) *Try {
		return &Try{Body: stmts, Catches: []Catch{{Param: "$exception"}}}
	}
	baseStmts := func(extra ...Stmt) []Stmt {
		return append([]Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		}, extra...)
	}

	t.Run("try catch global probes are counted as ignored ambient", func(t *testing.T) {
		s := newAuditSession("entry/src/main/ets/Test.ets", nil)
		s.auditMethod(&abc.Method{Name: "probe"}, auditMethodInput{
			stmts: baseStmts(
				probeTry(probe("AmbientGlobalA"), probe("AmbientGlobalB")),
				probeTry(probe("AmbientGlobalA")),
				&Return{Value: varExpr("$t0")},
			),
			line: 1,
		})
		warnings, counts := s.result()
		if counts.Total() != 0 || len(warnings) != 0 {
			t.Fatalf("probe names leaked into warnings: counts=%+v warnings=%+v", counts, warnings)
		}
		builder := newAuditSummaryBuilder()
		builder.addFile("entry/src/main/ets/Test.ets", 1, 1, counts, s.summarySnapshot())
		summary := builder.build()
		if summary == nil || summary.Total != 0 || summary.IgnoredAmbient == nil {
			t.Fatalf("summary = %+v", summary)
		}
		ambient := summary.IgnoredAmbient
		if ambient.Total != 2 || ambient.GlobalProbe != 2 {
			t.Fatalf("ignored ambient = %+v", ambient)
		}
		if len(ambient.TopNames) != 2 || ambient.TopNames[0].Name != "AmbientGlobalA" ||
			ambient.TopNames[0].Count != 1 || ambient.TopNames[1].Name != "AmbientGlobalB" {
			t.Fatalf("ambient top names = %+v", ambient.TopNames)
		}
		if len(ambient.TopFiles) != 1 || ambient.TopFiles[0].Name != "entry/src/main/ets/Test.ets" ||
			ambient.TopFiles[0].Count != 2 {
			t.Fatalf("ambient top files = %+v", ambient.TopFiles)
		}
		if len(ambient.TopMethods) != 1 || ambient.TopMethods[0].Method != "probe" ||
			ambient.TopMethods[0].Count != 2 {
			t.Fatalf("ambient top methods = %+v", ambient.TopMethods)
		}
	})

	t.Run("genuine unresolved try assignments still warn", func(t *testing.T) {
		cases := []struct {
			name       string
			stmts      []Stmt
			wantDetail string
		}{
			{
				name: "mismatched property and rhs",
				stmts: []Stmt{&Try{
					Body: []Stmt{&Assign{
						Target: &Prop{Obj: varExpr("this"), Name: "prop"},
						Value:  varExpr("other"),
					}},
					Catches: []Catch{{Param: "$exception"}},
				}},
				wantDetail: `unresolved identifier "other"`,
			},
			{
				name: "non-empty catch handler",
				stmts: []Stmt{&Try{
					Body: []Stmt{&Assign{
						Target: &Prop{Obj: varExpr("this"), Name: "missingGlobal"},
						Value:  varExpr("missingGlobal"),
					}},
					Catches: []Catch{{Param: "$exception", Body: []Stmt{
						&ExprStmt{Value: varExpr("$exception")},
					}}},
				}},
				wantDetail: `unresolved identifier "missingGlobal"`,
			},
			{
				name: "try body has non-probe statement",
				stmts: []Stmt{&Try{
					Body: []Stmt{
						&Assign{Target: &Prop{Obj: varExpr("this"), Name: "missingGlobal"}, Value: varExpr("missingGlobal")},
						&Return{Value: varExpr("missing")},
					},
					Catches: []Catch{{Param: "$exception"}},
				}},
				wantDetail: `unresolved identifier "missingGlobal"`,
			},
			{
				name: "probe name read outside try still warns",
				stmts: baseStmts(
					probeTry(probe("laterUsed")),
					&Return{Value: varExpr("laterUsed")},
				),
				wantDetail: `unresolved identifier "laterUsed"`,
			},
			{
				name: "capture name in probe shape stays capture warning",
				stmts: []Stmt{&Try{
					Body: []Stmt{&Assign{
						Target: &Prop{Obj: varExpr("this"), Name: "$capture_x"},
						Value:  varExpr("$capture_x"),
					}},
					Catches: []Catch{{Param: "$exception"}},
				}},
				wantDetail: "$capture_x is read without a declaration or assignment",
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				res := &Result{Stmts: tc.stmts}
				_, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, nil)
				found := false
				for _, w := range warnings {
					if w.Kind != AuditFreeIdentifier && w.Kind != AuditUnboundCapture {
						continue
					}
					if strings.Contains(w.Detail, tc.wantDetail) {
						found = true
					}
				}
				if !found {
					t.Fatalf("missing %q in warnings: %+v", tc.wantDetail, warnings)
				}
			})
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
	perKind := maxAuditWarningsPerFileKind + 25
	for _, kind := range auditWarningKinds {
		for range perKind {
			s.add("probe", kind, kind+" detail")
		}
	}
	warnings, counts := s.result()
	if len(warnings) != maxAuditWarningsPerFile {
		t.Fatalf("warnings = %d, want cap %d", len(warnings), maxAuditWarningsPerFile)
	}
	if len(warnings) != auditKindCount*maxAuditWarningsPerFileKind {
		t.Fatalf("warnings = %d, want per-kind cap %d across %d kinds",
			len(warnings), maxAuditWarningsPerFileKind, auditKindCount)
	}
	retained := map[string]int{}
	for _, w := range warnings {
		retained[w.Kind]++
	}
	for _, kind := range auditWarningKinds {
		if got := retained[kind]; got != maxAuditWarningsPerFileKind {
			t.Fatalf("retained %s = %d, want %d", kind, got, maxAuditWarningsPerFileKind)
		}
		if got := auditCountForKind(counts, kind); got != perKind {
			t.Fatalf("count %s = %d, want %d", kind, got, perKind)
		}
	}
	wantTotal := perKind * auditKindCount
	if counts.Total() != wantTotal {
		t.Fatalf("total = %d, want %d", counts.Total(), wantTotal)
	}
}

func TestAuditNoisyKindDoesNotStarveOtherKinds(t *testing.T) {
	s := newAuditSession("entry/src/main/ets/Test.ets", nil)
	for range maxAuditWarningsPerFileKind + 20 {
		s.add("probe", AuditFreeIdentifier, "free")
	}
	s.add("probe", AuditUninitializedCapture, "capture")
	s.add("probe", AuditUndefinedPropertyAccess, "undefined")
	warnings, counts := s.result()
	retained := map[string]int{}
	for _, w := range warnings {
		retained[w.Kind]++
	}
	if retained[AuditFreeIdentifier] != maxAuditWarningsPerFileKind ||
		retained[AuditUninitializedCapture] != 1 ||
		retained[AuditUndefinedPropertyAccess] != 1 {
		t.Fatalf("retained = %+v, warnings = %+v", retained, warnings)
	}
	if counts.FreeIdentifier != maxAuditWarningsPerFileKind+20 ||
		counts.UninitializedCapture != 1 || counts.UndefinedPropertyAccess != 1 {
		t.Fatalf("counts = %+v", counts)
	}
}

func TestSelectAuditWarningsQuotasAndOrder(t *testing.T) {
	const fileCount = 6
	files := make([][]AuditWarning, 0, fileCount)
	for f := range fileCount {
		s := newAuditSession("entry/src/main/ets/File"+string(rune('a'+fileCount-1-f))+".ets", nil)
		for _, kind := range auditWarningKinds {
			for i := range maxAuditWarningsPerFileKind + 4 {
				method := "m" + string(rune('a'+(i%3)))
				line := 100 - i
				s.addAt(method, line, kind, kind)
			}
		}
		warnings, _ := s.result()
		files = append(files, warnings)
	}
	got := selectAuditWarnings(files)
	if len(got) != maxAuditWarningsPerABC {
		t.Fatalf("selected = %d, want %d", len(got), maxAuditWarningsPerABC)
	}
	retained := map[string]int{}
	for i, w := range got {
		retained[w.Kind]++
		if i == 0 {
			continue
		}
		prev := got[i-1]
		if prev.File > w.File ||
			(prev.File == w.File && prev.Method > w.Method) ||
			(prev.File == w.File && prev.Method == w.Method && prev.Line > w.Line) {
			t.Fatalf("warnings not ordered by file/method/line: %+v before %+v", prev, w)
		}
	}
	for _, kind := range auditWarningKinds {
		if retained[kind] != maxAuditWarningsPerABCKind {
			t.Fatalf("retained %s = %d, want quota %d", kind, retained[kind], maxAuditWarningsPerABCKind)
		}
	}
	reversed := make([][]AuditWarning, len(files))
	for i := range files {
		reversed[i] = files[len(files)-1-i]
	}
	if gotRev := selectAuditWarnings(reversed); !reflect.DeepEqual(got, gotRev) {
		t.Fatalf("selection depends on file order:\n%+v\n%+v", got, gotRev)
	}
}

func auditCountForKind(c AuditWarningCounts, kind string) int {
	switch kind {
	case AuditUnboundCapture:
		return c.UnboundCapture
	case AuditUninitializedCapture:
		return c.UninitializedCapture
	case AuditUnresolvedLabel:
		return c.UnresolvedLabel
	case AuditUnstructuredControlFlow:
		return c.UnstructuredControlFlow
	case AuditFreeIdentifier:
		return c.FreeIdentifier
	case AuditSuspiciousCondition:
		return c.SuspiciousCondition
	case AuditEmptyIfBranch:
		return c.EmptyIfBranch
	case AuditIdenticalTernaryArms:
		return c.IdenticalTernaryArms
	case AuditUndefinedPropertyAccess:
		return c.UndefinedPropertyAccess
	case AuditUndeclaredBackingMember:
		return c.UndeclaredBackingMember
	case AuditUnsupportedOpcode:
		return c.UnsupportedOpcode
	case AuditUnknownOpcode:
		return c.UnknownOpcode
	}
	return 0
}

func TestAuditSemanticShapes(t *testing.T) {
	flag := func() Expr { return &Prop{Obj: varExpr("this"), Name: "flag"} }
	declX := &Let{Name: "x", Decl: true, Value: intExpr(1)}
	cases := []struct {
		name       string
		stmts      []Stmt
		wantKind   string
		wantCount  int
		wantDetail string
	}{
		{
			name: "empty then branch with else",
			stmts: []Stmt{&If{
				Cond: flag(),
				Else: []Stmt{&Return{Value: intExpr(1)}},
			}},
			wantKind:   AuditEmptyIfBranch,
			wantCount:  1,
			wantDetail: "empty then branch",
		},
		{
			name: "empty then branch without else",
			stmts: []Stmt{&If{
				Cond: flag(),
			}},
			wantKind:   AuditEmptyIfBranch,
			wantCount:  1,
			wantDetail: "empty then branch",
		},
		{
			name: "explicit empty else branch of nonempty if",
			stmts: []Stmt{&If{
				Cond: flag(),
				Then: []Stmt{&Return{Value: intExpr(1)}},
				Else: []Stmt{},
			}},
		},
		{
			name: "normal if without else",
			stmts: []Stmt{&If{
				Cond: flag(),
				Then: []Stmt{&Return{Value: intExpr(1)}},
			}},
		},
		{
			name: "empty try and catch bodies",
			stmts: []Stmt{&Try{
				Body:    nil,
				Catches: []Catch{{Body: nil}},
				Finally: []Stmt{},
			}},
		},
		{
			name: "identical ternary arms",
			stmts: []Stmt{
				declX,
				&ExprStmt{Value: &Ternary{Cond: flag(), Then: varExpr("x"), Else: varExpr("x")}},
			},
			wantKind:   AuditIdenticalTernaryArms,
			wantCount:  1,
			wantDetail: "identical arms",
		},
		{
			name: "structurally identical ternary arms",
			stmts: []Stmt{
				declX,
				&ExprStmt{Value: &Ternary{
					Cond: flag(),
					Then: &Bin{Op: "+", L: varExpr("x"), R: intExpr(1)},
					Else: &Bin{Op: "+", L: varExpr("x"), R: intExpr(1)},
				}},
			},
			wantKind:   AuditIdenticalTernaryArms,
			wantCount:  1,
			wantDetail: "identical arms",
		},
		{
			name: "different ternary arms",
			stmts: []Stmt{
				declX,
				&ExprStmt{Value: &Ternary{Cond: flag(), Then: varExpr("x"), Else: intExpr(1)}},
			},
		},
		{
			name: "undefined property read",
			stmts: []Stmt{
				&ExprStmt{Value: &Prop{Obj: varExpr("undefined"), Name: "x"}},
			},
			wantKind:   AuditUndefinedPropertyAccess,
			wantCount:  1,
			wantDetail: "undefined.x",
		},
		{
			name: "undefined property assignment",
			stmts: []Stmt{
				&Assign{Target: &Prop{Obj: undefinedExpr(), Name: "x"}, Value: intExpr(1)},
			},
			wantKind:   AuditUndefinedPropertyAccess,
			wantCount:  1,
			wantDetail: "undefined.x",
		},
		{
			name: "undefined property text in string",
			stmts: []Stmt{
				&ExprStmt{Value: &Call{
					Callee: &Prop{Obj: varExpr("console"), Name: "log"},
					Args:   []Expr{stringExpr("undefined.x")},
				}},
				&ExprStmt{Value: &Prop{Obj: stringExpr("undefined"), Name: "x"}},
				&ExprStmt{Value: &Prop{Obj: &Raw{Text: "undefined"}, Name: "x"}},
			},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res := &Result{Stmts: tc.stmts}
			counts, warnings, _ := renderAuditTest(t, auditTestMethod("probe"), res, nil)
			if tc.wantCount == 0 {
				if counts.EmptyIfBranch != 0 || counts.IdenticalTernaryArms != 0 ||
					counts.UndefinedPropertyAccess != 0 || len(warnings) != 0 {
					t.Fatalf("unexpected warnings: counts=%+v warnings=%+v", counts, warnings)
				}
				return
			}
			if got := auditCountForKind(counts, tc.wantKind); got != tc.wantCount {
				t.Fatalf("%s count = %d, want %d; counts=%+v warnings=%+v",
					tc.wantKind, got, tc.wantCount, counts, warnings)
			}
			found := false
			for _, w := range warnings {
				if w.Kind == tc.wantKind && strings.Contains(w.Detail, tc.wantDetail) &&
					w.Method == "probe" && w.File == "entry/src/main/ets/Test.ets" {
					found = true
				}
			}
			if !found {
				t.Fatalf("detail %q not in warnings: %+v", tc.wantDetail, warnings)
			}
		})
	}

	t.Run("semantic warnings carry method line", func(t *testing.T) {
		s := newAuditSession("entry/src/main/ets/Test.ets", nil)
		s.auditMethod(&abc.Method{Name: "probe"}, auditMethodInput{
			stmts: []Stmt{&ExprStmt{Value: &Prop{Obj: varExpr("undefined"), Name: "x"}}},
			line:  11,
		})
		warnings, _ := s.result()
		if len(warnings) != 1 || warnings[0].Line != 11 {
			t.Fatalf("warnings = %+v", warnings)
		}
	})
}

func TestAuditSummaryIncludesSemanticCounts(t *testing.T) {
	counts := AuditWarningCounts{
		EmptyIfBranch:           1,
		IdenticalTernaryArms:    2,
		UndefinedPropertyAccess: 3,
	}
	if counts.Total() != 6 {
		t.Fatalf("total = %d", counts.Total())
	}
	want := "empty_if_branch=1, identical_ternary_arms=2, undefined_property_access=3"
	if got := counts.Summary(); got != want {
		t.Fatalf("summary = %q, want %q", got, want)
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
		data, err := os.ReadFile("../../testdata/finally_probe.abc")
		if err != nil {
			t.Fatal(err)
		}
		f, err := abc.Open(data)
		if err != nil {
			t.Fatal(err)
		}
		return f
	}
	_, one, _ := BuildProjectWithWorkers(open(), "finally_probe.abc", "entry", 1)
	_, many, _ := BuildProjectWithWorkers(open(), "finally_probe.abc", "entry", 8)
	if one.AuditWarningCounts.Total() == 0 {
		t.Fatal("audit fixture produced no audit warnings to compare")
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
