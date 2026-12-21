package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// arkuiCaptureGraphFixture installs a synthetic closure graph for one fixture
// class so builder capture resolution can be tested without an ABC binary.
func arkuiCaptureGraphFixture(c *abc.Class, graph *closureGraph) {
	entry := &classGraphEntry{}
	entry.once.Do(func() {})
	entry.graph = graph
	classGraphCache.Store(c, entry)
}

func arkuiBuilderCaptureFixture(t *testing.T, methods []*abc.Method, bodies map[string][]Stmt, graph func(*abc.Class) *closureGraph) string {
	t.Helper()
	viewPU := &abc.Class{ID: 0x100, Name: "ViewPU"}
	c := &abc.Class{
		ID:         0x200,
		Descriptor: "Lentry/src/main/ets/pages/Capture;",
		Name:       "Capture",
		SuperID:    viewPU.ID,
		Methods:    methods,
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{viewPU, c},
		ClassByID: map[uint32]*abc.Class{viewPU.ID: viewPU, c.ID: c},
	}
	cache := newMethodCache()
	for _, m := range methods {
		m.ClassID = c.ID
		if m.Code == nil {
			m.Code = &abc.Code{}
		}
		cache.m[m] = &methodEntry{res: &Result{Stmts: bodies[m.Name]}}
	}
	if graph != nil {
		arkuiCaptureGraphFixture(c, graph(c))
		t.Cleanup(func() { classGraphCache.Delete(c) })
	}
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	return b.String()
}

func TestArkUIBuilderMethodResolvesNestedCaptureToParameter(t *testing.T) {
	initial := &abc.Method{ID: 0x21, Name: "initialRender"}
	col := &abc.Method{ID: 0x22, Name: "$lambda_col"}
	gen := &abc.Method{ID: 0x23, Name: "__lazyForEachItemGenFunction", Code: &abc.Code{NumArgs: 5}}
	itemGroup := &abc.Method{ID: 0x24, Name: "$lambda_itemGroup", Code: &abc.Code{NumArgs: 5}}
	out := arkuiBuilderCaptureFixture(t, []*abc.Method{initial, col, gen, itemGroup}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_col", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col.Name: {
			arkUIStep("Column", "create"),
			&Return{},
		},
		gen.Name: {
			arkuiCmpObserve("$lambda_itemGroup", "ListItemGroup"),
			arkuiCallStmt("LazyForEach", "create",
				stringExpr("1"), varExpr("this"), propExpr("a3", "items"), varExpr("$lambda_next")),
			arkuiCmpPop("ListItemGroup"),
			&Return{},
		},
		itemGroup.Name: {
			&Let{Name: "$capture_a4_e0s1", Decl: true, Type: "any"},
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{
				{Key: "header", Value: &Call{Callee: &Prop{Obj: &Prop{Obj: varExpr("this"), Name: "headerBuilder"}, Name: "bind"},
					Args: []Expr{varExpr("this"), propExpr("q4603", "time")}}},
				{Key: "footer", Value: &Call{Callee: &Prop{Obj: &Prop{Obj: varExpr("this"), Name: "footerBuilder"}, Name: "bind"},
					Args: []Expr{varExpr("this"), varExpr("$capture_a4_e0s1")}}},
			}}},
			arkUIStep("ListItemGroup", "create", varExpr("$t0")),
			&Return{},
		},
	}, func(c *abc.Class) *closureGraph {
		// Drop the dummy effect statement that is not a real builder call.
		_ = c
		return &closureGraph{
			captures: map[uint32]*lexCaptureChain{
				itemGroup.ID: {
					levels:  []map[int]string{{0: "q4603", 1: "a4"}},
					flags:   []map[int]lexNameFlag{{0: 0, 1: lexNameGeneric}},
					seen:    []map[int]bool{{0: true, 1: true}},
					origins: []lexFrameOrigin{{method: gen.ID, off: 0, env: 0, valid: true}},
				},
			},
			slotArgs: map[lexOwnSlotKey]int{
				{method: gen.ID, off: 0, slot: 0}: 3,
				{method: gen.ID, off: 0, slot: 1}: 4,
			},
			argNames: map[uint32]map[int]string{
				gen.ID: {3: "q4603"},
			},
		}
	})
	if strings.Contains(out, "$capture_a4_e0s1") {
		t.Fatalf("nested capture placeholder leaked into recovered builder:\n%s", out)
	}
	if !strings.Contains(out, "this.footerBuilder.bind(this, arg1)") {
		t.Fatalf("footer capture was not resolved to the builder parameter:\n%s", out)
	}
	if !strings.Contains(out, "this.headerBuilder.bind(this, arg0.time)") {
		t.Fatalf("captured item parameter was not resolved to the builder parameter:\n%s", out)
	}
	if strings.Contains(out, "let $capture_a4_e0s1") {
		t.Fatalf("uninitialized capture declaration was retained:\n%s", out)
	}
}

func TestArkUIBuilderNestedForEachBindingsResolveBranchCaptures(t *testing.T) {
	initial := &abc.Method{ID: 0x31, Name: "initialRender"}
	fe1 := &abc.Method{ID: 0x32, Name: "$lambda_fe1", Code: &abc.Code{NumArgs: 5}}
	outer := &abc.Method{ID: 0x33, Name: "forEachItemGenFunction", Code: &abc.Code{NumArgs: 5}}
	row := &abc.Method{ID: 0x34, Name: "$lambda_row", Code: &abc.Code{NumArgs: 5}}
	fe2 := &abc.Method{ID: 0x35, Name: "$lambda_fe2", Code: &abc.Code{NumArgs: 5}}
	inner := &abc.Method{ID: 0x36, Name: "forEachItemGenFunction_2", Code: &abc.Code{NumArgs: 5}}
	gridcol := &abc.Method{ID: 0x37, Name: "$lambda_gridcol", Code: &abc.Code{NumArgs: 5}}
	ifNode := &abc.Method{ID: 0x38, Name: "$lambda_if", Code: &abc.Code{NumArgs: 5}}
	thenLambda := &abc.Method{ID: 0x39, Name: "$lambda_then", Code: &abc.Code{NumArgs: 3}}
	elseLambda := &abc.Method{ID: 0x3a, Name: "$lambda_else", Code: &abc.Code{NumArgs: 3}}
	gen2 := &abc.Method{ID: 0x3b, Name: "buildActionContent", Code: &abc.Code{NumArgs: 7}}
	out := arkuiBuilderCaptureFixture(t, []*abc.Method{initial, fe1, outer, row, fe2, inner, gridcol, ifNode, thenLambda, elseLambda, gen2}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_fe1", "ForEach"),
			arkuiCmpPop("ForEach"),
			&Return{},
		},
		fe1.Name: {
			arkUIStep("ForEach", "create"),
			arkuiCallStmt("this", "forEachUpdateFunction",
				varExpr("a3"), propExpr("this", "items"), varExpr("forEachItemGenFunction"), undefinedExpr(), boolExpr(false), boolExpr(false)),
			&Return{},
		},
		outer.Name: {
			&Assign{Target: varExpr("arr"), Value: varExpr("a3")},
			arkuiCmpObserve("$lambda_row", "GridRow"),
			arkuiCmpObserve("$lambda_fe2", "ForEach"),
			arkuiCmpPop("ForEach"),
			arkuiCmpPop("GridRow"),
			&Return{},
		},
		row.Name: {
			arkUIStep("GridRow", "create"),
			&Return{},
		},
		fe2.Name: {
			arkUIStep("ForEach", "create"),
			arkuiCallStmt("this", "forEachUpdateFunction",
				varExpr("a3"), varExpr("arr"), varExpr("forEachItemGenFunction_2"), undefinedExpr(), boolExpr(false), boolExpr(false)),
			&Return{},
		},
		inner.Name: {
			&Assign{Target: varExpr("item"), Value: varExpr("a3")},
			arkuiCmpObserve("$lambda_gridcol", "GridCol"),
			arkuiCmpObserve("$lambda_if", "If"),
			arkuiCmpPop("If"),
			arkuiCmpPop("GridCol"),
			&Return{},
		},
		gridcol.Name: {
			arkUIStep("GridCol", "create"),
			&Return{},
		},
		ifNode.Name: {
			arkUIStep("If", "create"),
			&If{
				Cond: propExpr("item", "visible"),
				Then: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(0), varExpr("$lambda_then"))},
				Else: []Stmt{arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(1), varExpr("$lambda_else"))},
			},
			&Return{},
		},
		thenLambda.Name: {
			&ExprStmt{Value: &Call{Callee: varExpr("renderChild"), Args: []Expr{varExpr("item")}}},
			&Return{},
		},
		elseLambda.Name: {
			&Let{Name: "$capture_a4_l1s0", Decl: true, Type: "any"},
			&ExprStmt{Value: &Call{
				Callee: &Call{
					Callee: &Prop{Name: "bind", Obj: propExpr("this", "buildActionContent")},
					Args:   []Expr{varExpr("this")},
				},
				Args: []Expr{varExpr("item"), varExpr("$capture_a4_l1s0"), varExpr("a4")},
			}},
			&Return{},
		},
		gen2.Name: {&Return{}},
	}, func(c *abc.Class) *closureGraph {
		_ = c
		return &closureGraph{
			captures: map[uint32]*lexCaptureChain{
				elseLambda.ID: {
					levels: []map[int]string{
						{0: "item", 1: "a4"},
						{0: "a4", 1: "arr"},
					},
					flags: []map[int]lexNameFlag{
						{0: 0, 1: lexNameGeneric},
						{0: lexNameGeneric, 1: 0},
					},
					seen: []map[int]bool{
						{0: true, 1: true},
						{0: true, 1: true},
					},
					origins: []lexFrameOrigin{
						{method: inner.ID, off: 0, env: 0, valid: true},
						{method: outer.ID, off: 0, env: 0, valid: true},
					},
				},
			},
			slotArgs: map[lexOwnSlotKey]int{
				{method: outer.ID, off: 0, slot: 0}: 4,
				{method: outer.ID, off: 0, slot: 1}: 3,
				{method: inner.ID, off: 0, slot: 0}: 3,
				{method: inner.ID, off: 0, slot: 1}: 4,
			},
			argNames: map[uint32]map[int]string{
				outer.ID: {3: "arr"},
				inner.ID: {3: "item"},
			},
		}
	})
	for _, want := range []string{
		"ForEach(this.items, (arr: any, index: any) => {",
		"ForEach(arr, (item: any, index_2: any) => {",
		"this.buildActionContent.bind(this)(item, index, index_2)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("recovered build missing %q:\n%s", want, out)
		}
	}
	for _, bad := range []string{"$capture_a4_l1s0", ", a4)"} {
		if strings.Contains(out, bad) {
			t.Fatalf("dangling capture %q leaked into recovered build:\n%s", bad, out)
		}
	}
}

func TestArkUIBuilderFoldsConditionTempsAndSkipsPureReads(t *testing.T) {
	ifMethod := &abc.Method{ID: 0x51, Name: "$lambda_if", Code: &abc.Code{NumArgs: 3}}
	thenLambda := &abc.Method{ID: 0x52, Name: "$lambda_then", Code: &abc.Code{NumArgs: 3}}
	elseLambda := &abc.Method{ID: 0x53, Name: "$lambda_else", Code: &abc.Code{NumArgs: 3}}
	col := &abc.Method{ID: 0x54, Name: "$lambda_col", Code: &abc.Code{NumArgs: 3}}
	text := &abc.Method{ID: 0x55, Name: "$lambda_text", Code: &abc.Code{NumArgs: 3}}
	initial := &abc.Method{ID: 0x50, Name: "initialRender"}
	out := arkuiBuilderCaptureFixture(t, []*abc.Method{initial, ifMethod, thenLambda, elseLambda, col, text}, map[string][]Stmt{
		initial.Name: {
			arkuiCmpObserve("$lambda_if", "If"),
			arkuiCmpPop("If"),
			&Return{},
		},
		ifMethod.Name: {
			arkUIStep("If", "create"),
			&Let{Name: "v0", Decl: true},
			&If{
				Cond: propExpr("this", "flag"),
				Then: []Stmt{&Assign{Target: varExpr("v0"), Value: boolExpr(true)}},
			},
			&If{
				Cond: varExpr("v0"),
				Then: []Stmt{
					arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(0), varExpr("$lambda_then")),
					&Return{},
				},
			},
			arkuiCallStmt("this", "ifElseBranchUpdateFunction", intExpr(1), varExpr("$lambda_else")),
			&Return{},
		},
		thenLambda.Name: {
			arkuiCmpObserve("$lambda_col", "Column"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		elseLambda.Name: {&Return{}},
		col.Name: {
			arkUIStep("Column", "create"),
			&ExprStmt{Value: propExpr("this", "viewModel")},
			arkUIStep("Column", "width", stringExpr("100%")),
			&Return{},
		},
		text.Name: {&Return{}},
	}, nil)
	if strings.Contains(out, "observeComponentCreation2") {
		t.Fatalf("conditional builder stream was not recovered:\n%s", out)
	}
	if !strings.Contains(out, "if (this.flag ? true : undefined) {") || !strings.Contains(out, `Column().width("100%")`) {
		t.Fatalf("condition folding or pure-read skip failed:\n%s", out)
	}
}

func TestArkUIBuilderTopLevelFunctionBindsHiddenReceiverCapture(t *testing.T) {
	outer := &abc.Method{ID: 0x71, Name: "#*#builderFn", Code: &abc.Code{NumArgs: 5, Bytes: []byte{1}}}
	child := &abc.Method{ID: 0x72, Name: "#*#childBuilder", Code: &abc.Code{NumArgs: 3}}
	main := &abc.Method{ID: 0x73, Name: "func_main_0", Code: &abc.Code{}}
	c := &abc.Class{
		ID:         0x300,
		Name:       "module",
		Descriptor: "L&entry/src/main/ets/util/module&;",
		Methods:    []*abc.Method{outer, child, main},
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{c},
		ClassByID: map[uint32]*abc.Class{c.ID: c},
		MethodByID: map[uint32]*abc.Method{
			outer.ID: outer,
			child.ID: child,
			main.ID:  main,
		},
	}
	cache := newMethodCache()
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	cache.m[outer] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{Target: varExpr("v0"), Value: &Ternary{
			Cond: &Un{Op: "!", X: varExpr("a4")},
			Then: varExpr("a2"),
			Else: varExpr("a4"),
		}},
		arkuiCmpObserve("childBuilder", "Text"),
		arkuiCmpPop("Text"),
		&Return{},
	}}}
	cache.m[child] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Let{Name: "$capture_a2_e1s8", Decl: true, Type: "any"},
		arkUIStep("Text", "create", propExpr("$capture_a2_e1s8", "title")),
		&Return{},
	}}}
	cache.m[main] = &methodEntry{res: &Result{}}
	arkuiCaptureGraphFixture(c, &closureGraph{
		captures: map[uint32]*lexCaptureChain{
			child.ID: {
				levels:  []map[int]string{{8: "a2"}},
				flags:   []map[int]lexNameFlag{{8: lexNameGeneric}},
				seen:    []map[int]bool{{8: true}},
				origins: []lexFrameOrigin{{method: outer.ID, off: 0, env: 0, valid: true}},
			},
		},
		slotArgs: map[lexOwnSlotKey]int{
			{method: outer.ID, off: 0, slot: 8}: 2,
		},
		hasCapturedLocal: map[uint32]bool{outer.ID: true},
	})
	t.Cleanup(func() { classGraphCache.Delete(c) })
	layout := buildModuleLayout(c, nil)
	if layout.failSafe {
		t.Fatal("top-level builder fixture unexpectedly fell back")
	}
	var out strings.Builder
	renderModuleLayout(&out, f, c, layout, map[string]int{}, cache, &groupBuild{}, map[string]bool{"builderFn": true}, map[string]bool{})
	text := out.String()
	start := strings.Index(text, "export function builderFn(")
	if start < 0 {
		t.Fatalf("missing recovered top-level builder function:\n%s", text)
	}
	end := strings.Index(text[start:], "\n}\n")
	if end < 0 {
		t.Fatalf("unterminated recovered builder function:\n%s", text)
	}
	fnText := text[start : start+end]
	if strings.Contains(fnText, "$capture_a2_e1s8") {
		t.Fatalf("hidden receiver capture placeholder leaked into builder function:\n%s", fnText)
	}
	if !strings.Contains(fnText, `Text(a2.title)`) {
		t.Fatalf("hidden receiver capture was not resolved to the rendered args binding:\n%s", fnText)
	}
	if !strings.Contains(fnText, "let a2 = args[2], a4 = args[4];") {
		t.Fatalf("variadic top-level function prologue did not bind the hidden receiver argument:\n%s", fnText)
	}
}
