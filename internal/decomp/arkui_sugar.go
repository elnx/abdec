package decomp

// arkui_sugar.go recovers declarative ArkUI builder chains from the imperative
// calls the ArkTS frontend emits for a component group:
//
//	Text.create("hi");
//	Text.fontSize(16);
//	Text.width("100%");
//	Text.pop();
//
// becomes the source-like builder chain
//
//	Text("hi").fontSize(16).width("100%");
//
// The rewrite only applies to an uninterrupted run of effect statements that
// all call the same whitelisted component: the create/createWithLabel head, any
// number of attribute calls, and the matching pop tail. A child component call
// or any other interleaved statement ends the run, so such groups are kept
// verbatim and the separately valid child chains are recovered on their own.
// Evaluation order is unchanged: arguments stay in program order because the
// chain applies the same calls in the same sequence.

// arkUIComponents is the component whitelist. Capitalized ArkUI builder names
// are also the only receivers this pass rewrites; a static method on an
// unrelated class happens to share a name only in contrived cases, and the
// create/pop framing plus the same-receiver requirement keeps the rewrite
// conservative.
var arkUIComponents = map[string]bool{
	"AlphabetIndexer":   true,
	"Badge":             true,
	"Blank":             true,
	"Button":            true,
	"Checkbox":          true,
	"Circle":            true,
	"Column":            true,
	"Counter":           true,
	"DatePicker":        true,
	"Divider":           true,
	"Ellipse":           true,
	"Flex":              true,
	"FlowItem":          true,
	"FormComponent":     true,
	"FormLink":          true,
	"Gauge":             true,
	"Grid":              true,
	"GridCol":           true,
	"GridItem":          true,
	"GridRow":           true,
	"Image":             true,
	"ImageAnimator":     true,
	"Line":              true,
	"List":              true,
	"ListItem":          true,
	"LoadingProgress":   true,
	"Marquee":           true,
	"Menu":              true,
	"MenuItem":          true,
	"MenuItemGroup":     true,
	"NavDestination":    true,
	"Navigation":        true,
	"Panel":             true,
	"Path":              true,
	"PluginComponent":   true,
	"Progress":          true,
	"QRCode":            true,
	"Radio":             true,
	"Rating":            true,
	"Rect":              true,
	"Refresh":           true,
	"RelativeContainer": true,
	"RemoteWindow":      true,
	"RichText":          true,
	"Row":               true,
	"Scroll":            true,
	"ScrollBar":         true,
	"Search":            true,
	"Select":            true,
	"Shape":             true,
	"SideBarContainer":  true,
	"Slider":            true,
	"Span":              true,
	"Stack":             true,
	"Stepper":           true,
	"StepperItem":       true,
	"Swiper":            true,
	"SymbolGlyph":       true,
	"SymbolSpan":        true,
	"TabContent":        true,
	"Tabs":              true,
	"Text":              true,
	"TextArea":          true,
	"TextInput":         true,
	"TextPicker":        true,
	"TimePicker":        true,
	"Toggle":            true,
	"Video":             true,
	"WaterFlow":         true,
	"Web":               true,
}

// arkUIStatementCall matches a statement that is a bare call with a property
// callee, the only shape the builder lowering produces for component and
// attribute calls.
func arkUIStatementCall(s Stmt) (*Call, *Prop, bool) {
	es, ok := s.(*ExprStmt)
	if !ok {
		return nil, nil, false
	}
	c, ok := es.Value.(*Call)
	if !ok {
		return nil, nil, false
	}
	p, ok := c.Callee.(*Prop)
	if !ok {
		return nil, nil, false
	}
	return c, p, true
}

// arkUICreateCall matches X.create(args)/X.createWithLabel(args) for a
// whitelisted component X and returns the component name and the call.
func arkUICreateCall(s Stmt) (string, *Call, bool) {
	c, p, ok := arkUIStatementCall(s)
	if !ok || (p.Name != "create" && p.Name != "createWithLabel") {
		return "", nil, false
	}
	recv, ok := p.Obj.(*Var)
	if !ok || !arkUIComponents[recv.Name] {
		return "", nil, false
	}
	return recv.Name, c, true
}

// arkUIAttrCall matches an attribute call X.attr(args) on the given component.
// create, createWithLabel and pop never count as attributes, so a malformed or
// nested group cannot be merged across its boundaries.
func arkUIAttrCall(s Stmt, name string) (*Call, bool) {
	c, p, ok := arkUIStatementCall(s)
	if !ok {
		return nil, false
	}
	switch p.Name {
	case "create", "createWithLabel", "pop":
		return nil, false
	}
	recv, ok := p.Obj.(*Var)
	if !ok || recv.Name != name {
		return nil, false
	}
	return c, true
}

// arkUIPopCall matches the X.pop() tail of a component group.
func arkUIPopCall(s Stmt, name string) bool {
	c, p, ok := arkUIStatementCall(s)
	if !ok || p.Name != "pop" || len(c.Args) != 0 {
		return false
	}
	recv, ok := p.Obj.(*Var)
	return ok && recv.Name == name
}

// recoverArkUIBuilderChains rewrites ArkUI component groups in stmts and in
// every nested statement list. Statements that do not form a complete
// create/attributes/pop run are returned untouched.
func recoverArkUIBuilderChains(stmts []Stmt) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = recoverArkUIBuilderChains(x.Then)
			x.Else = recoverArkUIBuilderChains(x.Else)
		case *While:
			x.Body = recoverArkUIBuilderChains(x.Body)
		case *DoWhile:
			x.Body = recoverArkUIBuilderChains(x.Body)
		case *For:
			x.Init = recoverArkUIBuilderChains(x.Init)
			x.Post = recoverArkUIBuilderChains(x.Post)
			x.Body = recoverArkUIBuilderChains(x.Body)
		case *ForOf:
			x.Body = recoverArkUIBuilderChains(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = recoverArkUIBuilderChains(x.Cases[i].Body)
			}
		case *Try:
			x.Body = recoverArkUIBuilderChains(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = recoverArkUIBuilderChains(x.Catches[i].Body)
			}
			x.Finally = recoverArkUIBuilderChains(x.Finally)
		}
	}

	out := make([]Stmt, 0, len(stmts))
	for i := 0; i < len(stmts); {
		name, create, ok := arkUICreateCall(stmts[i])
		if !ok {
			out = append(out, stmts[i])
			i++
			continue
		}
		j := i + 1
		var attrs []*Call
		for j < len(stmts) {
			attr, ok := arkUIAttrCall(stmts[j], name)
			if !ok {
				break
			}
			attrs = append(attrs, attr)
			j++
		}
		if j >= len(stmts) || !arkUIPopCall(stmts[j], name) {
			// No matching pop: this is not a closed component group. Keep the
			// create statement and let the scan continue with the next one.
			out = append(out, stmts[i])
			i++
			continue
		}
		var chain Expr = &Call{Callee: varExpr(name), Args: create.Args}
		for _, attr := range attrs {
			p := attr.Callee.(*Prop)
			chain = &Call{Callee: &Prop{Obj: chain, Name: p.Name}, Args: attr.Args}
		}
		out = append(out, &ExprStmt{Value: chain})
		i = j + 1
	}
	return out
}
