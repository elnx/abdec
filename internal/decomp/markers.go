package decomp

import "strings"

// ProtocolKind identifies a compiler iterator setup helper. Each kind keeps the
// historical helper spelling in the rendered source.
type ProtocolKind int

const (
	// ProtocolIterator is the getiterator lowering used by for-of loops.
	ProtocolIterator ProtocolKind = iota
	// ProtocolPropIterator is the getpropiterator setup used by for-in loops.
	ProtocolPropIterator
)

// name returns the lowercase intrinsic name of the kind. Recognizers compare
// protocol calls against these canonical names.
func (k ProtocolKind) name() string {
	switch k {
	case ProtocolPropIterator:
		return "getpropiterator"
	}
	return "getiterator"
}

// ProtocolExpr is a typed compiler iterator setup call:
//
//	getiterator(<target>, 0)   ProtocolIterator, variant 0
//	getIterator(<target>)      ProtocolIterator, any other variant
//	getpropiterator(<target>)  ProtocolPropIterator
//
// Variant records the lowering variant the instruction carried; only the
// synchronous getiterator variant (0) is a for-of setup, the other variants stay
// a readable helper name. write reproduces the exact text earlier producers
// emitted, so rendered output never depends on recovery recognizing the marker.
type ProtocolExpr struct {
	Kind    ProtocolKind
	Target  Expr
	Variant int
}

func (p *ProtocolExpr) prec() int { return int(precAtom) }

func (p *ProtocolExpr) write(b *strings.Builder, _ int) {
	switch p.Kind {
	case ProtocolPropIterator:
		b.WriteString("getpropiterator(")
		writeChild(b, p.Target, 0)
		b.WriteByte(')')
	default:
		// The zero kind is the synchronous getiterator lowering.
		if p.Variant == 0 {
			b.WriteString("getiterator(")
			writeChild(b, p.Target, 0)
			b.WriteString(", 0)")
			return
		}
		b.WriteString("getIterator(")
		writeChild(b, p.Target, 0)
		b.WriteByte(')')
	}
}

// args returns the helper argument text recognition compares against. It
// mirrors the rendered call, so typed markers and parsed legacy text agree.
func (p *ProtocolExpr) args() []string {
	target := strings.TrimSpace(exprString(p.Target))
	// A missing target renders as "undefined"; recognition rejects it through
	// its own non-empty checks.
	if p.Kind == ProtocolPropIterator || p.Variant != 0 {
		return []string{target}
	}
	return []string{target, "0"}
}

// asProtocolExpr normalizes e to a typed protocol setup marker. A marker is
// returned as is. Legacy Raw helper text is parsed into the same typed shape so
// recognizers work for every producer; text outside the canonical shapes is
// rejected so the raw call parser keeps handling it unchanged.
func asProtocolExpr(e Expr) (*ProtocolExpr, bool) {
	if p, ok := e.(*ProtocolExpr); ok {
		return p, true
	}
	raw, ok := e.(*Raw)
	if !ok {
		return nil, false
	}
	return protocolExprFromText(raw.Text)
}

// protocolExprFromText parses the canonical legacy helper spellings into a
// marker. Arity and variant must be representable; anything else is rejected.
func protocolExprFromText(text string) (*ProtocolExpr, bool) {
	for _, kind := range []ProtocolKind{ProtocolIterator, ProtocolPropIterator} {
		for _, alias := range forOfRawNames(kind.name()) {
			args, ok := protocolCallTextArgs(text, alias)
			if !ok {
				continue
			}
			switch {
			case kind == ProtocolPropIterator:
				if len(args) != 1 || !forOfArgIsExpr(args[0]) {
					return nil, false
				}
				return &ProtocolExpr{
					Kind:   kind,
					Target: &Raw{Text: strings.TrimSpace(args[0])},
				}, true
			case len(args) == 1 && forOfArgIsExpr(args[0]):
				// One argument is the readable form other variants emit.
				return &ProtocolExpr{
					Kind:    kind,
					Target:  &Raw{Text: strings.TrimSpace(args[0])},
					Variant: 1,
				}, true
			case len(args) == 2 && args[1] == "0" && forOfArgIsExpr(args[0]):
				return &ProtocolExpr{
					Kind:   kind,
					Target: &Raw{Text: strings.TrimSpace(args[0])},
				}, true
			}
			return nil, false
		}
	}
	return nil, false
}

// protocolCallTextArgs splits the argument list of text when it is a call to
// alias. An empty call has no arguments.
func protocolCallTextArgs(text, alias string) ([]string, bool) {
	prefix := alias + "("
	if !strings.HasPrefix(text, prefix) || !strings.HasSuffix(text, ")") {
		return nil, false
	}
	inner := text[len(prefix) : len(text)-1]
	if strings.TrimSpace(inner) == "" {
		return nil, true
	}
	return forOfSplitArgs(inner), true
}
