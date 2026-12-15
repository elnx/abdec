package decomp

import (
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// debugLocal is the source-level name and declared type recovered for one
// local register.
type debugLocal struct {
	name string
	typ  string
}

// debugLocals maps local registers to the debug name and type that every live
// range of that register agrees on.
//
// Only stable names are recovered: a register whose debug ranges carry
// different names is reused by the compiler (or spans a scope switch), so a
// single function-entry declaration cannot represent it. Such a register keeps
// its vN placeholder. Selecting a name per program counter is deliberately not
// attempted here: the renderer emits one declaration per register at function
// entry, and a PC-sensitive name would need the declaration itself to move into
// the owning scope.
type debugLocals struct {
	byReg map[uint32]debugLocal
}

// name returns the stable debug name of local register r, or "" when the
// register has none.
func (dl *debugLocals) name(r uint32) string {
	if dl == nil {
		return ""
	}
	return dl.byReg[r].name
}

// typ returns the stable debug type of local register r, or "" when the
// register has none.
func (dl *debugLocals) typ(r uint32) string {
	if dl == nil {
		return ""
	}
	return dl.byReg[r].typ
}

// buildDebugLocals derives the stable debug name and type of every local
// register of m. Registers at or above Code.NumVRegs are argument registers and
// are left to the parameter-name handling in the renderer. reservedNames holds
// identifiers the method already refers to from its enclosing scope (module
// bindings), which a hoisted local declaration must not shadow.
func buildDebugLocals(m *abc.Method, reservedNames map[string]bool) *debugLocals {
	if m == nil || m.Code == nil || m.DebugInfo == nil || len(m.DebugInfo.Locals) == 0 {
		return nil
	}
	nv := m.Code.NumVRegs
	if nv == 0 {
		return nil
	}
	// Group the debug entries by register. Any entry whose name cannot be
	// emitted as a binding makes the whole register unusable: the skipped
	// entry may be a different variable that the compiler packed into the same
	// register.
	type binding struct {
		names map[string]bool
		types map[string]bool
		bad   bool
	}
	// The fixed part of the method's name space is checked per entry; build it
	// once so a large local table stays linear.
	params := make(map[string]bool, len(m.DebugInfo.Params))
	for _, p := range m.ParamNames() {
		if strings.TrimSpace(p) == "" {
			continue
		}
		params[sanitizeMember(p)] = true
	}
	bindings := make(map[uint32]*binding, len(m.DebugInfo.Locals))
	for _, lv := range m.DebugInfo.Locals {
		if lv.Register < 0 || uint32(lv.Register) >= nv {
			continue
		}
		r := uint32(lv.Register)
		b := bindings[r]
		if b == nil {
			b = &binding{names: map[string]bool{}, types: map[string]bool{}}
			bindings[r] = b
		}
		if strings.TrimSpace(lv.Name) == "" {
			// No name for this range; it carries no evidence either way.
			continue
		}
		name := lexDebugName(lv.Name)
		if name == "" || !debugNameSafe(m, name, params, reservedNames) {
			b.bad = true
			continue
		}
		b.names[name] = true
		if typ := sanitizeDebugType(lv.Type); typ != "" {
			b.types[typ] = true
		}
	}
	if len(bindings) == 0 {
		return nil
	}
	out := &debugLocals{byReg: make(map[uint32]debugLocal, len(bindings))}
	// Names must be unique across registers: two registers that would both be
	// declared under one name cannot both keep it, so both fall back to vN.
	counts := make(map[string]int, len(bindings))
	for _, b := range bindings {
		if len(b.names) != 1 || b.bad {
			continue
		}
		for name := range b.names {
			counts[name]++
		}
	}
	for r, b := range bindings {
		if len(b.names) != 1 || b.bad {
			continue
		}
		var name string
		for n := range b.names {
			name = n
		}
		if counts[name] != 1 {
			continue
		}
		dl := debugLocal{name: name}
		// A type is only meaningful for a stable name, and only when every
		// typed range agrees on it.
		if len(b.types) == 1 {
			for t := range b.types {
				dl.typ = t
			}
		}
		out.byReg[r] = dl
	}
	if len(out.byReg) == 0 {
		return nil
	}
	return out
}

// debugNameSafe reports whether a sanitized debug name can be emitted without
// colliding with another binding of the method. params and reservedNames hold
// the sanitized parameter and module-binding names.
func debugNameSafe(m *abc.Method, name string, params, reservedNames map[string]bool) bool {
	// A leading $ is the decompiler's own namespace for temporaries, capture
	// aliases and hidden state; the compiler also mangles its internal locals
	// this way (for example the hidden function-object register).
	if strings.HasPrefix(name, "$") {
		return false
	}
	if reservedNames[name] || params[name] {
		return false
	}
	switch name {
	case "exports", "globalThis":
		// The renderer introduces these bindings itself for module exports and
		// dynamic global access.
		return false
	}
	// A name that spells a register would shadow that register's binding.
	return !registerName(m, name)
}

// registerName reports whether name is the placeholder of a register of m, as
// in v3 or a0.
func registerName(m *abc.Method, name string) bool {
	if len(name) < 2 || m.Code == nil {
		return false
	}
	var limit uint32
	switch name[0] {
	case 'v':
		limit = m.Code.NumVRegs
	case 'a':
		limit = m.Code.NumArgs
	default:
		return false
	}
	digits := name[1:]
	if len(digits) > 1 && digits[0] == '0' {
		return false
	}
	var n uint32
	for _, c := range digits {
		if c < '0' || c > '9' {
			return false
		}
		n = n*10 + uint32(c-'0')
		if n >= limit {
			return false
		}
	}
	return true
}

// sanitizeDebugType turns one debug-info type string into a type annotation
// that is safe to render, or "" when it cannot be represented. Only qualified
// type names with generic arguments and array suffixes are accepted; VM type
// descriptors ([I, Lstd/core/String;) and other compiler-internal forms are
// rejected rather than converted, so an unsupported type falls back to any.
func sanitizeDebugType(raw string) string {
	t := strings.TrimSpace(raw)
	if t == "" || len(t) > 96 {
		return ""
	}
	p := typeParser{s: t}
	if !p.parseType() || p.i != len(t) {
		return ""
	}
	switch t {
	case "void", "never":
		// Not valid as the declared type of a let binding.
		return ""
	}
	return t
}

// typeParser recognizes `ident(.ident)*(<type(, type)*>)?([])*`.
type typeParser struct {
	s string
	i int
}

func (p *typeParser) parseType() bool {
	p.skipSpace()
	if !p.parseIdent() {
		return false
	}
	for {
		p.skipSpace()
		if p.i >= len(p.s) || p.s[p.i] != '.' {
			break
		}
		p.i++
		p.skipSpace()
		if !p.parseIdent() {
			return false
		}
	}
	if p.i < len(p.s) && p.s[p.i] == '<' {
		p.i++
		for {
			if !p.parseType() {
				return false
			}
			p.skipSpace()
			if p.i < len(p.s) && p.s[p.i] == ',' {
				p.i++
				continue
			}
			break
		}
		if p.i >= len(p.s) || p.s[p.i] != '>' {
			return false
		}
		p.i++
	}
	for p.i+1 < len(p.s) && p.s[p.i] == '[' && p.s[p.i+1] == ']' {
		p.i += 2
	}
	return true
}

func (p *typeParser) parseIdent() bool {
	start := p.i
	for p.i < len(p.s) {
		c := p.s[p.i]
		if c == '_' || c == '$' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' {
			p.i++
			continue
		}
		break
	}
	if p.i == start {
		return false
	}
	if c := p.s[start]; c >= '0' && c <= '9' {
		return false
	}
	ident := p.s[start:p.i]
	if isReservedWord(ident) && !typeKeyword[ident] {
		return false
	}
	return true
}

func (p *typeParser) skipSpace() {
	for p.i < len(p.s) && p.s[p.i] == ' ' {
		p.i++
	}
}

// typeKeyword lists the reserved words that are still valid type annotations.
var typeKeyword = map[string]bool{
	"any": true, "bigint": true, "boolean": true, "never": true,
	"null": true, "number": true, "object": true, "string": true,
	"symbol": true, "undefined": true, "unknown": true, "void": true,
}
