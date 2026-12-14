package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/isa"
)

// lexResolver resolves captured lexical slots for one method being decompiled.
// It reads the immutable class closure graph, consults the method's own hole
// guards and, when a recovered name would collide with a binding of the target
// method, allocates a deterministic safe alias.
type lexResolver struct {
	d *dctx
}

func (d *dctx) lexResolver() *lexResolver { return &lexResolver{d: d} }

// lexBinding is one resolved lexical slot. alias marks a generated capture
// name that must be declared in the target method.
type lexBinding struct {
	name  string
	alias bool
}

// lexAliasKey identifies the runtime slot an alias stands for. captured marks
// a slot of the method's captured chain (level is the chain level); otherwise
// env is the target method's own environment stack index.
type lexAliasKey struct {
	captured bool
	level    int
	env      int
	slot     int
}

// captureBinding resolves the captured environment slot at stack index idx and
// slot. idx <= 0 addresses the captured chain; positive indexes are the
// method's own lexical environments. A non-colliding captured name is used
// directly, then a non-colliding hole-guard name, then a safe alias for the
// original recovered name.
func (r *lexResolver) captureBinding(idx, slot int, in *isa.Inst) (lexBinding, bool) {
	if r == nil || r.d == nil || r.d.m == nil || r.d.m.Code == nil {
		return lexBinding{}, false
	}
	raw := ""
	key := lexAliasKey{}
	if idx <= 0 {
		level := -idx
		key = lexAliasKey{captured: true, level: level, slot: slot}
		if graph := r.d.closureGraph(); graph != nil {
			if chain := graph.captures[r.d.m.ID]; chain != nil && level < len(chain.levels) {
				raw = chain.levels[level][slot]
			}
		}
	} else {
		key = lexAliasKey{env: idx, slot: slot}
	}
	guard := ""
	if in != nil {
		if name := r.d.lexSlotGuardName(in); lexSourceName(name) {
			guard = name
		}
	}
	if raw != "" && !r.d.lexNameCollides(raw) {
		return lexBinding{name: raw}, true
	}
	if guard != "" && !r.d.lexNameCollides(guard) {
		return lexBinding{name: guard}, true
	}
	origin := raw
	if !lexSourceName(raw) && guard != "" {
		origin = guard
	}
	if origin == "" {
		return lexBinding{}, false
	}
	return lexBinding{name: r.alias(origin, key), alias: true}, true
}

// alias allocates a deterministic safe identifier for a recovered capture
// name. The name encodes the original value and, except for the common
// level-0 slot-0 case, the slot identity so distinct slots never merge. Any
// remaining collision with the target namespace adds a numeric suffix.
func (r *lexResolver) alias(origin string, key lexAliasKey) string {
	base := lexAliasBase(origin, key)
	name := base
	for n := 2; !r.aliasAvailable(name); n++ {
		name = fmt.Sprintf("%s_%d", base, n)
	}
	return name
}

func (r *lexResolver) aliasAvailable(name string) bool {
	d := r.d
	if d == nil || d.m == nil || d.m.Code == nil {
		return false
	}
	if !lexUsableName(name) || d.lexStaticNameCollides(name) {
		return false
	}
	// A capture alias registers both need and decls (unlike locals, module
	// placeholders or unknown $lex slots). Reusing it here keeps repeated reads
	// of the same deterministic slot stable without extra resolver state.
	if d.decls[name] && d.need[name] {
		return true
	}
	return !d.decls[name] && !d.need[name]
}

func lexAliasBase(origin string, key lexAliasKey) string {
	token := lexAliasToken(origin)
	if key.captured {
		if key.level == 0 && key.slot == 0 {
			return "$capture_" + token
		}
		return fmt.Sprintf("$capture_%s_l%ds%d", token, key.level, key.slot)
	}
	return fmt.Sprintf("$capture_%s_e%ds%d", token, key.env, key.slot)
}

// lexAliasToken encodes origin into identifier characters without producing an
// underscore, so separators in the alias base are unambiguous.
func lexAliasToken(origin string) string {
	var b strings.Builder
	for _, r := range origin {
		switch {
		case r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9':
			b.WriteRune(r)
		case r == '_':
			b.WriteString("$d")
		case r == '$':
			b.WriteString("$s")
		default:
			fmt.Fprintf(&b, "$x%x", r)
		}
	}
	if b.Len() == 0 {
		return "value"
	}
	return b.String()
}

// lexSourceName reports whether s is a usable source-level binding name from
// bytecode or module metadata. "args" and "arguments" remain usable here and
// are converted to aliases by lexNameCollides for the target method.
func lexSourceName(s string) bool {
	return validIdent(s) && !isReservedWord(s)
}

// lexUsableName reports whether name can be emitted as a free capture binding
// in a decompiled method. Reserved words, this, arguments and args would bind
// to the target method's own identifiers instead of the captured value.
func lexUsableName(name string) bool {
	return lexSourceName(name) && name != "args" && name != "arguments"
}

// lexNameCollides reports whether a recovered lexical name cannot be emitted in
// the method being decompiled because the method itself already binds that name
// to a register, argument, debug local, declaration or needed symbol. Emitting
// it would bind to the wrong value (and an argument name would later be
// rewritten to this).
func (d *dctx) lexNameCollides(name string) bool {
	if name == "" {
		return false
	}
	if d.m == nil || d.m.Code == nil {
		return true
	}
	if !lexUsableName(name) {
		return true
	}
	if d.lexStaticNameCollides(name) {
		return true
	}
	for _, e := range d.env.reg {
		if isVar(e, name) {
			return true
		}
	}
	return d.decls[name] || d.need[name]
}

// lexStaticNameCollides checks the target method's fixed name space: every
// register/argument name, source parameter name and debug local name.
func (d *dctx) lexStaticNameCollides(name string) bool {
	if d.m == nil || d.m.Code == nil {
		return true
	}
	m := d.m
	regs := m.Code.NumVRegs + m.Code.NumArgs
	for r := range regs {
		if regName(m, r) == name {
			return true
		}
	}
	for _, p := range m.ParamNames() {
		if strings.TrimSpace(p) == "" {
			continue
		}
		if p == name || sanitizeMember(p) == name {
			return true
		}
	}
	if m.DebugInfo != nil {
		for _, lv := range m.DebugInfo.Locals {
			if lv.Name == "" {
				continue
			}
			if lv.Name == name || sanitizeMember(lv.Name) == name {
				return true
			}
		}
	}
	return false
}
