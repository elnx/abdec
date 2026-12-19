package decomp

import (
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// debugLocal is the source-level name and declared type recovered for one
// local register.
type debugLocal struct {
	name string
	typ  string
}

// debugRange is one debug-info live range of a register. Ranges of the same
// register may carry different source names when the compiler reuses the
// register for disjoint locals (for example an object local followed by the
// catch binding).
type debugRange struct {
	name  string
	typ   string
	start uint32
	end   uint32
}

// debugNameKeyBase marks synthetic identifiers stored in dctx.used to record a
// debug local name that was referenced without a stable register binding. The
// key space is disjoint from register indices, and storing names in d.used
// keeps every existing probe/snapshot/rollback copy working unchanged.
const debugNameKeyBase uint32 = 0x80000000

type debugNameInfo struct {
	name string
	typ  string
}

// debugLocals maps local registers to the debug name and type that every live
// range of that register agrees on, plus per-PC ranges for registers that are
// reused by different source variables in disjoint ranges.
//
// Two views are kept on purpose. name/typ expose only a register-wide stable
// name, which is what branch and loop materialization can use wherever the
// current program counter is not a single instruction. nameAt/typAt resolve
// the active source binding at one instruction offset, so a reused register
// does not lose both names and compiler scratch use outside a local's range is
// not mistaken for a write to the source local.
type debugLocals struct {
	byReg   map[uint32]debugLocal
	ranges  map[uint32][]debugRange
	nameIDs map[string]uint32
	byID    []debugNameInfo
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

// nameAt returns the debug name active for register r at bytecode offset pc.
// An overlapping range with a disagreeing name is ambiguous and yields "".
func (dl *debugLocals) nameAt(r uint32, pc uint32) string {
	if dl == nil {
		return ""
	}
	ranges := dl.ranges[r]
	if len(ranges) == 0 {
		return ""
	}
	local := ""
	for _, rg := range ranges {
		if pc < rg.start || rg.end != 0 && pc >= rg.end {
			continue
		}
		if local != "" && local != rg.name {
			return ""
		}
		local = rg.name
	}
	return local
}

// typAt returns the debug type active for register r at bytecode offset pc.
func (dl *debugLocals) typAt(r uint32, pc uint32) string {
	if dl == nil {
		return ""
	}
	name := dl.nameAt(r, pc)
	if name == "" {
		return ""
	}
	typ := ""
	for _, rg := range dl.ranges[r] {
		if rg.name != name || pc < rg.start || rg.end != 0 && pc >= rg.end {
			continue
		}
		if rg.typ == "" {
			continue
		}
		if typ != "" && typ != rg.typ {
			return ""
		}
		typ = rg.typ
	}
	return typ
}

// keyForName returns the synthetic d.used key for a debug name, if the name
// was recovered by this method.
func (dl *debugLocals) keyForName(name string) (uint32, bool) {
	if dl == nil || name == "" {
		return 0, false
	}
	id, ok := dl.nameIDs[name]
	if !ok || id >= debugNameKeyBase {
		return 0, false
	}
	return debugNameKeyBase | id, true
}

// infoForKey maps a synthetic d.used key back to its source name and type.
func (dl *debugLocals) infoForKey(key uint32) (debugNameInfo, bool) {
	if dl == nil || key&debugNameKeyBase == 0 {
		return debugNameInfo{}, false
	}
	id := key &^ debugNameKeyBase
	if uint64(id) >= uint64(len(dl.byID)) {
		return debugNameInfo{}, false
	}
	return dl.byID[id], true
}

// buildDebugLocals derives the stable debug name and type of every local
// register of m, plus the per-PC range view used to recover names across
// register reuse. Registers at or above Code.NumVRegs are argument registers
// and are left to the parameter-name handling in the renderer. reservedNames
// holds identifiers the method already refers to from its enclosing scope
// (module bindings), which a hoisted local declaration must not shadow.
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
		entries []debugRange
		names   map[string]bool
		types   map[string]bool
		bad     bool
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
		typ := sanitizeDebugType(lv.Type)
		if typ != "" {
			b.types[typ] = true
		}
		b.entries = append(b.entries, debugRange{
			name:  name,
			typ:   typ,
			start: lv.StartPC,
			end:   lv.EndPC,
		})
	}
	if len(bindings) == 0 {
		return nil
	}
	out := &debugLocals{
		byReg:   make(map[uint32]debugLocal, len(bindings)),
		ranges:  make(map[uint32][]debugRange, len(bindings)),
		nameIDs: map[string]uint32{},
	}
	// A source name may appear on two registers only when their live ranges
	// do not overlap (for example two block-scoped declarations with the same
	// name in sequential try blocks). Overlapping ranges from different
	// registers are ambiguous and both fall back to placeholders.
	type rangedName struct {
		reg uint32
		rg  debugRange
	}
	byName := map[string][]rangedName{}
	for r, b := range bindings {
		if b.bad {
			continue
		}
		for _, rg := range b.entries {
			byName[rg.name] = append(byName[rg.name], rangedName{reg: r, rg: rg})
		}
	}
	conflict := map[string]bool{}
	for name, list := range byName {
		for i := range list {
			a := list[i]
			for j := i + 1; j < len(list); j++ {
				b := list[j]
				if a.reg == b.reg {
					continue
				}
				aBeforeBEnd := a.rg.end == 0 || b.rg.start < a.rg.end
				bBeforeAEnd := b.rg.end == 0 || a.rg.start < b.rg.end
				if aBeforeBEnd && bBeforeAEnd {
					conflict[name] = true
				}
			}
		}
	}
	// Collect the per-name type once so hoisted declarations carry it.
	typeTypes := map[string]map[string]bool{}
	for r, b := range bindings {
		if b.bad {
			continue
		}
		for _, rg := range b.entries {
			if conflict[rg.name] {
				continue
			}
			out.ranges[r] = append(out.ranges[r], rg)
			if typeTypes[rg.name] == nil {
				typeTypes[rg.name] = map[string]bool{}
			}
			if rg.typ != "" {
				typeTypes[rg.name][rg.typ] = true
			}
		}
		if len(b.names) != 1 || b.bad {
			continue
		}
		var name string
		for n := range b.names {
			name = n
		}
		if conflict[name] {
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
	names := make([]string, 0, len(typeTypes))
	for name := range typeTypes {
		names = append(names, name)
	}
	sort.Strings(names)
	for i, name := range names {
		typ := ""
		if len(typeTypes[name]) == 1 {
			for t := range typeTypes[name] {
				typ = t
			}
		}
		out.nameIDs[name] = uint32(i)
		out.byID = append(out.byID, debugNameInfo{name: name, typ: typ})
	}
	if len(out.byReg) == 0 && len(out.ranges) == 0 {
		return nil
	}
	return out
}

// argLocalParam is one source parameter name and optional type recovered from
// the debug local variable table.
type argLocalParam struct {
	name string
	typ  string
}

// hiddenArgCount returns the number of compiler-generated leading arguments in
// a method's argument register layout. Modern ArkTS methods reserve three:
// register 0 is the function object, 1 the new target and 2 the receiver, so
// source parameters start at register 3. Synthetic small fixtures have none.
func hiddenArgCount(m *abc.Method, n int) int {
	if n < 3 {
		return 0
	}
	return 3
}

// debugHiddenBase strips a leading compiler type-code digit prefix (for
// example 4funcObj, 0newTarget, 0this) from a debug local name.
func debugHiddenBase(raw string) string {
	return strings.TrimLeft(strings.TrimSpace(raw), "0123456789")
}

// isDebugHiddenArgName reports whether a debug local names one of the hidden
// leading arguments (function object, new target or receiver), with or without
// a leading type-code digit.
func isDebugHiddenArgName(raw string) bool {
	switch debugHiddenBase(raw) {
	case "funcObj", "newTarget", "this":
		return true
	}
	return false
}

// isSyntheticParamName reports whether a debug argument name is compiler
// scaffolding for an ArkTS builder lambda or template constructor rather than
// a source parameter.
func isSyntheticParamName(m *abc.Method, raw string) bool {
	name := strings.TrimSpace(raw)
	if methodIsLambda(m) {
		switch name {
		case "elmtId", "isInitialRender", "paramsLambda", "__localStorage", "extraInfo", "parent":
			return true
		}
	}
	if m != nil && m.IsConstructor() {
		switch name {
		case "__localStorage", "elmtId", "paramsLambda", "extraInfo":
			return true
		}
	}
	return false
}

// debugArgNameEvidence reports whether debug info carries any source-name
// evidence for the method's user argument registers [hidden, NumArgs).
// Parameter names in DebugInfo.Params and any non-empty local naming an
// argument register count, even when the names are ambiguous, synthetic,
// partial or invalid: those cases must fail closed instead of being replaced
// by synthesized parameter names.
func debugArgNameEvidence(m *abc.Method, hidden int) bool {
	if m == nil || m.Code == nil || m.DebugInfo == nil {
		return false
	}
	n := int(m.Code.NumArgs)
	if hidden < 0 {
		hidden = 0
	}
	if hidden > n {
		hidden = n
	}
	for _, p := range m.DebugInfo.Params {
		if !isCompilerArgPlaceholder(m, p) && strings.TrimSpace(p) != "" {
			return true
		}
	}
	for _, lv := range m.DebugInfo.Locals {
		reg := int(lv.Register)
		if reg < hidden || reg >= n {
			continue
		}
		if !isCompilerArgPlaceholder(m, lv.Name) && strings.TrimSpace(lv.Name) != "" {
			return true
		}
	}
	return false
}

// isCompilerArgPlaceholder reports whether a debug argument name is only a
// compiler register label (a3, v2), a hidden ABI slot (funcObj/newTarget/this)
// or an internal $-prefixed binding, rather than a source parameter name.
// Those labels are either rejected or translated by the emitter and do not
// collide with synthesized parameter names.
func isCompilerArgPlaceholder(m *abc.Method, raw string) bool {
	name := strings.TrimSpace(raw)
	if name == "" {
		return true
	}
	if isArgVarName(name) || isRegisterName(name) || registerName(m, name) {
		return true
	}
	if isDebugHiddenArgName(name) || strings.HasPrefix(name, "$") {
		return true
	}
	return false
}

// readArgLocals recovers source parameter names and types for the argument
// registers [hidden, NumArgs) from DebugInfo.Locals. It is live-range aware:
// split ranges that agree on one name merge, while a register that carries
// multiple names (including disjoint reuse), an invalid/hidden/reserved name,
// or a name colliding with reserved or another parameter is rejected. ok is
// false when any source register cannot be named safely.
func readArgLocals(m *abc.Method, hidden int, reserved map[string]bool) ([]argLocalParam, bool) {
	if m == nil || m.Code == nil {
		return nil, false
	}
	n := int(m.Code.NumArgs)
	if hidden < 0 || hidden > n {
		return nil, false
	}
	count := n - hidden
	if count == 0 {
		return []argLocalParam{}, true
	}
	if m.DebugInfo == nil {
		return nil, false
	}
	type regBinding struct {
		names map[string]bool
		types map[string]bool
		bad   bool
	}
	bindings := make([]*regBinding, count)
	for _, lv := range m.DebugInfo.Locals {
		r := int(lv.Register)
		if r < hidden || r >= n {
			continue
		}
		raw := strings.TrimSpace(lv.Name)
		if raw == "" {
			continue
		}
		idx := r - hidden
		b := bindings[idx]
		if b == nil {
			b = &regBinding{names: map[string]bool{}, types: map[string]bool{}}
			bindings[idx] = b
		}
		if b.bad {
			continue
		}
		if isDebugHiddenArgName(raw) || isSyntheticParamName(m, raw) {
			b.bad = true
			continue
		}
		name := raw
		if !validIdent(name) || strings.HasPrefix(name, "$") || isReservedWord(name) ||
			name == "args" || name == "arguments" || name == "exports" || name == "globalThis" ||
			registerName(m, name) || (reserved != nil && reserved[name]) {
			b.bad = true
			continue
		}
		b.names[name] = true
		if len(b.names) > 1 {
			// Disjoint or overlapping reuse of one register by different
			// source variables is ambiguous for a single parameter slot.
			b.bad = true
			continue
		}
		if typ := sanitizeDebugType(lv.Type); typ != "" {
			b.types[typ] = true
		}
	}
	out := make([]argLocalParam, count)
	used := make(map[string]bool, count)
	for i := range count {
		b := bindings[i]
		if b == nil || b.bad || len(b.names) != 1 {
			return nil, false
		}
		var name string
		for candidate := range b.names {
			name = candidate
		}
		if used[name] {
			return nil, false
		}
		used[name] = true
		typ := ""
		if len(b.types) == 1 {
			for candidate := range b.types {
				typ = candidate
			}
		}
		out[i] = argLocalParam{name: name, typ: typ}
	}
	return out, true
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
