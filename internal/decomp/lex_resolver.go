package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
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
// method's own lexical environments. Strong source names are used directly,
// followed by hole guards, property hints, and fallback register origins; a
// colliding or generic name becomes a safe alias. A slot known to have been
// assigned without any recoverable name gets an explicit slot-identified
// capture alias.
func (r *lexResolver) captureBinding(idx, slot int, in *isa.Inst) (lexBinding, bool) {
	if r == nil || r.d == nil || r.d.m == nil || r.d.m.Code == nil {
		return lexBinding{}, false
	}
	// The linear lexical stack can drift after a branch-local newlexenv and
	// poplexenv (for example a loop body that creates a frame for a captured
	// loop variable). Consult the CFG-aware own depth first so a read that
	// addresses the method's own live frame still resolves to its stored slot
	// instead of falling through to a capture alias built from the hole guard.
	if binding, ok := r.ownEnvBinding(slot, in); ok {
		return binding, true
	}
	if binding, ok := r.resolveCaptureBinding(idx, slot, in); ok {
		return binding, true
	}
	// When the bytecode level and the control-flow-aware own depth agree on a
	// different captured level, retry that deterministic slot instead of
	// leaving an explicit placeholder.
	if level, ok := r.lexEnvFlowCapturedLevel(idx, in); ok {
		if binding, ok := r.resolveCaptureBinding(-level, slot, in); ok {
			return binding, true
		}
	}
	return lexBinding{}, false
}

// ownEnvBinding resolves a read from the target method's own lexical
// environment when the decompiler's linear environment stack lost the frame
// around branch-local scopes. The slot provenance comes from a CFG-aware
// simulation of the target bytecode itself.
func (r *lexResolver) ownEnvBinding(slot int, in *isa.Inst) (lexBinding, bool) {
	if r == nil || r.d == nil || r.d.m == nil || r.d.m.Code == nil || in == nil || in.Insn == nil {
		return lexBinding{}, false
	}
	if baseMnemonic(in.Insn.Mnemonic) != "ldlexvar" {
		return lexBinding{}, false
	}
	imm := immsOf(in)
	if len(imm) < 2 {
		return lexBinding{}, false
	}
	level := int(imm[0].U)
	depth, ok := lexUniqueOwnDepth(r.d.m, in.Offset)
	if !ok || level >= depth {
		return lexBinding{}, false
	}
	result, ok := lexOwnSlotResults(r.d.f, r.d.m)[in.Offset]
	if !ok {
		return lexBinding{}, false
	}
	key := lexAliasKey{env: depth - 1 - level, slot: slot}
	raw := result.name
	rawGeneric := result.flags&lexNameGeneric != 0
	rawWeak := result.flags&lexNameWeak != 0
	rawUsable := raw != "" && lexSourceName(raw)
	guard := ""
	if in != nil {
		name := r.d.lexSlotGuardName(in)
		if !lexSourceName(name) {
			name = r.d.lexExtendedGuardName(in)
		}
		if lexSourceName(name) {
			guard = name
		}
	}
	ownNameOK := func(name string) bool {
		return !r.d.lexNameCollides(name) || r.d.decls[name] || r.d.need[name] || isMethodArgName(r.d.m, name)
	}
	ownUserArg := func(name string) bool {
		if !isArgVarName(name) || r.d.m == nil || r.d.m.Code == nil {
			return false
		}
		n := int(r.d.m.Code.NumArgs)
		i, ok := argIndex(name, n)
		return ok && i >= hiddenArgCount(r.d.m, n)
	}
	if raw != "" && rawGeneric && ownUserArg(raw) {
		return lexBinding{name: raw}, true
	}
	if raw != "" && !rawGeneric && !rawWeak && ownNameOK(raw) {
		return lexBinding{name: raw}, true
	}
	if guard != "" && ownNameOK(guard) {
		return lexBinding{name: guard}, true
	}
	if raw != "" && !rawGeneric && rawWeak && ownNameOK(raw) {
		return lexBinding{name: raw}, true
	}
	if raw != "" && !rawGeneric && !r.d.lexNameCollides(raw) {
		return lexBinding{name: raw}, true
	}
	origin := ""
	switch {
	case rawUsable && !rawGeneric && !rawWeak:
		origin = raw
	case guard != "":
		origin = guard
	case rawUsable:
		origin = raw
	}
	if origin != "" {
		return lexBinding{name: r.alias(origin, key), alias: true}, true
	}
	if result.seen {
		return lexBinding{name: r.unknownAlias(key), alias: true}, true
	}
	return lexBinding{}, false
}

// capturedOriginCellAlias returns the deterministic cell name the defining
// method renders for the captured slot at the given chain level. Reusing that
// own-cell alias lets a nested closure reference the defining cell directly
// (and preserves writes to a mutable cell) instead of inventing a separate
// level-keyed alias that no enclosing method declares.
func (r *lexResolver) capturedOriginCellAlias(level, slot int, in *isa.Inst) (string, bool) {
	if r == nil || r.d == nil || r.d.f == nil || r.d.m == nil || level < 0 {
		return "", false
	}
	graph := r.d.closureGraph()
	if graph == nil {
		return "", false
	}
	chain := graph.captures[r.d.m.ID]
	if chain == nil || level >= len(chain.levels) || level >= len(chain.origins) {
		return "", false
	}
	origin := chain.origins[level]
	if !origin.valid || origin.env < 0 {
		return "", false
	}
	c := r.d.f.ClassAt(r.d.m.ClassID)
	if c == nil {
		return "", false
	}
	om := methodByIDIn(c, origin.method)
	if om == nil || om.Code == nil {
		return "", false
	}
	legacy := methodHasCapturedOwnLocals(r.d.f, om)
	raw := chain.levels[level][slot]
	rawGeneric := chain.isGeneric(level, slot)
	touched := chain.seenAt(level, slot)
	envIdx := origin.env
	if legacy {
		// Legacy env frames keep the captured base frame at index 0, so the
		// method's own frames start at index 1.
		envIdx++
	}
	key := lexAliasKey{env: envIdx, slot: slot}
	if raw == "" {
		if !touched || legacy {
			return "", false
		}
		return fmt.Sprintf("$capture_value_e%ds%d", key.env, key.slot), true
	}
	if !lexSourceName(raw) || raw == "this" || raw == "args" || raw == "arguments" || strings.HasPrefix(raw, "$") {
		return "", false
	}
	// The defining method only falls back to an alias when its own slot name
	// collides with its fixed namespace or is a generic register origin.
	// Otherwise the source name itself is visible at the call site.
	if !rawGeneric && !methodStaticNameCollides(om, raw) {
		return "", false
	}
	return lexAliasBase(raw, key), true
}

// resolveCaptureBinding performs one capture lookup for a concrete stack index.
func (r *lexResolver) resolveCaptureBinding(idx, slot int, in *isa.Inst) (lexBinding, bool) {
	raw := ""
	rawGeneric := false
	rawWeak := false
	touched := false
	key := lexAliasKey{}
	frameOrigin := lexFrameOrigin{}
	if idx <= 0 {
		level := -idx
		key = lexAliasKey{captured: true, level: level, slot: slot}
		if graph := r.d.closureGraph(); graph != nil {
			if chain := graph.captures[r.d.m.ID]; chain != nil && level < len(chain.levels) {
				raw = chain.levels[level][slot]
				rawGeneric = chain.isGeneric(level, slot)
				rawWeak = chain.isWeak(level, slot)
				touched = chain.seenAt(level, slot)
				if level < len(chain.origins) {
					frameOrigin = chain.origins[level]
				}
			}
		}
	} else {
		key = lexAliasKey{env: idx, slot: slot}
	}
	if idx <= 0 && (raw == "this" || (raw == "a2" && rawGeneric)) &&
		r.capturedReceiverAllowed(frameOrigin, slot, in) {
		return lexBinding{name: "this"}, true
	}
	guard := ""
	if in != nil {
		name := r.d.lexSlotGuardName(in)
		if !lexSourceName(name) {
			name = r.d.lexExtendedGuardName(in)
		}
		if lexSourceName(name) {
			guard = name
		}
	}
	rawUsable := raw != "" && lexSourceName(raw)
	guardUsable := guard != "" && lexSourceName(guard)
	// A non-generic source name can be emitted directly when it does not
	// collide. Hole guards and property-derived hints sit between a strong
	// source name and a bare fallback register origin.
	if raw != "" && !rawGeneric && !rawWeak && !r.d.lexNameCollides(raw) {
		return lexBinding{name: raw}, true
	}
	if guardUsable && !r.d.lexNameCollides(guard) {
		return lexBinding{name: guard}, true
	}
	if raw != "" && !rawGeneric && rawWeak && !r.d.lexNameCollides(raw) {
		return lexBinding{name: raw}, true
	}
	if raw != "" && !(rawGeneric && lexGenericTempName(raw)) && !r.d.lexNameCollides(raw) {
		return lexBinding{name: raw}, true
	}
	origin := ""
	// Prefer meaningful provenance (source-level raw name or hole guard) over
	// a property guess or generic register origin when choosing the alias.
	switch {
	case rawUsable && !rawGeneric && !rawWeak:
		origin = raw
	case guardUsable:
		origin = guard
	case rawUsable && !rawGeneric:
		origin = raw
	case raw != "":
		origin = raw
	}
	if key.captured {
		if cell, ok := r.capturedOriginCellAlias(key.level, slot, in); ok && r.aliasAvailable(cell) {
			return lexBinding{name: cell, alias: true}, true
		}
	}
	if origin == "" {
		if key.captured && touched {
			return lexBinding{name: r.unknownAlias(key), alias: true}, true
		}
		return lexBinding{}, false
	}
	return lexBinding{name: r.alias(origin, key), alias: true}, true
}

// capturedReceiverAllowed reports whether a captured receiver slot from origin
// may be rendered as this in the target method. It requires both methods to be
// instance methods in the same class-group domain and the slot to stay
// read-only, so nested classes and mutable cells fail closed.
func (r *lexResolver) capturedReceiverAllowed(origin lexFrameOrigin, slot int, in *isa.Inst) bool {
	if r == nil || r.d == nil || r.d.f == nil || r.d.m == nil {
		return false
	}
	if in == nil || in.Insn == nil || baseMnemonic(in.Insn.Mnemonic) != "ldlexvar" {
		return false
	}
	if !origin.valid {
		return false
	}
	m := r.d.m
	if !lexMethodHasThisReceiver(m) {
		return false
	}
	c := r.d.f.ClassAt(m.ClassID)
	if c == nil {
		return false
	}
	om := methodByIDIn(c, origin.method)
	if om == nil || !lexMethodHasThisReceiver(om) {
		return false
	}
	mg, og := methodGroupKey(m.Name), methodGroupKey(om.Name)
	if mg != "" || og != "" {
		if mg == "" || mg != og {
			return false
		}
	} else if om.ClassID != m.ClassID {
		return false
	}
	if graph := r.d.closureGraph(); graph != nil {
		key := lexOwnSlotKey{method: origin.method, off: origin.off, slot: slot}
		if graph.writtenSlots[key] {
			return false
		}
	}
	return true
}

// lexMethodHasThisReceiver reports whether m is rendered as an instance class
// method (or a lambda nested in one) whose receiver argument a2 is this.
// Top-level module functions/lambdas, enums and skipped helpers fail closed.
func lexMethodHasThisReceiver(m *abc.Method) bool {
	if m == nil || m.Code == nil || m.Code.NumArgs < 3 {
		return false
	}
	if isTopLevelModuleMethod(m) || strings.HasPrefix(m.Name, "#*") {
		return false
	}
	switch parseModuleMethod(m).kind {
	case moduleMethodTopNamed, moduleMethodTopAnon, moduleMethodEnum, moduleMethodSkipped:
		return false
	case moduleMethodGroupMethod, moduleMethodGroupCtor:
		return hiddenArgCount(m, int(m.Code.NumArgs)) == 3
	}
	if m.IsStatic() {
		return false
	}
	return hiddenArgCount(m, int(m.Code.NumArgs)) == 3
}

// lexExtendedGuardName looks farther than lexGuardNameAfter for a hole guard
// when the bytecode between a read and its guard is only register transport.
// Async state machine blocks save and restore several registers after a
// lexical read, pushing the guard past the short window; crossing only
// mov/sta/nop keeps the association exact because those instructions neither
// change the accumulator nor touch another lexical environment.
func (d *dctx) lexExtendedGuardName(in *isa.Inst) string {
	if d == nil || d.f == nil || d.m == nil || d.m.Code == nil || d.cfg == nil || in == nil || in.Insn == nil {
		return ""
	}
	return lexGuardNameExtended(d.f, d.m, d.cfg, in.Offset)
}

func lexGuardNameExtended(f *abc.File, m *abc.Method, c *cfg, off int) string {
	if f == nil || m == nil || c == nil {
		return ""
	}
	lo, hi := 0, len(c.blocks)
	for lo < hi {
		mid := (lo + hi) / 2
		if c.blocks[mid].start <= off {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	bi := lo - 1
	if bi < 0 || off >= c.blocks[bi].end {
		return ""
	}
	blk := c.blocks[bi]
	at := -1
	for i := range blk.insts {
		if blk.insts[i].Offset == off {
			at = i
			break
		}
	}
	if at < 0 {
		return ""
	}
	const maxTransport = 32
	for i, n := at+1, 0; i < len(blk.insts) && n < maxTransport; i, n = i+1, n+1 {
		next := &blk.insts[i]
		if next.Insn == nil {
			return ""
		}
		mn := baseMnemonic(next.Insn.Mnemonic)
		if mn == "throw.undefinedifholewithname" {
			return stringOperand(f, m, next)
		}
		switch mn {
		case "mov", "sta", "nop":
			continue
		}
		return ""
	}
	return ""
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

// unknownAlias allocates an explicit capture identifier for a slot whose value
// was assigned but whose source binding name is not recoverable. The slot
// identity is always part of the name so different unknown slots never merge
// and the output does not pretend to know a source name.
func (r *lexResolver) unknownAlias(key lexAliasKey) string {
	base := fmt.Sprintf("$capture_value_l%ds%d", key.level, key.slot)
	if !key.captured {
		base = fmt.Sprintf("$capture_value_e%ds%d", key.env, key.slot)
	}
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

// lexGenericTempName reports whether name is a decompiler register fallback
// such as v19. These names are not source bindings (unlike debug/source names
// with the same shape) and must never leak as free capture identifiers.
func lexGenericTempName(name string) bool {
	if len(name) < 2 || name[0] != 'v' {
		return false
	}
	for i := 1; i < len(name); i++ {
		if name[i] < '0' || name[i] > '9' {
			return false
		}
	}
	return true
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
	return d.decls[name] || d.need[name] || d.capturedDecls[name]
}

// lexStaticNameCollides checks the target method's fixed name space: every
// register/argument name, source parameter name and debug local name.
func (d *dctx) lexStaticNameCollides(name string) bool {
	if d.m == nil || d.m.Code == nil {
		return true
	}
	return methodStaticNameCollides(d.m, name)
}

// methodStaticNameCollides checks a method's fixed name space (register,
// argument, source parameter and debug local names) without needing a dctx.
func methodStaticNameCollides(m *abc.Method, name string) bool {
	if m == nil || m.Code == nil {
		return true
	}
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
