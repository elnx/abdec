package decomp

import (
	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// maxLexEnvStatesPerPC bounds the number of distinct own-environment stacks
// tracked for one instruction. Compiler-generated lexical scopes join with a
// stable depth, so reaching this bound only happens on malformed or cyclic
// control flow; callers treat the flow as incomplete instead of guessing.
const maxLexEnvStatesPerPC = 64

// lexEnvState is the stack of newlexenv instruction offsets active at one
// program point, ordered outermost first. The captured environment chain of
// the method is implicit and appended by the caller.
type lexEnvState []int

// lexEnvStates holds the control-flow-aware active own environment stacks for
// one method. Catch handlers are seeded from the environment at their
// protected range start so definitions inside handlers still receive the
// environment active around the try statement.
type lexEnvStates struct {
	// ids stores one interned state index per instruction (0 = no state).
	// Most instructions share the same environment stack; storing a 4-byte id
	// and interning the slice avoids a 24-byte slice header per instruction.
	ids      []int32
	multi    map[int][]int32 // full id list for PCs with more than one state
	states   []lexEnvState
	interned map[lexEnvStateKey]int32
	complete bool
}

type lexEnvStateKey struct {
	ptr *int
	n   int
}

func lexStateKey(s lexEnvState) lexEnvStateKey {
	if len(s) == 0 {
		return lexEnvStateKey{}
	}
	return lexEnvStateKey{ptr: &s[0], n: len(s)}
}

func (f *lexEnvStates) stateCount(i int) int {
	if f == nil || i < 0 || i >= len(f.ids) {
		return 0
	}
	if ids, ok := f.multi[i]; ok {
		return len(ids)
	}
	if f.ids[i] != 0 {
		return 1
	}
	return 0
}

func (f *lexEnvStates) stateAt(i, k int) lexEnvState {
	if f == nil || i < 0 || i >= len(f.ids) {
		return nil
	}
	if ids, ok := f.multi[i]; ok {
		if k < 0 || k >= len(ids) {
			return nil
		}
		return f.states[ids[k]-1]
	}
	if k != 0 || f.ids[i] == 0 {
		return nil
	}
	return f.states[f.ids[i]-1]
}

func (f *lexEnvStates) internState(state lexEnvState) int32 {
	key := lexStateKey(state)
	if id, ok := f.interned[key]; ok {
		return id
	}
	f.states = append(f.states, state)
	id := int32(len(f.states))
	if f.interned == nil {
		f.interned = map[lexEnvStateKey]int32{}
	}
	f.interned[key] = id
	return id
}

func (f *lexEnvStates) addStateID(idx int, id int32) bool {
	if idx < 0 || idx >= len(f.ids) {
		return false
	}
	state := f.states[id-1]
	if ids, ok := f.multi[idx]; ok {
		for _, existing := range ids {
			if lexEnvStateEqual(f.states[existing-1], state) {
				return false
			}
		}
		if len(ids) >= maxLexEnvStatesPerPC {
			f.complete = false
			return false
		}
		f.multi[idx] = append(ids, id)
		return true
	}
	if cur := f.ids[idx]; cur != 0 {
		if lexEnvStateEqual(f.states[cur-1], state) {
			return false
		}
		if f.multi == nil {
			f.multi = map[int][]int32{}
		}
		f.multi[idx] = []int32{cur, id}
		return true
	}
	f.ids[idx] = id
	return true
}

// findInstIndex returns the instruction index at off, or -1.
func findInstIndex(insts []isa.Inst, off int) int {
	lo, hi := 0, len(insts)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if insts[mid].Offset < off {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	if lo < len(insts) && insts[lo].Offset == off {
		return lo
	}
	return -1
}

func lexEnvStateEqual(a, b lexEnvState) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// needsLexEnvFlow reports whether a method's active environment stack can
// change or a catch handler can define closures, so a linear walk cannot
// reconstruct per-instruction environment stacks.
func needsLexEnvFlow(insts []isa.Inst, tryBlocks []abc.TryBlock) bool {
	if len(tryBlocks) > 0 {
		return true
	}
	for i := range insts {
		if insts[i].Insn == nil {
			continue
		}
		switch baseMnemonic(insts[i].Insn.Mnemonic) {
		case "newlexenv", "newlexenvwithname", "poplexenv":
			return true
		}
	}
	return false
}

// buildLexEnvStates computes the possible active own environment stacks at
// every instruction reachable from entry or from a catch handler. Normal jump
// and fallthrough edges are followed; exceptions are modeled as handler roots
// seeded from the protected range start, which matches how the compiler
// arranges catch blocks around try statements.
func buildLexEnvStates(insts []isa.Inst, tryBlocks []abc.TryBlock) *lexEnvStates {
	n := len(insts)
	flow := &lexEnvStates{ids: make([]int32, n), complete: true}
	if n == 0 {
		return flow
	}
	// A handler is seeded whenever its protected range start gains a state.
	// Mapping the start instruction to its handler entries keeps forward
	// propagation single-pass without a second fixpoint over handlers.
	var handlerSeeds map[int][]int
	for _, tb := range tryBlocks {
		startIdx := findInstIndex(insts, int(tb.StartPC))
		if startIdx < 0 {
			startIdx = -1
			for i := range insts {
				if insts[i].Offset >= int(tb.StartPC) {
					startIdx = i
					break
				}
			}
			if startIdx < 0 {
				continue
			}
		}
		for _, cb := range tb.Catches {
			hidx := findInstIndex(insts, int(cb.HandlerPC))
			if hidx < 0 {
				continue
			}
			if handlerSeeds == nil {
				handlerSeeds = map[int][]int{}
			}
			handlerSeeds[startIdx] = append(handlerSeeds[startIdx], hidx)
		}
	}
	type workItem struct {
		idx int
		id  int32
	}
	// A small ring buffer preserves breadth-first state order without
	// reserving one queue slot per instruction.
	ringCap := max(min(n, 16), 1)
	ring := make([]workItem, ringCap)
	head, count := 0, 0
	push := func(w workItem) {
		if count == len(ring) {
			grown := make([]workItem, len(ring)*2)
			for i := range count {
				grown[i] = ring[(head+i)%len(ring)]
			}
			ring = grown
			head = 0
		}
		ring[(head+count)%len(ring)] = w
		count++
	}
	var addState func(idx int, state lexEnvState)
	addState = func(idx int, state lexEnvState) {
		if idx < 0 || idx >= n {
			return
		}
		id := flow.internState(state)
		if !flow.addStateID(idx, id) {
			return
		}
		push(workItem{idx: idx, id: id})
		for _, hidx := range handlerSeeds[idx] {
			addState(hidx, state)
		}
	}
	addState(0, nil)
	for count > 0 {
		it := ring[head]
		ring[head] = workItem{}
		head = (head + 1) % len(ring)
		count--
		idx := it.idx
		state := flow.states[it.id-1]
		in := &insts[idx]
		if in.Insn == nil {
			addState(idx+1, state)
			continue
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		nextState := state
		switch mn {
		case "newlexenv", "newlexenvwithname":
			nextState = append(append(lexEnvState(nil), state...), in.Offset)
			if len(nextState) > maxLexCaptureDepth {
				flow.complete = false
				nextState = nextState[:maxLexCaptureDepth]
			}
		case "poplexenv":
			if len(state) > 0 {
				nextState = state[:len(state)-1]
			}
		}
		if in.Insn.Jump {
			if t := findInstIndex(insts, in.Target); t >= 0 {
				addState(t, nextState)
			}
			if in.Insn.Cond {
				addState(idx+1, nextState)
			}
			continue
		}
		if isReturn(mn) || in.Insn.Return || mn == "throw" || mn == "rethrow" {
			continue
		}
		addState(idx+1, nextState)
	}
	return flow
}

// lexUniqueOwnDepths computes the single own-environment depth at every
// instruction of m, when all control-flow paths agree on it.
func lexUniqueOwnDepths(m *abc.Method) map[int]int {
	if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return nil
	}
	insts := decodedInsts(m)
	flow := buildLexEnvStates(insts, m.Code.TryBlocks)
	if !flow.complete {
		return nil
	}
	depths := make(map[int]int, len(insts))
	for i := range insts {
		n := flow.stateCount(i)
		if n == 0 {
			continue
		}
		depth := len(flow.stateAt(i, 0))
		agree := true
		for k := 1; k < n; k++ {
			if len(flow.stateAt(i, k)) != depth {
				agree = false
				break
			}
		}
		if agree {
			depths[insts[i].Offset] = depth
		}
	}
	return depths
}

func (d *dctx) lexUniqueOwnDepth(off int) (int, bool) {
	if d == nil || d.m == nil || d.m.Code == nil || len(d.insts) == 0 {
		return 0, false
	}
	if !d.lexFlowLoaded {
		d.lexFlow = buildLexEnvStates(d.insts, d.m.Code.TryBlocks)
		d.lexFlowLoaded = true
	}
	flow := d.lexFlow
	if flow == nil || !flow.complete {
		return 0, false
	}
	idx := findInstIndex(d.insts, off)
	if idx < 0 {
		return 0, false
	}
	n := flow.stateCount(idx)
	if n == 0 {
		return 0, false
	}
	depth := len(flow.stateAt(idx, 0))
	for k := 1; k < n; k++ {
		if len(flow.stateAt(idx, k)) != depth {
			return 0, false
		}
	}
	return depth, true
}

// lexEnvFlowCapturedLevel computes the captured-chain level for a ldlexvar
// instruction using the control-flow-aware own depth. It returns false when
// the instruction addresses an own frame, the depth is ambiguous, or the
// existing decompiler mapping already matches.
func (r *lexResolver) lexEnvFlowCapturedLevel(idx int, in *isa.Inst) (int, bool) {
	if r == nil || r.d == nil || r.d.m == nil || idx > 0 || in == nil || in.Insn == nil {
		return 0, false
	}
	if baseMnemonic(in.Insn.Mnemonic) != "ldlexvar" {
		return 0, false
	}
	imm := immsOf(in)
	if len(imm) < 2 {
		return 0, false
	}
	depth, ok := r.d.lexUniqueOwnDepth(in.Offset)
	if !ok {
		return 0, false
	}
	level := int(imm[0].U)
	if level < depth {
		return 0, false
	}
	captured := level - depth
	if captured == -idx {
		return 0, false
	}
	return captured, true
}
