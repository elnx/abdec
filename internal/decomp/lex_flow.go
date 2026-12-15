package decomp

import (
	"sync"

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
	byIndex   [][]lexEnvState
	reachable []bool
	complete  bool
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
	flow := &lexEnvStates{
		byIndex:   make([][]lexEnvState, n),
		reachable: make([]bool, n),
		complete:  true,
	}
	if n == 0 {
		return flow
	}
	byOff := make(map[int]int, n)
	for i := range insts {
		byOff[insts[i].Offset] = i
	}
	// A handler is seeded whenever its protected range start gains a state.
	// Mapping the start instruction to its handler entries keeps forward
	// propagation single-pass without a second fixpoint over handlers.
	handlerSeeds := map[int][]int{}
	for _, tb := range tryBlocks {
		startIdx, ok := byOff[int(tb.StartPC)]
		if !ok {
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
			hidx, ok := byOff[int(cb.HandlerPC)]
			if !ok {
				continue
			}
			handlerSeeds[startIdx] = append(handlerSeeds[startIdx], hidx)
		}
	}
	type workItem struct {
		idx   int
		state lexEnvState
	}
	queue := make([]workItem, 0, n)
	var addState func(idx int, state lexEnvState)
	addState = func(idx int, state lexEnvState) {
		if idx < 0 || idx >= n {
			return
		}
		for _, existing := range flow.byIndex[idx] {
			if lexEnvStateEqual(existing, state) {
				return
			}
		}
		if len(flow.byIndex[idx]) >= maxLexEnvStatesPerPC {
			flow.complete = false
			return
		}
		cp := append(lexEnvState(nil), state...)
		flow.byIndex[idx] = append(flow.byIndex[idx], cp)
		flow.reachable[idx] = true
		queue = append(queue, workItem{idx: idx, state: cp})
		for _, hidx := range handlerSeeds[idx] {
			addState(hidx, cp)
		}
	}
	addState(0, nil)
	for len(queue) > 0 {
		it := queue[0]
		queue = queue[1:]
		idx := it.idx
		state := it.state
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
				nextState = append(lexEnvState(nil), state[:len(state)-1]...)
			}
		}
		if in.Insn.Jump {
			if t, ok := byOff[in.Target]; ok {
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

// lexDepthCache caches unique own-environment depths for a method. It is only
// populated when the resolver needs to correct the decompiler's linear
// lexical stack after a failed slot lookup.
type lexDepthCacheEntry struct {
	once     sync.Once
	complete bool
	depths   map[int]int
}

var lexDepthCache sync.Map // map[*abc.Method]*lexDepthCacheEntry

// lexUniqueOwnDepth returns the single own-environment depth at off, if all
// control-flow paths agree on it.
func lexUniqueOwnDepth(m *abc.Method, off int) (int, bool) {
	if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return 0, false
	}
	v, _ := lexDepthCache.LoadOrStore(m, &lexDepthCacheEntry{})
	e := v.(*lexDepthCacheEntry)
	e.once.Do(func() {
		insts := isa.Decode(m.Code.Bytes)
		flow := buildLexEnvStates(insts, m.Code.TryBlocks)
		e.complete = flow.complete
		if !e.complete {
			return
		}
		e.depths = make(map[int]int, len(insts))
		for i := range insts {
			if len(flow.byIndex[i]) == 0 {
				continue
			}
			depth := len(flow.byIndex[i][0])
			agree := true
			for _, state := range flow.byIndex[i][1:] {
				if len(state) != depth {
					agree = false
					break
				}
			}
			if agree {
				e.depths[insts[i].Offset] = depth
			}
		}
	})
	if !e.complete || e.depths == nil {
		return 0, false
	}
	d, ok := e.depths[off]
	return d, ok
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
	depth, ok := lexUniqueOwnDepth(r.d.m, in.Offset)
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
