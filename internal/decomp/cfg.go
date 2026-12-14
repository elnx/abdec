package decomp

import (
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/isa"
)

type block struct {
	index int
	start int
	end   int
	insts []isa.Inst
	succ  []int
	pred  []int
}

type bitset []uint64

func newBitset(n int) bitset { return make(bitset, (n+63)/64) }
func (s bitset) set(i int)   { s[i/64] |= 1 << (uint(i) % 64) }
func (s bitset) has(i int) bool {
	return s[i/64]&(1<<(uint(i)%64)) != 0
}
func (s bitset) clone() bitset {
	c := make(bitset, len(s))
	copy(c, s)
	return c
}
func (s bitset) and(other bitset) {
	for i := range s {
		s[i] &= other[i]
	}
}
func (s bitset) or(other bitset) {
	for i := range s {
		s[i] |= other[i]
	}
}
func (s bitset) count() int {
	n := 0
	for _, w := range s {
		for w != 0 {
			w &= w - 1
			n++
		}
	}
	return n
}

type loop struct {
	header int
	latch  int
	end    int
	body   bitset
}

type cfg struct {
	blocks     []*block
	byOffset   map[int]int
	reachable  []bool
	dom        []bitset
	pdom       []bitset
	ipdom      []int
	loops      map[int]*loop // header -> innermost loop
	terminated int
}

func buildCFG(code []byte) *cfg {
	insts := isa.Decode(code)
	if len(insts) == 0 {
		return &cfg{byOffset: map[int]int{}}
	}
	leaders := map[int]bool{0: true}
	for _, in := range insts {
		if in.Insn != nil && in.Insn.Jump {
			if in.Target >= 0 && in.Target < len(code) {
				leaders[in.Target] = true
			}
			next := in.Offset + int(in.Insn.Size)
			if next < len(code) {
				leaders[next] = true
			}
		}
		if isTerminator(in) {
			next := in.Offset + int(in.Insn.Size)
			if next < len(code) {
				leaders[next] = true
			}
		}
	}
	offs := make([]int, 0, len(leaders))
	for off := range leaders {
		offs = append(offs, off)
	}
	sort.Ints(offs)
	c := &cfg{byOffset: map[int]int{}}
	instAt := make(map[int]int, len(insts))
	for i := range insts {
		instAt[insts[i].Offset] = i
	}
	for i, off := range offs {
		startIdx, ok := instAt[off]
		if !ok {
			continue
		}
		end := len(code)
		endIdx := len(insts)
		if i+1 < len(offs) {
			end = offs[i+1]
			if j, ok := instAt[end]; ok {
				endIdx = j
			}
		}
		if startIdx >= endIdx {
			continue
		}
		body := insts[startIdx:endIdx]
		blk := &block{index: len(c.blocks), start: off, end: end, insts: body}
		c.blocks = append(c.blocks, blk)
		c.byOffset[off] = blk.index
	}
	n := len(c.blocks)
	for _, b := range c.blocks {
		last := b.insts[len(b.insts)-1]
		next := b.index + 1
		if last.Insn != nil && last.Insn.Jump {
			if t, ok := c.byOffset[last.Target]; ok && t != b.index {
				b.succ = append(b.succ, t)
			}
			if last.Insn.Cond && next < n {
				b.succ = append(b.succ, next)
			}
			continue
		}
		if isTerminator(last) {
			continue
		}
		if next < n {
			b.succ = append(b.succ, next)
		}
	}
	for _, b := range c.blocks {
		for _, s := range b.succ {
			c.blocks[s].pred = append(c.blocks[s].pred, b.index)
		}
	}
	c.reachable = make([]bool, n)
	if n > 0 {
		var dfs func(int)
		dfs = func(i int) {
			if c.reachable[i] {
				return
			}
			c.reachable[i] = true
			for _, s := range c.blocks[i].succ {
				dfs(s)
			}
		}
		dfs(0)
	}
	c.computeDominators()
	c.computePostDominators()
	c.computeLoops()
	return c
}

func isTerminator(in isa.Inst) bool {
	if in.Unknown {
		return false
	}
	m := in.Insn.Mnemonic
	if in.Insn.Return {
		return true
	}
	return m == "throw" || m == "rethrow"
}

func (c *cfg) computeDominators() {
	n := len(c.blocks)
	c.dom = make([]bitset, n)
	all := newBitset(n)
	for i, b := range c.blocks {
		if c.reachable[i] {
			all.set(i)
		}
		_ = b
	}
	for i := range c.blocks {
		c.dom[i] = all.clone()
	}
	if n > 0 {
		c.dom[0] = newBitset(n)
		c.dom[0].set(0)
	}
	for changed := true; changed; {
		changed = false
		for i, b := range c.blocks {
			if i == 0 || !c.reachable[i] {
				continue
			}
			var next bitset
			for _, p := range b.pred {
				if !c.reachable[p] {
					continue
				}
				if next == nil {
					next = c.dom[p].clone()
				} else {
					next.and(c.dom[p])
				}
			}
			if next == nil {
				next = newBitset(n)
			}
			next.set(i)
			if !equalBits(next, c.dom[i]) {
				c.dom[i] = next
				changed = true
			}
		}
	}
}

func (c *cfg) computePostDominators() {
	n := len(c.blocks)
	c.pdom = make([]bitset, n)
	c.ipdom = make([]int, n)
	for i := range c.ipdom {
		c.ipdom[i] = -1
	}
	all := newBitset(n)
	for i := range c.blocks {
		if c.reachable[i] {
			all.set(i)
		}
	}
	var exits []int
	for i, b := range c.blocks {
		if c.reachable[i] && len(b.succ) == 0 {
			exits = append(exits, i)
		}
	}
	for i := range c.blocks {
		c.pdom[i] = all.clone()
	}
	for _, e := range exits {
		c.pdom[e] = newBitset(n)
		c.pdom[e].set(e)
	}
	for changed := true; changed; {
		changed = false
		for i := len(c.blocks) - 1; i >= 0; i-- {
			if !c.reachable[i] || len(c.blocks[i].succ) == 0 {
				continue
			}
			var next bitset
			for _, s := range c.blocks[i].succ {
				if !c.reachable[s] {
					continue
				}
				if next == nil {
					next = c.pdom[s].clone()
				} else {
					next.and(c.pdom[s])
				}
			}
			if next == nil {
				next = newBitset(n)
			}
			next.set(i)
			if !equalBits(next, c.pdom[i]) {
				c.pdom[i] = next
				changed = true
			}
		}
	}
	// Immediate postdominator: strict postdominator with the largest pdom set.
	for i := range c.blocks {
		if !c.reachable[i] {
			continue
		}
		best := -1
		bestSize := -1
		for j := range c.blocks {
			if j == i || !c.pdom[i].has(j) {
				continue
			}
			sz := c.pdom[j].count()
			if sz > bestSize {
				bestSize = sz
				best = j
			}
		}
		c.ipdom[i] = best
	}
}

func (c *cfg) computeLoops() {
	c.loops = map[int]*loop{}
	n := len(c.blocks)
	for i, b := range c.blocks {
		if !c.reachable[i] {
			continue
		}
		for _, s := range b.succ {
			if s > i || s == i {
				continue
			}
			// Back edge i -> s; s must dominate i.
			if !c.dom[i].has(s) {
				continue
			}
			body := newBitset(n)
			body.set(s)
			body.set(i)
			stack := []int{i}
			for len(stack) > 0 {
				x := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				for _, p := range c.blocks[x].pred {
					if p == s || body.has(p) || !c.reachable[p] {
						continue
					}
					body.set(p)
					stack = append(stack, p)
				}
			}
			end := 0
			for j := 0; j < n; j++ {
				if body.has(j) && j+1 > end {
					end = j + 1
				}
			}
			l := &loop{header: s, latch: i, end: end, body: body}
			if old, ok := c.loops[s]; !ok || l.end < old.end {
				c.loops[s] = l
			}
		}
	}
}

func equalBits(a, b bitset) bool {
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

func (c *cfg) blockAtOffset(off int) int {
	if i, ok := c.byOffset[off]; ok {
		return i
	}
	return -1
}

// writtenRegs returns registers assigned in blocks [lo,hi).
func (c *cfg) writtenRegs(lo, hi int) map[uint32]bool {
	out := map[uint32]bool{}
	for i := lo; i < hi && i < len(c.blocks); i++ {
		if !c.reachable[i] {
			continue
		}
		for _, in := range c.blocks[i].insts {
			if in.Unknown {
				continue
			}
			m := in.Insn.Mnemonic
			switch {
			case m == "sta":
				if len(in.Values) > 0 {
					out[in.Values[0].Reg] = true
				}
			case m == "mov":
				if len(in.Values) > 0 {
					out[in.Values[0].Reg] = true
				}
			}
		}
	}
	return out
}

func isReturn(m string) bool { return strings.HasPrefix(m, "return") }
