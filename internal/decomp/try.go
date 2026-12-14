package decomp

// emitTry emits a structured try/catch when the exception-table block ranges
// line up with normal control flow, and falls back to emitting the protected
// code followed by explicit unstructured catch handlers otherwise. It returns
// the block index to continue from.
func (d *dctx) emitTry(start, ti, hi int, lp *loop) int {
	reg := &d.cfg.tries[ti]
	d.tryEmitted[ti] = true
	if !d.structuredTry(reg, hi) {
		return d.emitUnstructuredTry(start, reg, hi, lp)
	}
	// A catch may be entered at any point in the protected range, so each
	// handler starts from the environment captured at try entry.
	base := d.env.clone()
	body := d.capture(func() {
		d.emitRange(reg.blockStart, reg.blockEnd, lp)
	})
	normal := d.env.clone()
	catches := make([]Catch, 0, len(reg.catches))
	for _, h := range reg.catches {
		// Different catch types may share one handler body. Re-emit the body
		// for each clause so both catch blocks stay visible.
		if d.emitted[h.start] {
			for b := h.start; b < h.end && b < len(d.cfg.blocks); b++ {
				delete(d.emitted, b)
			}
		}
		d.handled[h.start] = true
		d.env = base.clone()
		d.env.acc = varExpr("$exception")
		hb := d.capture(func() {
			d.emitRange(h.start, h.end, nil)
		})
		catches = append(catches, Catch{Type: h.typeName, Param: "$exception", Body: hb})
	}
	d.env = normal
	d.emit(&Try{Body: body, Catches: catches})
	next := reg.blockEnd
	if next <= start {
		next = start + 1
	}
	return next
}

// structuredTry reports whether the handler ranges are disjoint from the
// protected range and all boundaries are still available for emission.
func (d *dctx) structuredTry(reg *tryRegion, hi int) bool {
	n := len(d.cfg.blocks)
	if reg.blockStart < 0 || reg.blockEnd <= reg.blockStart || reg.blockEnd > n || reg.blockEnd > hi {
		return false
	}
	if d.emitted[reg.blockStart] || len(reg.catches) == 0 {
		return false
	}
	for _, h := range reg.catches {
		if h.start < 0 || h.end <= h.start || h.end > n {
			return false
		}
		if d.emitted[h.start] {
			return false
		}
		if h.start < reg.blockEnd && reg.blockStart < h.end {
			return false // handler overlaps protected code
		}
	}
	return true
}

func (d *dctx) emitUnstructuredTry(start int, reg *tryRegion, hi int, lp *loop) int {
	end := reg.blockEnd
	if end <= start || end > hi {
		end = hi
	}
	if end > start {
		d.emitRange(start, end, lp)
	}
	for _, h := range reg.catches {
		d.emitUnstructuredCatch(h)
	}
	next := reg.blockEnd
	if next <= start {
		next = start + 1
	}
	if next > hi {
		next = hi
	}
	return next
}

// emitUnstructuredCatch preserves a handler that could not be attached to a
// lexical try statement. The handler code is still emitted, with an explicit
// marker and a bound $exception variable.
func (d *dctx) emitUnstructuredCatch(h tryCatch) {
	if h.start < 0 || h.start >= len(d.cfg.blocks) {
		return
	}
	if d.handled[h.start] {
		return
	}
	d.handled[h.start] = true
	if d.emitted[h.start] {
		return
	}
	d.need["$exception"] = true
	d.emit(&Comment{Text: "unstructured catch"})
	if h.typeName != "" && h.typeName != "any" {
		d.emit(&Comment{Text: "catch type " + h.typeName})
	}
	saved := d.env
	base := d.env.clone()
	base.acc = varExpr("$exception")
	d.env = base
	d.emitRange(h.start, h.end, nil)
	d.env = saved
}
