package decomp

import (
	"os"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// irEnabled reports whether the value-IR backend may claim methods it fully
// supports. It is enabled by default now that the straight-line slice is
// covered by IR tests and produces the same source as the legacy emitter on
// that subset. ABDEC_IR=0/false/off disables it for bisection or comparison.
func irEnabled() bool {
	switch strings.ToLower(strings.TrimSpace(os.Getenv("ABDEC_IR"))) {
	case "0", "false", "off", "no":
		return false
	default:
		return true
	}
}

// tryDecompileIR runs the IR backend and converts a panic into a fallback.
// The support check and lifter are fail-closed, but the backend is new code;
// during the migration a method must not be lost if it hits an unexpected
// shape. The legacy emitter then owns the method exactly as before.
func tryDecompileIR(f *abc.File, m *abc.Method) (d *dctx, reason string, ok bool) {
	if !irEnabled() {
		return nil, "ir disabled", false
	}
	defer func() {
		if recover() != nil {
			d = nil
			reason = "panic"
			ok = false
		}
	}()
	return decompileIRReason(f, m)
}
