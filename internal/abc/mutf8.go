package abc

import (
	"strings"
	"unicode/utf16"
	"unicode/utf8"
)

// decodeMUTF8 decodes Java/Dalvik-style modified UTF-8 as used by the ABC
// string pool. Raw zero bytes are string terminators and are not part of the
// input; U+0000 is encoded as C0 80.
func decodeMUTF8(b []byte) string {
	var sb strings.Builder
	sb.Grow(len(b))
	for i := 0; i < len(b); {
		c := b[i]
		switch {
		case c == 0:
			return sb.String()
		case c < 0x80:
			sb.WriteByte(c)
			i++
		case c&0xe0 == 0xc0:
			if i+1 >= len(b) {
				sb.WriteRune(utf8.RuneError)
				i++
				continue
			}
			r := rune(c&0x1f)<<6 | rune(b[i+1]&0x3f)
			if r == 0 {
				r = 0 // explicit NUL from C0 80
			}
			sb.WriteRune(r)
			i += 2
		case c&0xf0 == 0xe0:
			if i+2 >= len(b) {
				sb.WriteRune(utf8.RuneError)
				i++
				continue
			}
			r := rune(c&0x0f)<<12 | rune(b[i+1]&0x3f)<<6 | rune(b[i+2]&0x3f)
			i += 3
			if utf16.IsSurrogate(r) {
				// Combine a CESU-8 surrogate pair when present.
				if i+2 < len(b) && b[i]&0xf0 == 0xe0 {
					r2 := rune(b[i]&0x0f)<<12 | rune(b[i+1]&0x3f)<<6 | rune(b[i+2]&0x3f)
					if dec := utf16.DecodeRune(r, r2); dec != utf8.RuneError {
						sb.WriteRune(dec)
						i += 3
						continue
					}
				}
				sb.WriteRune(utf8.RuneError)
			} else {
				sb.WriteRune(r)
			}
		case c&0xf8 == 0xf0:
			if i+3 >= len(b) {
				sb.WriteRune(utf8.RuneError)
				i++
				continue
			}
			r := rune(c&0x07)<<18 | rune(b[i+1]&0x3f)<<12 | rune(b[i+2]&0x3f)<<6 | rune(b[i+3]&0x3f)
			sb.WriteRune(r)
			i += 4
		default:
			sb.WriteRune(utf8.RuneError)
			i++
		}
	}
	return sb.String()
}
