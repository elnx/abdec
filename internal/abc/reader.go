package abc

import (
	"encoding/binary"
	"fmt"
	"math"
)

// reader is a bounds-checked little-endian cursor over an ABC file. It panics
// with a parseError on malformed input; Open and Parse recover those panics so
// callers only ever see errors.
type reader struct {
	data []byte
	off  uint32
}

type parseError struct {
	off uint32
	msg string
}

func (e *parseError) Error() string { return fmt.Sprintf("abc: %s at 0x%x", e.msg, e.off) }

func (r *reader) fail(msg string) {
	panic(&parseError{off: r.off, msg: msg})
}

func (r *reader) remaining() uint32 { return uint32(len(r.data)) - r.off }

func (r *reader) need(n uint32) {
	if n > r.remaining() {
		r.fail(fmt.Sprintf("truncated data (want %d bytes, have %d)", n, r.remaining()))
	}
}

func (r *reader) u8() uint8 {
	r.need(1)
	v := r.data[r.off]
	r.off++
	return v
}

func (r *reader) u16() uint16 {
	r.need(2)
	v := binary.LittleEndian.Uint16(r.data[r.off:])
	r.off += 2
	return v
}

func (r *reader) u32() uint32 {
	r.need(4)
	v := binary.LittleEndian.Uint32(r.data[r.off:])
	r.off += 4
	return v
}

func (r *reader) u64() uint64 {
	r.need(8)
	v := binary.LittleEndian.Uint64(r.data[r.off:])
	r.off += 8
	return v
}

func (r *reader) bytes(n uint32) []byte {
	r.need(n)
	v := r.data[r.off : r.off+n]
	r.off += n
	return v
}

func (r *reader) skip(n uint32) {
	r.need(n)
	r.off += n
}

func (r *reader) uleb() uint32 {
	var v uint32
	var shift uint
	for i := 0; i < 5; i++ {
		b := r.u8()
		v |= uint32(b&0x7f) << shift
		if b&0x80 == 0 {
			return v
		}
		shift += 7
	}
	r.fail("uleb128 too long")
	return 0
}

func (r *reader) sleb() int32 {
	var v int32
	var shift uint
	for i := 0; i < 5; i++ {
		b := r.u8()
		v |= int32(b&0x7f) << shift
		shift += 7
		if b&0x80 == 0 {
			if shift < 32 && b&0x40 != 0 {
				v |= -1 << shift
			}
			return v
		}
	}
	r.fail("sleb128 too long")
	return 0
}

func (r *reader) cstring() string {
	start := r.off
	for r.off < uint32(len(r.data)) && r.data[r.off] != 0 {
		r.off++
	}
	if r.off >= uint32(len(r.data)) {
		r.fail("unterminated string")
	}
	s := string(r.data[start:r.off])
	r.off++
	return s
}

func (r *reader) ulebAt(at uint32) uint32 {
	old := r.off
	r.off = at
	v := r.uleb()
	r.off = old
	return v
}

// readBits reads a little-endian bit field from data at bitOffset with the
// given width. It mirrors BytecodeInst::ReadHelper from libpandafile.
func readBits(data []byte, bitOffset, width uint8) uint64 {
	if width == 0 {
		return 0
	}
	var v uint64
	for i := uint8(0); i < width; i++ {
		bit := bitOffset + i
		byteIdx := bit / 8
		if int(byteIdx) >= len(data) {
			return v
		}
		if data[byteIdx]>>(bit%8)&1 != 0 {
			v |= 1 << i
		}
	}
	return v
}

// signExtend sign-extends an unsigned value of the given bit width.
func signExtend(v uint64, width uint8) int64 {
	if width == 0 || width >= 64 {
		return int64(v)
	}
	shift := 64 - uint(width)
	return int64(v<<shift) >> shift
}

func float32FromBits(v uint64) float32 { return math.Float32frombits(uint32(v)) }
func float64FromBits(v uint64) float64 { return math.Float64frombits(v) }
