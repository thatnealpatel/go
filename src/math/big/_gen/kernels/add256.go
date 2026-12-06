package kernels

import "math/bits"

func Add(x, y [8]uint32) (z [8]uint32, carry uint32) {
	z[0], carry = bits.Add32(x[0], y[0], 0)
	z[1], carry = bits.Add32(x[1], y[1], carry)
	z[2], carry = bits.Add32(x[2], y[2], carry)
	z[3], carry = bits.Add32(x[3], y[3], carry)
	z[4], carry = bits.Add32(x[4], y[4], carry)
	z[5], carry = bits.Add32(x[5], y[5], carry)
	z[6], carry = bits.Add32(x[6], y[6], carry)
	z[7], carry = bits.Add32(x[7], y[7], carry)
	return
}
