package kernels

func Carry(tx, ty uint32, z, c []uint32, nx, ny, jobs uint32) {
	nz := uint32(0)
	nc := uint32(0)
	ci := uint32(0)
	zi := uint32(0)
	ze := uint32(0)
	w := uint32(0)
	s0 := uint64(0)
	s1 := uint64(0)
	s2 := uint64(0)
	t := uint64(0)
	cr := uint64(0)
	nz = nx + ny
	nc = nz - 1
	if ty == 0 {
		if tx < jobs {
			ci = tx * nc
			ci = ci * 3
			zi = tx * nz
			ze = zi + nc
			for i := zi; i < ze; i++ {
				w = c[ci]
				s0 = uint64(w)
				ci = ci + 1
				w = c[ci]
				s1 = uint64(w)
				ci = ci + 1
				w = c[ci]
				s2 = uint64(w)
				ci = ci + 1
				t = cr & 4294967295
				s0 = s0 + t
				w = uint32(s0)
				z[i] = w
				t = cr >> 32
				s1 = s1 + t
				t = s0 >> 32
				s1 = s1 + t
				s2 = s2 << 32
				cr = s1 + s2
			}
			w = uint32(cr)
			z[ze] = w
		}
	}
}
