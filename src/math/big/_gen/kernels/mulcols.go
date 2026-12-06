package kernels

func MulCols(tx, ty uint32, z, x, y []uint32, nx, ny, jobs uint32) {
	nc := uint32(0)
	lo := uint32(0)
	hi := uint32(0)
	xb := uint32(0)
	yb := uint32(0)
	xi := uint32(0)
	yi := uint32(0)
	zi := uint32(0)
	xv := uint32(0)
	yv := uint32(0)
	w := uint32(0)
	p := uint64(0)
	q := uint64(0)
	a0 := uint64(0)
	a1 := uint64(0)
	nc = nx + ny
	nc = nc - 1
	if ty < jobs {
		if tx < nc {
			if tx >= ny {
				lo = tx - ny
				lo = lo + 1
			}
			hi = nx
			if tx < nx {
				hi = tx + 1
			}
			xb = ty * nx
			yb = ty * ny
			yb = yb + tx
			for i := lo; i < hi; i++ {
				xi = xb + i
				yi = yb - i
				xv = x[xi]
				yv = y[yi]
				p = uint64(xv)
				q = uint64(yv)
				p = p * q
				q = p & 4294967295
				a0 = a0 + q
				q = p >> 32
				a1 = a1 + q
			}
			zi = ty * nc
			zi = zi + tx
			zi = zi * 3
			w = uint32(a0)
			z[zi] = w
			q = a0 >> 32
			a1 = a1 + q
			w = uint32(a1)
			zi = zi + 1
			z[zi] = w
			a1 = a1 >> 32
			w = uint32(a1)
			zi = zi + 1
			z[zi] = w
		}
	}
}
