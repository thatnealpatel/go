package kernels

func MontExp(tx, ty uint32, z, c, s []uint32, n, e, jobs uint32) {
	zero := uint32(0)
	one := uint32(1)
	rl := uint32(0)
	sl := uint32(0)
	mo := uint32(0)
	ro := uint32(0)
	bo := uint32(0)
	eo := uint32(0)
	xo := uint32(0)
	yo := uint32(0)
	oo := uint32(0)
	ao := uint32(0)
	to := uint32(0)
	tn := uint32(0)
	te := uint32(0)
	zo := uint32(0)
	pa := uint32(0)
	pb := uint32(0)
	pd := uint32(0)
	mp := uint32(0)
	ops := uint32(0)
	last := uint32(0)
	wi := uint32(0)
	nb := uint32(0)
	ew := uint32(0)
	top := uint32(0)
	act := uint32(0)
	par := uint32(0)
	ix := uint32(0)
	w := uint32(0)
	u := uint32(0)
	bw := uint64(0)
	uw := uint64(0)
	pr := uint64(0)
	t := uint64(0)
	cy := uint64(0)
	th := uint64(0)
	br := uint64(0)
	if ty == 0 {
		if tx < jobs {
			rl = n * 3
			rl = rl + e
			rl = rl + 1
			mo = tx * rl
			ro = mo + n
			bo = ro + n
			eo = bo + n
			ix = eo + e
			mp = c[ix]
			sl = n * 5
			sl = sl + 1
			xo = tx * sl
			yo = xo + n
			oo = yo + n
			ao = oo + n
			to = ao + n
			tn = to + n
			te = tn + 1
			for j0 := zero; j0 < n; j0++ {
				ix = bo + j0
				w = c[ix]
				ix = xo + j0
				s[ix] = w
				ix = ro + j0
				w = c[ix]
				ix = yo + j0
				s[ix] = w
				ix = oo + j0
				s[ix] = 0
			}
			s[oo] = 1
			ops = e * 64
			last = ops + 2
			ops = last + 1
			wi = e
			for k := zero; k < ops; k++ {
				act = 1
				if k < 2 {
					pb = yo
					if k == 0 {
						pa = xo
						pd = xo
					} else {
						pa = oo
						pd = ao
					}
				} else {
					pa = ao
					pd = ao
					if k < last {
						par = k & 1
						if par == 0 {
							if nb == 0 {
								wi = wi - 1
								ix = eo + wi
								ew = c[ix]
								nb = 32
							}
							top = ew >> 31
							ew = ew << 1
							nb = nb - 1
							pb = ao
						} else {
							pb = xo
							act = top
						}
					} else {
						pb = oo
					}
				}
				if act != 0 {
					for j1 := to; j1 < te; j1++ {
						s[j1] = 0
					}
					for i := zero; i < n; i++ {
						ix = pb + i
						w = s[ix]
						bw = uint64(w)
						cy = 0
						for j2 := zero; j2 < n; j2++ {
							ix = pa + j2
							w = s[ix]
							pr = uint64(w)
							pr = pr * bw
							ix = to + j2
							w = s[ix]
							t = uint64(w)
							pr = pr + t
							pr = pr + cy
							w = uint32(pr)
							s[ix] = w
							cy = pr >> 32
						}
						w = s[tn]
						t = uint64(w)
						t = t + cy
						w = uint32(t)
						s[tn] = w
						th = t >> 32
						w = s[to]
						u = w * mp
						uw = uint64(u)
						t = uint64(w)
						w = c[mo]
						pr = uint64(w)
						pr = pr * uw
						pr = pr + t
						cy = pr >> 32
						for j3 := one; j3 < n; j3++ {
							ix = mo + j3
							w = c[ix]
							pr = uint64(w)
							pr = pr * uw
							ix = to + j3
							w = s[ix]
							t = uint64(w)
							pr = pr + t
							pr = pr + cy
							ix = ix - 1
							w = uint32(pr)
							s[ix] = w
							cy = pr >> 32
						}
						w = s[tn]
						t = uint64(w)
						t = t + cy
						w = uint32(t)
						ix = tn - 1
						s[ix] = w
						cy = t >> 32
						th = th + cy
						w = uint32(th)
						s[tn] = w
					}
					br = 0
					for j4 := zero; j4 < n; j4++ {
						ix = to + j4
						w = s[ix]
						t = uint64(w)
						ix = mo + j4
						w = c[ix]
						pr = uint64(w)
						t = t - pr
						t = t - br
						br = t >> 63
						w = uint32(t)
						ix = pd + j4
						s[ix] = w
					}
					w = s[tn]
					u = uint32(br)
					if w < u {
						for j5 := zero; j5 < n; j5++ {
							ix = to + j5
							w = s[ix]
							ix = pd + j5
							s[ix] = w
						}
					}
				}
			}
			zo = tx * n
			for j6 := zero; j6 < n; j6++ {
				ix = ao + j6
				w = s[ix]
				ix = zo + j6
				z[ix] = w
			}
		}
	}
}
