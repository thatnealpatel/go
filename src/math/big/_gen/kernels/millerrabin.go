package kernels

func MillerRabin(tx, ty uint32, v, p, c, s []uint32, n, pairs uint32) {
	zero := uint32(0)
	one := uint32(1)
	pl := uint32(0)
	po := uint32(0)
	ci := uint32(0)
	rl := uint32(0)
	sl := uint32(0)
	mo := uint32(0)
	ro := uint32(0)
	fo := uint32(0)
	qo := uint32(0)
	xo := uint32(0)
	yo := uint32(0)
	no := uint32(0)
	ao := uint32(0)
	to := uint32(0)
	tn := uint32(0)
	te := uint32(0)
	pa := uint32(0)
	pb := uint32(0)
	pd := uint32(0)
	mp := uint32(0)
	kk := uint32(0)
	ops := uint32(0)
	bend := uint32(0)
	bm1 := uint32(0)
	wi := uint32(0)
	nb := uint32(0)
	ew := uint32(0)
	top := uint32(0)
	act := uint32(0)
	par := uint32(0)
	st := uint32(0)
	e1 := uint32(0)
	e2 := uint32(0)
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
		if tx < pairs {
			pl = n + 1
			po = tx * pl
			ci = p[po]
			po = po + 1
			rl = n * 4
			rl = rl + 2
			mo = ci * rl
			ro = mo + n
			fo = ro + n
			qo = fo + n
			ix = qo + n
			mp = c[ix]
			ix = ix + 1
			kk = c[ix]
			sl = n * 5
			sl = sl + 1
			xo = tx * sl
			yo = xo + n
			no = yo + n
			ao = no + n
			to = ao + n
			tn = to + n
			te = tn + 1
			br = 0
			for j0 := zero; j0 < n; j0++ {
				ix = po + j0
				w = p[ix]
				ix = xo + j0
				s[ix] = w
				ix = ro + j0
				w = c[ix]
				ix = yo + j0
				s[ix] = w
				ix = fo + j0
				w = c[ix]
				ix = ao + j0
				s[ix] = w
				t = uint64(w)
				ix = mo + j0
				w = c[ix]
				pr = uint64(w)
				pr = pr - t
				pr = pr - br
				br = pr >> 63
				w = uint32(pr)
				ix = no + j0
				s[ix] = w
			}
			bm1 = n * 64
			bend = bm1 + 1
			ops = bm1 + kk
			wi = n
			for o := zero; o < ops; o++ {
				if st == 0 {
					act = 1
					pa = ao
					pb = ao
					pd = ao
					if o == 0 {
						pa = xo
						pb = yo
						pd = xo
					} else {
						if o < bend {
							par = o & 1
							if par == 1 {
								if nb == 0 {
									wi = wi - 1
									ix = qo + wi
									ew = c[ix]
									nb = 32
								}
								top = ew >> 31
								ew = ew << 1
								nb = nb - 1
							} else {
								pb = xo
								act = top
							}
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
					if o >= bm1 {
						e1 = 1
						e2 = 1
						for j6 := zero; j6 < n; j6++ {
							ix = ao + j6
							w = s[ix]
							ix = fo + j6
							u = c[ix]
							if w != u {
								e1 = 0
							}
							ix = no + j6
							u = s[ix]
							if w != u {
								e2 = 0
							}
						}
						if o == bm1 {
							if e1 == 1 {
								st = 1
							}
							if e2 == 1 {
								st = 1
							}
						} else {
							if e1 == 1 {
								st = 2
							}
							if e2 == 1 {
								st = 1
							}
						}
					}
				}
			}
			if st == 1 {
				v[tx] = 1
			} else {
				v[tx] = 0
			}
		}
	}
}
