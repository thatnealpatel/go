package kernels

func MontPow(tx, ty uint32, z, c, s []uint32, n, e, jobs, stride uint32) {
	zero := uint32(0)
	one := uint32(1)
	ns := uint32(0)
	ro := uint32(0)
	xo := uint32(0)
	eo := uint32(0)
	mp := uint32(0)
	t1 := uint32(0)
	t2 := uint32(0)
	pp := uint32(0)
	pq := uint32(0)
	tp := uint32(0)
	cur := uint32(0)
	oth := uint32(0)
	pa := uint32(0)
	pb := uint32(0)
	pd := uint32(0)
	ops := uint32(0)
	last := uint32(0)
	ph := uint32(0)
	nb := uint32(0)
	ew := uint32(0)
	dg := uint32(0)
	off := uint32(0)
	ob := uint32(0)
	ia := uint32(0)
	im := uint32(0)
	it := uint32(0)
	ip := uint32(0)
	iz := uint32(0)
	ix := uint32(0)
	w := uint32(0)
	u := uint32(0)
	mk := uint32(0)
	m0 := uint64(0)
	bw := uint64(0)
	uw := uint64(0)
	pr := uint64(0)
	t := uint64(0)
	c1 := uint64(0)
	c2 := uint64(0)
	th := uint64(0)
	br := uint64(0)
	if ty == 0 {
		if tx < jobs {
			ns = n * stride
			ro = ns + tx
			xo = ro + ns
			eo = xo + ns
			ix = e * stride
			eo = eo + ix
			mp = c[eo]
			w = c[tx]
			m0 = uint64(w)
			t1 = ns + tx
			t2 = t1 + ns
			pp = ns * 16
			pp = pp + tx
			pq = pp + ns
			for j0 := zero; j0 < n; j0++ {
				ix = xo + off
				w = c[ix]
				ix = pp + off
				s[ix] = w
				ix = ro + off
				w = c[ix]
				ix = pq + off
				s[ix] = w
				ix = t2 + off
				s[ix] = 0
				off = off + stride
			}
			s[t2] = 1
			ops = e * 40
			last = ops + 12
			ops = last + 1
			tp = t1
			cur = tx
			oth = pp
			for k := zero; k < ops; k++ {
				if k < 16 {
					if k < 2 {
						if k == 0 {
							pa = pp
							pb = pq
							pd = t1
						} else {
							pa = pq
							pb = t2
							pd = tx
						}
					} else {
						pa = tp
						pb = t1
						tp = tp + ns
						pd = tp
					}
				} else {
					pa = cur
					pd = oth
					if k < last {
						if ph == 0 {
							if nb == 0 {
								eo = eo - stride
								ew = c[eo]
								nb = 8
							}
							dg = ew >> 28
							ew = ew << 4
							nb = nb - 1
							pb = dg * ns
							pb = pb + tx
							ph = 4
						} else {
							pb = cur
							ph = ph - 1
						}
					} else {
						ix = tx
						for j1 := zero; j1 < n; j1++ {
							s[ix] = 0
							ix = ix + stride
						}
						s[tx] = 1
						pb = tx
					}
					cur = oth
					if cur == pp {
						oth = pq
					} else {
						oth = pp
					}
				}
				ix = pd
				for j2 := zero; j2 < n; j2++ {
					s[ix] = 0
					ix = ix + stride
				}
				th = 0
				ob = pb
				for i := zero; i < n; i++ {
					w = s[ob]
					bw = uint64(w)
					w = s[pa]
					pr = uint64(w)
					pr = pr * bw
					w = s[pd]
					t = uint64(w)
					pr = pr + t
					c1 = pr >> 32
					w = uint32(pr)
					u = w * mp
					uw = uint64(u)
					t = uint64(w)
					pr = m0 * uw
					pr = pr + t
					c2 = pr >> 32
					ia = pa
					im = tx
					it = pd
					for j3 := one; j3 < n; j3++ {
						ia = ia + stride
						w = s[ia]
						pr = uint64(w)
						pr = pr * bw
						ip = it
						it = it + stride
						w = s[it]
						t = uint64(w)
						pr = pr + t
						pr = pr + c1
						c1 = pr >> 32
						t = pr & 4294967295
						im = im + stride
						w = c[im]
						pr = uint64(w)
						pr = pr * uw
						pr = pr + t
						pr = pr + c2
						c2 = pr >> 32
						w = uint32(pr)
						s[ip] = w
					}
					th = th + c1
					th = th + c2
					w = uint32(th)
					s[it] = w
					th = th >> 32
					ob = ob + stride
				}
				u = uint32(th)
				if u != 0 {
					br = 0
					im = tx
					it = pd
					for j4 := zero; j4 < n; j4++ {
						w = s[it]
						t = uint64(w)
						w = c[im]
						pr = uint64(w)
						t = t - pr
						t = t - br
						br = t >> 63
						w = uint32(t)
						s[it] = w
						im = im + stride
						it = it + stride
					}
				}
			}
			br = 0
			im = tx
			it = pd
			for j5 := zero; j5 < n; j5++ {
				w = s[it]
				t = uint64(w)
				w = c[im]
				pr = uint64(w)
				t = t - pr
				t = t - br
				br = t >> 63
				im = im + stride
				it = it + stride
			}
			u = uint32(br)
			mk = one - u
			br = 0
			im = tx
			it = pd
			iz = tx
			for j6 := zero; j6 < n; j6++ {
				w = c[im]
				w = w * mk
				pr = uint64(w)
				w = s[it]
				t = uint64(w)
				t = t - pr
				t = t - br
				br = t >> 63
				w = uint32(t)
				z[iz] = w
				im = im + stride
				it = it + stride
				iz = iz + stride
			}
		}
	}
}
