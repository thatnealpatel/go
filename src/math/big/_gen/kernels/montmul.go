package kernels

func MontMul(tx, ty uint32, p, a, b, d, m, s []uint32, mp, n, jobs uint32) {
	zero := uint32(0)
	one := uint32(1)
	ao := uint32(0)
	bo := uint32(0)
	do := uint32(0)
	n1 := uint32(0)
	to := uint32(0)
	tn := uint32(0)
	te := uint32(0)
	ix := uint32(0)
	w := uint32(0)
	u := uint32(0)
	bw := uint64(0)
	uw := uint64(0)
	pr := uint64(0)
	t := uint64(0)
	c := uint64(0)
	th := uint64(0)
	br := uint64(0)
	if ty == 0 {
		if tx < jobs {
			w = a[tx]
			ao = w * n
			w = b[tx]
			bo = w * n
			w = d[tx]
			do = w * n
			n1 = n + 1
			to = tx * n1
			tn = to + n
			te = tn + 1
			for j0 := to; j0 < te; j0++ {
				s[j0] = 0
			}
			for i := zero; i < n; i++ {
				ix = bo + i
				w = p[ix]
				bw = uint64(w)
				c = 0
				for j1 := zero; j1 < n; j1++ {
					ix = ao + j1
					w = p[ix]
					pr = uint64(w)
					pr = pr * bw
					ix = to + j1
					w = s[ix]
					t = uint64(w)
					pr = pr + t
					pr = pr + c
					w = uint32(pr)
					s[ix] = w
					c = pr >> 32
				}
				w = s[tn]
				t = uint64(w)
				t = t + c
				w = uint32(t)
				s[tn] = w
				th = t >> 32
				w = s[to]
				u = w * mp
				uw = uint64(u)
				t = uint64(w)
				w = m[0]
				pr = uint64(w)
				pr = pr * uw
				pr = pr + t
				c = pr >> 32
				for j2 := one; j2 < n; j2++ {
					w = m[j2]
					pr = uint64(w)
					pr = pr * uw
					ix = to + j2
					w = s[ix]
					t = uint64(w)
					pr = pr + t
					pr = pr + c
					ix = ix - 1
					w = uint32(pr)
					s[ix] = w
					c = pr >> 32
				}
				w = s[tn]
				t = uint64(w)
				t = t + c
				w = uint32(t)
				ix = tn - 1
				s[ix] = w
				c = t >> 32
				th = th + c
				w = uint32(th)
				s[tn] = w
			}
			br = 0
			for j3 := zero; j3 < n; j3++ {
				ix = to + j3
				w = s[ix]
				t = uint64(w)
				w = m[j3]
				pr = uint64(w)
				t = t - pr
				t = t - br
				br = t >> 63
				w = uint32(t)
				ix = do + j3
				p[ix] = w
			}
			w = s[tn]
			u = uint32(br)
			if w < u {
				for j4 := zero; j4 < n; j4++ {
					ix = to + j4
					w = s[ix]
					ix = do + j4
					p[ix] = w
				}
			}
		}
	}
}
