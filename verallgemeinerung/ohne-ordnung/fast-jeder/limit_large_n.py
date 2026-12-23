"""Limit ring (m, c only) for large n: largest real and complex exponent along the family of waves, at fixed n, falling amplitude H.
usage: limit_large_n.py n rho N dH H_min"""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block  # noqa: E402
import sigma  # noqa: E402
import wave as wv  # noqa: E402

n, rho, N, dH, Hmin = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
G = wv.Grid(N, .5, rho)
l, par = wv.front_guess(G, n, 8)
l, par, nr = wv.newton(wv.limit_step(G, n), G, l, par, np.eye(2), Hfix=G.H(l), it=40)
assert nr < 1e-8, nr
hist, cur, d = [(G.H(l), l, par)], None, dH
while hist[-1][0] > Hmin and d > dH/100:
    H = max(hist[-1][0]-d, Hmin)
    g, p0 = l, par
    if len(hist) > 1:
        (Ha, la, pa), (Hb, lb, pb) = hist[-2:]
        a = (H-Hb)/(Hb-Ha)
        g, p0 = lb+a*(lb-la), pb+a*(pb-pa)
    l1, par1, nr = wv.newton(wv.limit_step(G, n), G, g, p0, np.eye(2), Hfix=H, it=25)
    if nr > 1e-8 or np.abs(l1-g).max() > 1.5:
        d /= 2
        continue
    l, par = l1, par1
    hist = hist[-1:]+[(H, l, par)]
    m, c = np.exp(par)
    op = sigma.Limit(G, l, m, c, n)
    if cur is None or len(hist) % 1 == 0:
        z = [block.refine(op, *t) for z0 in (.1+3.5j, .1+4.5j) for t in block.near(op, z0, 3)]
        z = [t[0] for t in z if t[2] and abs(t[0].imag) > .1]
        cur = max(z, key=lambda t: t.real)
    r = block.real_roots(op, -.4, .6, 24)
    print('n %d H %.4f m/n %.4f c*n %.3f ln phi %.2f..%.2f  complex %.4f%+.3fi  real %s' % (
        n, H, m/n, c*n, l.min(), l.max(), cur.real, abs(cur.imag), ' '.join('%.3f' % x for x in r)), flush=True)
