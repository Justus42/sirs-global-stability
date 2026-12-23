"""Limit ring: follow the wave at fixed n to smaller amplitude H = mean(phi-1-ln phi) and print the largest multipliers.
usage: scan_limit.py n rho N H_start dH H_min [steps]"""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ring  # noqa: E402
import wave as wv  # noqa: E402


def follow(n, rho, N, H0, dH, Hmin, steps=40, ratio=8, pr=5):
    G = wv.Grid(N, .5, rho)
    l, par = wv.front_guess(G, n, ratio)
    l, par, nr = wv.newton(wv.limit_step(G, n), G, l, par, np.eye(2), Hfix=G.H(l), it=40)
    assert nr < 1e-8, nr
    hist, H, d, out = [(G.H(l), l, par)], G.H(l), dH, []
    while H > Hmin:
        H1 = max(hist[-1][0]-d, Hmin)
        g, p0 = l, par
        if len(hist) > 1:
            (Ha, la, pa), (Hb, lb, pb) = hist[-2:]
            a = (H1-Hb)/(Hb-Ha)
            g, p0 = lb+a*(lb-la), pb+a*(pb-pa)
        l1, par1, nr = wv.newton(wv.limit_step(G, n), G, g, p0, np.eye(2), Hfix=H1, it=25)
        if nr > 1e-8 or np.abs(l1-g).max() > 1.5:
            d /= 2
            if d < dH/200:
                print('stop below H %.5f' % H, flush=True)
                break
            continue
        H, l, par = H1, l1, par1
        hist = hist[-1:]+[(H, l, par)]
        d = min(dH, 1.5*d)
        if H <= H0+1e-12:
            m, c = np.exp(par)
            mu, err, _ = ring.multipliers(G, l, m, c, n, steps)
            out.append((H, m, c, mu, l))
            print('n %g H %.5f m %.6g c %.6g ln phi %.3f..%.3f closing %.0e  ' % (n, H, m, c, l.min(), l.max(), err)
                  + ' '.join('%.3f%+.3fi(%.4f)' % (z.real, z.imag, abs(z)) for z in mu[:pr]), flush=True)
    return G, out


if __name__ == '__main__':
    a = sys.argv
    follow(int(a[1]), float(a[2]), int(a[3]), *map(float, a[4:7]), steps=int(a[7]) if len(a) > 7 else 40)
