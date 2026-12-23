"""First method for the stability: exponents by collocation, on several grids, and their number to the right of a line (argument principle).
usage: floquet_modes.py in.npz n line [N rho ...]"""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block  # noqa: E402
import sigma  # noqa: E402
import wave as wv  # noqa: E402

d, n, line = np.load(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
G0 = wv.Grid(len(d['l']), float(d['w']), float(d['rho']))
g = sys.argv[4:]
for N, rho in zip(g[::2], g[1::2]):
    G = wv.Grid(int(N), .5, float(rho))
    l, q, nr, st = block.wave(G, G0.ev(G.t)@d['l'], d['q'], n)
    op = block.Op(G, st, n)
    ex = block.exponents(op, -1.2)
    print('N %s rho %s residual %.0e: ' % (N, rho, nr)+'  '.join('%.6f%+.6fi' % (z.real, z.imag) for z, _ in ex[:6]), flush=True)
    if N == g[0]:
        print('   exponents with Re > %g, |Im| < 60: %.4f (the trivial one 0 included)' % (line, sigma.count(op, line, 4., 60.)), flush=True)
