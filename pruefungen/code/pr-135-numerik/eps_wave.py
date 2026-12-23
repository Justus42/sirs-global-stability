"""The wave of section 3 of the claim: 200 pairs, rates given by formulas in eps. Same method as fourier.py.

Start: own solution of the limit model (limit_ring.py), nothing from the files for this case.
Usage: eps_wave.py N eps...
"""
import sys

import mpmath as mp
import numpy as np

from common import BUILD
from fourier import LD, Pair, digits, resample, solve, states
from model import derived

mp.mp.dps = 60
n, m, c = 200, mp.mpf(399) / 10, mp.mpf(5694) / 10000


def pair_eps(eps):
    k = mp.sqrt(1 - 2 * m * eps**2)
    M = dict(muS=1 / eps, gamma=k / eps, delta=k / eps, muI=(1 - k) / eps, muR=(1 - k) / eps)
    d = 2 * eps / (c + eps)
    C = dict(muS=eps**2, gamma=1 / (2 * eps), muI=1 / (2 * eps), delta=d, muR=1 - d)
    FM, FC, xM, xC = 1 / (2 * m * eps**2), c + eps, 1 / (1 + eps), eps**2 / (eps**2 + c)
    yM, yC = xM * FM * eps, xC * FC * eps
    p = Pair(n, M, C, FM / yC, FC / yM)
    e = p.eq
    err = max(abs(e["M"][0] / xM - 1), abs(e["C"][0] / xC - 1), abs(e["M_F"] / FM - 1), abs(e["C_F"] / FC - 1))
    pos = all(v > 0 for q in (M, C) for v in q.values())
    print(f"eps {mp.nstr(eps, 3)}: rates positive {pos}, stated equilibrium off by {mp.nstr(err, 2)}, "
          f"R0 {mp.nstr(1 / mp.sqrt(xM * xC), 6)}, M: muS/(2 q1) = {mp.nstr(M['muS'] / (2 * derived(M)[3]), 4)}")
    return p


if __name__ == "__main__":
    N = int(sys.argv[1])
    d = np.load(f"{BUILD}/limit_ring.npz")
    # for eps -> 0 the incidences of M and C are V and V R
    a, b, T = resample(d["V"], N), resample(d["V"] * d["R"], N), d["T"]
    for s in sys.argv[2:]:
        p = pair_eps(mp.mpf(s))
        for N2 in (N, 2 * N):
            a1, b1, T1, h = solve(p, resample(a, N2), resample(b, N2), T, verbose=False, maxit=25)
            st = states(p, a1, b1, T1)
            ok = h[-1][1] < 1e-9 and h[-1][0] < 1e-6  # rounding: the residual of M is amplified by about 1e-19/eps^2
            print(f"   N={N2}: {'solved' if ok else 'NOT SOLVED'}, {len(h)} steps, residual {h[-1][0]:.1e}, last step {h[-1][1]:.1e}, "
                  f"period {digits(T1)}, ln(y_C/y*) {np.log(float(st[4].min())):.5f} .. {np.log(float(st[4].max())):.5f}, "
                  f"tail {float(abs(np.fft.rfft(b1))[-5:].max() / N2):.0e}", flush=True)
            if ok:
                a, b, T = a1, b1, T1
        if ok:
            np.savez(f"{BUILD}/eps_{s}.npz", a=a, b=b, T=T)
