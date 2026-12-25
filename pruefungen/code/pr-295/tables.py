"""Recompute the 'perfect data' table of section 3 with the linear criterion of waves.py (reported numbers in brackets)."""
import numpy as np
import waves as W


def run(name, q, years, imm, rep, free=False):
    D = 1/np.array(imm, float); t, S, I, U = W.orbit(q, years, D)
    print(name)
    for j, (x, r) in enumerate(zip(imm, rep)):
        v, r0, k, m = W.misfit(t, S, I, U[j], D[j], free)
        extra = f", assumed/true infections {k:.2f}" if free else ""
        print(f"   {x:5.2f} y: {v:.1e} [{r}]{extra}" + (f"   even with nobody immune at the start min S = {(1-I-U[j]).min():.3f}" if not np.isfinite(v) else ""))


def settle(q, years):
    t, S, I, U = W.orbit(q, years, [1.]); return dict(q, s=S[-1], l=np.log(I[-1]))


A = dict(R0=2., g=365/7, d=1., c=np.zeros(2), s=.999, l=np.log(1e-3))
W.lbeta = lambda t, q: np.log(1+q["a"]*np.cos(2*np.pi*t))
A["a"] = .1; C = dict(A, R0=5., g=365/14, d=.1, a=.2, s=.24)
run("after introduction, 6 years", A, 6, [.9, 1, 1.25, 1.5, 2], ["1.8e-2", "0", "4.8e-2", "0.13", "impossible"])
B = settle(dict(A, s=.6, l=np.log(.01)), 60)
run("annual wave", B, 6, [.25, .5, 1, 1.5, 2], ["0", "0", "0", "0", "impossible"])
C = settle(C, 300)
run("two-year wave", C, 6, [8, 10, 12], ["9.2e-2", "0", "7.5e-2"])
run("two-year wave, reporting unknown", C, 4, [6, 10, 14, 40], ["0.6e-2", "0", "0.3e-2", "0.7e-2"], True)
