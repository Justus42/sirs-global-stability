"""The 12 grid cases of vaccination.py (type A) in which vaccination destabilises the equilibrium: are there waves
without vaccination, and is the peak with vaccination higher?  12 starts each, whole numbers of stages next to the
CV of the grid.  Efforts: 0 and the middle of the unstable range.  A hint, not evidence."""
from multiprocessing import Pool
import numpy as np
from model import unstable
from starts import run, outbreak, equilibrium

CASES = [(52, .1, 8.2), (52, .2, 3), (52, .3, 2), (380, .1, 3), (380, .1, 5), (380, .1, 8.2), (380, .2, 2),
         (380, .2, 3), (380, .3, 1.28), (380, .3, 2), (380, .4, 1.28), (380, .5, 1.28)]

def starts(R0, T, K, p):
    i0 = equilibrium(R0, T, p); prof = np.full(K, T / K * (i0 + p / R0))
    near = np.r_[np.log(i0) + .05, prof]
    small = [np.r_[np.log(i0) + np.log(f), prof] for f in (.5, .1, .01, 1e-4)]
    out = [outbreak(K, i, m) for i, m in ((1e-6, 0), (1e-4, 0), (1e-2, 0), (1e-4, .3), (1e-4, .5))]
    lump = outbreak(K, 1e-4); lump[1] = .6
    late = outbreak(K, 1e-4); late[K // 2] = .6
    return [near] + small + out + [lump, late]

def one(a):
    j, e, p, n = a; T, cv, R0 = CASES[j]; K = round(cv**-2)
    return j, e, run(R0, T, K, p, starts(R0, T, K, p)[n], chunk=40, chunks=30)[:5]

if __name__ == "__main__":
    jobs = []; info = {}
    for j, (T, cv, R0) in enumerate(CASES):
        K = round(cv**-2); E = np.linspace(0, .99, 100)
        u = [unstable(R0, T, K, e * (R0 - 1) / T) > 0 for e in E]
        bad = E[u]; mid = float(np.median(bad)) if len(bad) else None
        info[j] = (K, u[0], bad.min() if len(bad) else None, bad.max() if len(bad) else None)
        for e in ([0] if mid is None else [0, mid]):
            jobs += [(j, e, e * (R0 - 1) / T, n) for n in range(12)]
    with Pool(4) as P: res = P.map(one, jobs[::-1], 1)
    for j, (T, cv, R0) in enumerate(CASES):
        K, u0, a, b = info[j]
        print(f"T={T} K={K} (CV {K**-.5:.2f}) R0={R0}: equilibrium without vaccination {'unstable' if u0 else 'stable'}, unstable for efforts {a} to {b}")
        for e in sorted({x[1] for x in res if x[0] == j}):
            r = [x[2] for x in res if x[0] == j and x[1] == e]; w = [x for x in r if x[0] == "WAVES"]
            c = [sum(x[0] == k for x in r) for k in ("calm", "WAVES", "undecided")]
            print(f"   effort {e:.2f}: calm {c[0]}, waves {c[1]}, undecided {c[2]} of 12, equilibrium {100*equilibrium(R0,T,e*(R0-1)/T):.4f} %"
                  + (f", wave peaks {100*min(x[2] for x in w):.3f} to {100*max(x[2] for x in w):.3f} %, lowest trough {100*min(x[3] for x in w):.1e} %" if w else ""))
