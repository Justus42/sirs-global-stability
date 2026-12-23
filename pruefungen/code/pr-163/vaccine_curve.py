"""Do the limits "covid below about 15 % spread, influenza 53 to 57 %" survive if the vaccine protection differs from the
protection after infection?  Largest CV of the protection after infection with an unstable equilibrium, over the
vaccination effort, for several mean durations and spreads of the vaccine protection.  Own root counter (common.py)."""
import numpy as np
from multiprocessing import Pool
from common import *
def cvmax(a):
    G, R0, s, r, cv = a; Gv = r * G; p = s * (R0 - 1) / Gv
    def bad(c):
        for k in range(5):                                  # a root almost on the axis is not resolved: move c by 0.01 %
            try: d, dv = gamma(G, c), gamma(Gv, cv or c); return unstable(force(R0, d, p, dv), d, p, dv) > 0
            except RuntimeError: c *= 1.0001
        raise RuntimeError
    cs = np.arange(.03, .80, .02); u = [bad(c) for c in cs]
    if not any(u): return 0.0
    j = max(np.nonzero(u)[0]); lo, hi = cs[j], cs[j] + .02
    for _ in range(4): m = (lo + hi) / 2; lo, hi = (m, hi) if bad(m) else (lo, m)
    return lo
if __name__ == "__main__":
    S = [0, .3, .5, .6, .7, .75, .8, .85, .9, .93, .96, .98]
    with Pool(4) as P:
        for G, R0 in ((39, 8.2), (52, 8.2), (167, 8.2), (380, 1.28)):
            for r, cv in ((1, None), (1, .3), (1, 1), (.5, None), (.5, 1), (2, None), (2, 1), (5, None), (5, 1), (50, None)):
                v = P.map(cvmax, [(G, R0, s, r, cv) for s in S], 1); j = int(np.argmax(v))
                print(f"G={G} R0={R0} vaccine protection: mean {r} x, CV {'same' if cv is None else cv} | no vaccination {100*v[0]:.1f} % | largest {100*v[j]:.1f} % at effort {S[j]} | " + " ".join(f"{100*x:.0f}" for x in v), flush=True)
