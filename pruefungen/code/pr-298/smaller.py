"""Extra age differences below 1.5-fold (profiles found by contrast.py, rounded), both programs. Needs PR298 = code directory of the pull request."""
import os, sys
from cases import *
sys.path.insert(1, os.environ["PR298"])
import core, contacts as ct
cl = np.searchsorted([0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 40], np.arange(85), side="right") - 1
P = {
 "DE, 1.3-fold": ("DE", 2.43, [1.3, 1.3, 1.2, 1.1, 1.3, 1.2, 1, 1.2, 1, 1.3, 1], [1, 1, 1, 1, 1.3, 1.3, 1.2, 1, 1.3, 1, 1.1]),
 "DE, 1.2-fold": ("DE", 1.98, [1.2, 1.2, 1.2, 1.2, 1, 1, 1, 1.1, 1, 1.2, 1.1], [1, 1, 1, 1, 1, 1.2, 1.2, 1, 1.2, 1.1, 1.2]),
 "DE, 1.5-fold": ("DE", 1.98, [1.5, 1.5, 1.5, 1.5, 1.1, 1, 1, 1.5, 1.2, 1.2, 1.5], [1, 1, 1.3, 1.1, 1.1, 1.5, 1.1, 1, 1.5, 1.3, 1.5]),
 "physical, 1.5-fold": ("physical", 2.43, [1.5, 1.5, 1, 1, 1, 1.2, 1, 1, 1, 1, 1], [1.1, 1, 1.1, 1.5, 1.5, 1, 1.5, 1, 1, 1, 1]),
}
m, T = sirs(15, 130, 8), core.models("SEIRS", 365 / 15, 1 / 130, e=365 / 8)
for nm, (c, R, s, i) in P.items():
    if sys.argv[1] not in nm: continue
    s, i = np.array(s)[cl], np.array(i)[cl]
    E = E2 if c == "DE" else np.r_[np.arange(20), np.arange(20, 71, 5)]
    kw = dict(edges=E) if c == "DE" else dict(physical=True)
    cc = c if c == "DE" else None
    C = mat(c)
    say(nm, "latency 8 d, infectious 15 d, immunity 130 y, R0", R, g(m, C, R, s, i, full=True), "without:", g(m, C, R))
    a = ct.polymod("DE", width=2) if c == "DE" else ct.polymod(physical=True)
    o = core.analyse(T, a, R, s, i); say("  author's program: %+.4f/%.2f, %d right of 0" % (o["z"].real, o["z"].imag, o["unstable"]))
    n = sum(float(g(m, mats.polymod(cc, rng=np.random.default_rng(k), **kw)[0], R, s, i).split("/")[0]) > 0 for k in range(20))
    say("  participants redrawn: unstable", n, "of 20")
    if c == "DE": say("  one-year classes:", g(m, mats.polymod("DE", edges=np.r_[np.arange(20), np.arange(20, 71, 5)])[0], R, s, i))
