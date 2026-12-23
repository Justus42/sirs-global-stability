"""Several cities, type A.  (a) repo example of two cities: control and effect of
vaccination.  (b) realistic pairs: both cities calm on their own - does coupling, or
vaccination in one city only, create waves?"""
from multiprocessing import Pool
import numpy as np
from model import *
from theorem_check import unstable_net

def net(Rm, p, G, k, Gv=None, kv=None):
    n = len(p); f = lambda v: np.full(n, float(v)) if np.ndim(v) == 0 else np.array(v, float)
    G, k = f(G), f(k); Gv = G if Gv is None else f(Gv); kv = k if kv is None else f(kv)
    return unstable_net(np.array(Rm, float), np.array(p, float), G, k, Gv, kv)

def pair(R1, R2, c):    # share c of each city's contacts with the other
    return [[R1 * (1 - c), R1 * c], [R2 * c, R2 * (1 - c)]]

def job(a):
    G, cv, R1, R2, c = a; k = cv**-2; u = lambda *q: net(pair(R1, R2, c), q, G, k)
    p1, p2 = (R1 - 1) / G, (R2 - 1) / G; S = (0, .25, .5, .75, .95)
    lone = [unstable(R, G, k) for R in (R1, R2)]
    f = lambda x: "-" if x < 0 else ".#"[x > 0]
    return a, f(lone[0]) + f(lone[1]), "".join(f(u(s * p1, 0)) for s in S), "".join(f(u(0, s * p2)) for s in S), "".join(f(u(s * p1, s * p2)) for s in S)

if __name__ == "__main__":
    w1, w2 = 104 / 200, 134909316480 / 1143300031 / 200
    ex = lambda q1, q2: net([[w1, w1], [w2, w2]], [q1 / 200, q2 / 200], 600, 3)
    print("repo example: city 1 alone", unstable(2 * w1, 600, 3), "city 2 alone", unstable(2 * w2, 600, 3), "coupled", ex(0, 0), "(expected 0, 0, 2)")
    print("  same, both vaccinated at rate q (per T/3):", [(q, ex(q, q)) for q in (0, .002, .005, .01, .02, .03)])
    for c in (.001, .1, .5):
        print("identical cities, coupling", c, ": unstable roots (0 or 2 expected as single city: 0, 2):",
              net(pair(2, 2, c), [0, 0], 52, .3**-2), net(pair(2, 2, c), [0, 0], 52, .2**-2),
              "| single:", unstable(2, 52, .3**-2), unstable(2, 52, .2**-2))
    jobs = [(G, cv, R1, R2, c) for G in (52, 380) for cv in (.2, .3, .4) for (R1, R2) in ((1.28, 1.28), (1.28, 2), (2, 3), (2, 5), (3, 3), (3, 8.2)) for c in (.01, .1)]
    with Pool(4) as P: res = P.map(job, jobs, 1)
    print("G CV R1 R2 coupling | alone 1,2 | only city 1 vaccinated 0..95 % | only city 2 | both   (# waves, . calm, - disease gone)")
    for a, *r in res:
        if "#" in "".join(r): print(*a, "|", " | ".join(r))
    calm = [r for _, *r in res if r[0] == ".."]
    print("both calm alone:", len(calm), "of", len(res), "; coupled without vaccination waves:", sum(r[1][0] == "#" for r in calm),
          "; waves after vaccinating only one city:", sum(r[1][0] == "." and "#" in r[1] + r[2] for r in calm),
          "; after vaccinating both:", sum(r[1][0] == "." and "#" in r[3] for r in calm))
