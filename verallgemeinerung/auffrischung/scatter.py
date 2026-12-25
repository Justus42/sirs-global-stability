"""How much scatter of the interval removes the instability when protection lasts much longer than the infection?
Largest cv of the interval with an unstable equilibrium (steps of 7 %), and that scatter in units of 1 / w0
(w0 = sqrt(F gamma), 2 pi / w0 = natural epidemic period). Doses per mean protection time fixed; all-or-nothing loss."""
import numpy as np
from multiprocessing import Pool
from model import City


def job(a):
    R0, cx, D, f = a
    T = 7 * f; best = None
    for cv in np.geomspace(.45, .02, 47):
        c = City(R0, T, cx, cv=cv, h=T / 1500, amax=8 * T / min(1, D) if cv > .2 else 5 * T / min(1, D))
        e = c.for_doses(D / T)
        if e is not None and round(c.stability(e, pad=2 ** 17, want_root=False)[0]) > 0: best = (cv, e); break
    return a, best


if __name__ == "__main__":
    J = [(R0, cx, D, f) for R0, cx, D in ((2, 1, .5), (1.5, 1, .3), (3, .5, .5), (3, 1, 1), (5, 1, 1)) for f in (26, 52, 104, 208, 416)]
    print("R0 cx doses per T | T / infectious period | largest unstable cv | interval M in infectious periods | cv M w0")
    with Pool(4) as p:
        for (R0, cx, D, f), b in p.imap(job, J, chunksize=1):
            print(R0, cx, D, f"| {f:4d} |", "none down to 0.02" if b is None else f"{b[0]:.3f} | {b[1]['M']/7:.0f} | {b[0]*b[1]['M']*np.sqrt(b[1]['F']/7):.2f}", flush=True)
