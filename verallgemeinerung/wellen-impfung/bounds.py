"""Largest spread of the immunity duration with an unstable EQUILIBRIUM: ranges used in BERICHT.md for covid and
influenza, without vaccination and the largest value over 25 vaccination rates (type A, vaccine protection with the
same distribution)."""
from multiprocessing import Pool
import numpy as np
from model import *
from survey import courses

def job(a):
    c, G, R0, e = a
    co = courses[c]
    return cv_max(R0, G, p=e * (R0 - 1) / G, course=co, lo=.01)

if __name__ == "__main__":
    E = np.linspace(0, .99, 25)
    with Pool(4) as P:
        for name, R0s, GS in (("covid", (8.2,), (39, 52, 167)), ("influenza", (1.28, 1.5, 2), (380, 760))):
            for c in courses:
                for G in GS:
                    for R0 in R0s:
                        v = P.map(job, [(c, G, R0, e) for e in E])
                        print(f"{name:10s}{c:26s} G={G:4d} R0={R0:4.2f} | no vaccination {100*v[0]:5.1f} % | largest with vaccination {100*max(v):5.1f} % at {E[int(np.argmax(v))]:.2f} of the elimination rate", flush=True)
