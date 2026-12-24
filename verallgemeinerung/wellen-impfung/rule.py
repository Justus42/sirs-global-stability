"""Simple rule for small F = R0 i* (leading order, own derivation):
   w = sqrt(F),  growth rate = (1/2) [ w * (-E sin(w T)) - F - p (1 - E cos(w T_v)) ],
where T, T_v are the random durations of natural and vaccine protection.
Waves iff that is positive.  First term: returning cohorts, second and third damping.
Compared here with the exact root count (type A)."""
from multiprocessing import Pool
import numpy as np
from model import *

def growth(R0, G, k, p, Gv, kv):
    F = force(R0, G, p, Gv); w = np.sqrt(F); z = np.array([1j * w])
    a, b = dens(z, G, k)[0], dens(z, Gv, kv)[0]
    return .5 * (w * a.imag - F - p * (1 - b.real))

def job(seed):
    r = np.random.default_rng(seed); n = np.zeros((2, 2, 2), int)
    for _ in range(150):
        G = 10**r.uniform(1.2, 3); k = r.uniform(.08, .6)**-2
        Gv = G * 10**r.uniform(-.7, .5); kv = r.uniform(.08, 1)**-2
        R0 = 1 + 10**r.uniform(-1.3, .9); p = r.choice([0, r.uniform(0, .95)]) * (R0 - 1) / Gv
        n[int(p > 0), int(growth(R0, G, k, p, Gv, kv) > 0), int(unstable(R0, G, k, p, Gv, kv) > 0)] += 1
    return n

if __name__ == "__main__":
    with Pool(4) as P: n = sum(P.map(job, range(60)))
    for v in (0, 1):
        print("with vaccination" if v else "no vaccination  ", ": rule calm/exact calm", n[v, 0, 0], "| rule calm/exact waves", n[v, 0, 1],
              "| rule waves/exact calm", n[v, 1, 0], "| rule waves/exact waves", n[v, 1, 1])
