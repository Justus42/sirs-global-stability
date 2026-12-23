"""Vaccination at fixed R0: does it switch waves on or off?  Types A and B."""
from multiprocessing import Pool
import numpy as np
from model import *

def pA(R0, G, s):          # s = share of the way to elimination, 0..1
    return s * (R0 - 1) / G

def pB(R0, G, k, s):
    lo, hi = 0.0, 50.0 / G * R0
    f = lambda p: 1 - p * surv(np.array([p + 0j]), G, k)[0].real - 1 / R0
    while f(hi) > 0: hi *= 2
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if f(m) > 0 else (lo, m)
    return s * lo

S = np.linspace(0, .98, 50)
def job(a):
    t, G, cv, R0 = a; k = cv**-2
    if t == "A": u = [unstable(R0, G, k, pA(R0, G, s)) > 0 for s in S]
    else: u = [unstable_B(R0, G, k, pB(R0, G, k, s)) > 0 for s in S]
    return "".join("#" if x else "." for x in u)

if __name__ == "__main__":
    print("columns: vaccination effort from 0 to 98 % of the rate that eliminates; # = waves, . = stable")
    jobs = [(t, G, cv, r) for t in "AB" for G in (20, 52, 380) for cv in (.1, .2, .3, .4, .5) for r in (1.28, 2, 3, 5, 8.2)]
    with Pool(4) as P: res = P.map(job, jobs, 4)
    on = {"A": 0, "B": 0}
    for j, r in zip(jobs, res):
        if "#" in r: print(f"{j[0]} G={j[1]:4d} CV={j[2]} R0={j[3]:5.2f} {r}")
        on[j[0]] += r[0] == "." and "#" in r
    print("cases where vaccination switches waves ON:", on, "of", len(jobs) // 2, "each")
