"""Grid of rates: endemic level and stability for random (cv 1), medium (0.5, 0.25) and regular (0.1) intervals
at the same number of doses. Usage: scan.py [leaky]"""
import sys, itertools
from multiprocessing import Pool
from model import City

LEAKY = "leaky" in sys.argv
R0S, TS, CXS, DS, CVS = (1.5, 2, 3, 5, 8), (182.5, 365, 730, 1825), (1, .7, .5, .35, .25), (.25, .5, 1, 2), (1, .5, .25, .1)


def job(a):
    R0, T, cx, D = a
    out = []
    for cv in CVS:
        c = City(R0, T, cx, cv=cv, leaky=LEAKY, h=0.5, amax=32768 if cv == 1 else 16384)
        e = c.for_doses(D / 365)
        if e is None: out.append((0.0, 0, 0)); continue
        nz, _ = c.stability(e, want_root=False)
        out.append((e["y"], round(nz), e["M"]))
    return a, out


if __name__ == "__main__":
    with Pool(4) as p:
        print("R0 T cx doses | per cv in", CVS, ": infected %, zeros right, mean interval")
        for a, out in p.imap(job, list(itertools.product(R0S, TS, CXS, DS)), chunksize=4):
            print(*a, "|", " | ".join(f"{100*y:.4f} {z} {m:.0f}" for y, z, m in out), flush=True)
