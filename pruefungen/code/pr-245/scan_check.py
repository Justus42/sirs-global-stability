"""Recomputes the author's whole grid (400 combinations, 4 spreads of the interval, 2 readings) and compares."""
import sys, itertools, collections, numpy as np
from multiprocessing import Pool
from city import City, Curve
R0S, TS, CXS, DS, CVS = (1.5, 2, 3, 5, 8), (182.5, 365, 730, 1825), (1, .7, .5, .35, .25), (.25, .5, 1, 2), (1, .5, .25, .1)

def job(a):
    grad, R0, T, cx, D = a; out = []
    for cv in CVS:
        c = City(Curve(T / 7, cx), cv, grad, R0); e = c.eq_doses(D * 7 / 365)
        if e is None: out.append((0, 0, 0, 0)); continue
        n, jump, mn = c.unstable(e, full=True)
        if abs(n - round(n)) > .1: n, jump, mn = c.unstable(e, dens=4, full=True)
        out.append((100 * e["y"], round(n), abs(n - round(n)), mn))
    return a, out

if __name__ == "__main__":
    path = sys.argv[1]; ref = {}
    for g, f in ((False, "scan.txt"), (True, "scan_leaky.txt")):
        for l in open(f"{path}/{f}").read().splitlines()[1:]:
            k, *v = l.split(" | "); ref[(g, *map(float, k.split()))] = [(float(x.split()[0]), int(x.split()[1])) for x in v]
    with Pool(4) as p: res = p.map(job, [(g, *x) for g in (False, True) for x in itertools.product(R0S, TS, CXS, DS)], chunksize=4)
    worst = 0; diff = []; cnt = collections.Counter(); amb = 0; ratios = []
    for a, out in res:
        r = ref[tuple(map(float, a)) if False else (a[0], *map(float, a[1:]))]
        for cv, o, q in zip(CVS, out, r):
            cnt[(a[0], cv, "endemic")] += o[0] > 5e-5; cnt[(a[0], cv, "unstable")] += o[1] > 0; amb += o[2] > .1
            worst = max(worst, abs(o[0] - q[0]))
            if o[1] != q[1] or abs(o[0] - q[0]) > .003 + .01 * q[0]: diff.append((a, cv, o, q))
        if not a[0] and out[0][0] > 0: ratios.append(out[3][0] / out[0][0])
        if out[0][1] > 0 and a[3] > .35: print("random intervals unstable with cx > .35:", a, out[0][:2])
    for k, v in sorted(cnt.items(), key=str): print(*k, v)
    r = np.array(ratios); r = r[r > 0]
    print("fewer infected with cv .1: ratio median", np.median(r), "below 1/2:", (r < .5).sum(), "of", len(r), "max", r.max())
    print("largest difference in infected %:", worst, "| ambiguous counts:", amb, "| disagreements:", len(diff))
    for d in diff: print("  ", d[0], d[1], *[float(f"{v:.5g}") for v in d[2]], d[3])
