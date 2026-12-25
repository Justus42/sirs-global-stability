"""Own simulation of the full nonlinear model on clock time (days): people move along the clock exactly, second-order splitting.
Compared with the wave table of BERICHT.md. The random level uses eq_doses of city.py at the doses that the wave really used."""
import sys, numpy as np
from multiprocessing import Pool
from scipy.stats import gamma as Gam
from city import City, Curve

def sim(R0, T, cx, M, cv, grad, start, years=240, h=1.0, keep=60, nu=None, imp=0.0):
    k = 1 / cv**2; top = M * (1 + 8 * cv) if cv < .5 else M * 20; N = int(top / h); a = np.arange(N + 1) * h
    G = Gam.sf(a, k, scale=M / k); dose = np.where(G[:-1] > 1e-300, 1 - G[1:] / np.maximum(G[:-1], 1e-300), 1.0); dose[-1] = 1
    P = Gam.sf(a, 1 / cx**2, scale=T * cx**2); lose = np.where(P[:-1] > 1e-300, 1 - P[1:] / np.maximum(P[:-1], 1e-300), 1.0)
    sig = 1 - (P[:-1] + P[1:]) / 2; g = 1 / 7; b = R0 * g; rec = 1 - np.exp(-g * h)
    y = start; w = (a[:-1] < M) * 1.0 if start >= .01 else G[:-1] * h; w = w / w.sum() * (1 - y)     # large starts: clocks spread evenly over [0, M]
    p = w * (P[:-1] + P[1:]) / 2 if not grad else w.copy(); s = w - p if not grad else None
    n = int(years * 365 / h); nk = int(keep * 365 / h); Y = np.empty(nk); D = 0.0
    for i in range(n):
        S = (sig @ p) if grad else s.sum()
        ym = y * np.exp((b * S - g) * h / 2) + imp * h / 2; F = b * ym
        if grad: l = -p * np.expm1(-F * h * sig); q = p - l; inf = l.sum()              # expm1: exact also in very deep troughs
        else:
            r1 = -np.expm1(-F * h); r = 1 - r1; inf = s.sum() * r1 + (p * lose).sum() * r1 / 2
            q = p * (1 - lose); s = s * r + p * lose * (1 + r) / 2
        dq = q * dose; d = dq.sum(); q = q - dq
        if not grad: ds = s * dose; d += ds.sum(); s = s - ds
        out = y * rec + inf * (1 - np.exp(-g * h / 2)); y = y + inf - out
        p = np.concatenate([[d + out], q[:-1]]); p[-1] += q[-1]
        if not grad: s = np.concatenate([[0.0], s[:-1]])
        j = i - (n - nk)
        if j >= 0: Y[j] = y; D += d
    D = D / (nk * h) * 365
    m = Y.mean(); up = np.nonzero((Y[:-1] < m) & (Y[1:] >= m))[0]; per = np.diff(up).mean() * h if len(up) > 2 and Y.max() > 1.01 * Y.min() else 0
    return 100 * m, 100 * Y.max(), 100 * Y.min(), per, D

CASES = [(2, 365, 1, .5), (2, 365, .7, .5), (3, 730, 1, .5), (3, 365, .5, .5), (5, 365, .7, 1), (3, 182.5, .5, 1), (3, 730, .5, .25), (8, 365, .5, 1)]
def job(a):
    grad, (R0, T, cx, D), cv, start, h = a
    c = City(Curve(T / 7, cx), cv, grad, R0); e = c.eq_doses(D * 7 / 365)
    r = sim(R0, T, cx, e["M"] * 7, cv, grad, start or e["y"] * 1.3, h=h)
    q = City(Curve(T / 7, cx), 1, grad, R0).eq_doses(r[4] * 7 / 365)
    return a, e, r, 100 * q["y"]

if __name__ == "__main__":
    jobs = [(g, c, cv, st, 1.0) for g in (False, True) for c in CASES for cv in (.1, .25) for st in (None, 1e-4)]
    jobs += [(False, (3, 365, .5, .5), .15, st, 1.0) for st in (None, 1e-4)] + [(False, CASES[0], .1, None, .5), (False, CASES[3], .1, None, .5)]
    print("gradual R0 T cx doses | cv start h | equilibrium % | wave: mean peak trough period doses | random level at these doses")
    if 'special' in sys.argv: jobs = [(g, c, cv, st, 1.0) for g, c, cv in ((False, CASES[6], .1), (True, CASES[6], .1), (False, CASES[3], .15)) for st in (.01, .2)]
    with Pool(4) as p:
        for a, e, r, q in p.imap(job, jobs):
            print(int(a[0]), *a[1], "|", a[2], "near eq" if a[3] is None else a[3], a[4], f"| {100*e['y']:.3f} | {r[0]:.3f} {r[1]:.3f} {r[2]:.2g} {r[3]:.0f} {r[4]:.3f} | {q:.3f}", "" if r[0] < q else "MEAN ABOVE RANDOM", flush=True)
