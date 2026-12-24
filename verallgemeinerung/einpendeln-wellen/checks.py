"""Checks prompted by pruefungen/pr-182.md: slow part when vaccine protection has another duration, rising peaks, chain of cities, troughs."""
import numpy as np
from model import Sairs, sirs
from network import region, run
Y = 365.25


def peak(t, I):
    k = np.where((I[1:-1] > I[:-2]) & (I[1:-1] >= I[2:]))[0] + 1
    return [(round(t[j]), I[j]) for j in k]


def visible(s, fac):
    """Slowest decay rate seen in the infected.  With equal protection the root -de belongs to the split of the immune only."""
    e = s.eig()
    e = e[np.abs(e.real) < .5 * s.ga]                 # drop the fast stage mode
    if fac == 1:
        e = np.delete(e, np.argmin(np.abs(e + s.de)))
    return -e.real.max()


def main():
    R0, d, im = 8.2, 7., 3.2 * Y
    print("== R0 8.2, 3.2 years.  halfS = days until swings halve, halfL = same for the slowest visible part; years until within 20 % / 5 % (from 1 per million; from the equilibrium without vaccination); low = trough per million; I/I* after 10 years")
    s0 = sirs(R0, d, im)
    eq0 = [np.log(s0.eq[0]), np.log(s0.eq[1]), s0.eq[2], 0.]
    for fac in (1, .5, 2, 5):
        for q in (0, .25, .5, .75, .9) if fac == 1 else (.25, .5, .75):
            s = sirs(R0, d, im, q * (R0 - 1) / (im * fac), im * fac)
            o = s.eig()
            o = o[np.abs(o.imag) > 0]
            out = []
            for st in (None, eq0):
                r = s.run(120 * Y, start=st)
                I = np.exp(r.y[0]) + np.exp(r.y[1])
                rel = I / (s.eq[0] + s.eq[1])
                for tol in (.2, .05):
                    w = np.where(np.abs(rel - 1) > tol)[0]
                    out.append(r.t[w[-1]] / Y if len(w) else 0)
                if st is None:
                    low, r10 = 1e6 * I[np.argmax(I):].min(), rel[np.searchsorted(r.t, 10 * Y)]
            print("vaccine x%.1f q=%.2f  halfS %4.0f  halfL %5.0f  start %5.1f / %5.1f  from equilibrium %5.1f / %5.1f  low %.2g  I/I*(10 y) %.2f"
                  % (fac, q, np.log(2) / -o.real.max(), np.log(2) / visible(s, fac), *out, low, r10))

    print("\n== vaccinated wane slower (x5), R0 3, 1 year, start 60 % vaccinated, .1 % infected, no further vaccination: peaks in %")
    s = sirs(3., 7., Y, 0., 5 * Y)
    r = s.run(8 * Y, start=[np.log(5e-4), np.log(5e-4), 0., .6])
    print(" ".join("%.3f" % (100 * p) for _, p in peak(r.t, np.exp(r.y[0]) + np.exp(r.y[1]))[:7]))

    print("\n== two stages of 3.5 days, only the second infectious, R0 3, 1 year, all infected in stage two, x just above 1/R0: peaks / equilibrium")
    s = Sairs(3., 1 / 3.5, 0., 1 / 3.5, 1 / Y, 0., None, 0.)
    for m in (1.0, 1.05, 1.1, 1.3):
        for x in (1.001, 1.01, 1.03):
            i = m * (s.eq[0] + s.eq[1])
            r = s.run(3 * Y, start=[np.log(1e-9), np.log(i), 1 - x / 3 - i, 0.], n=400)
            p = [v / (s.eq[0] + s.eq[1]) for _, v in peak(r.t, np.exp(r.y[0]) + np.exp(r.y[1]))[:3]]
            print("I(0)=%.2f I*, x=%.3f/R0: %s%s" % (m, x, " ".join("%.4f" % v for v in p), "  RISING" if len(p) > 1 and p[1] > p[0] * 1.0001 else ""))

    print("\n== total over the region, all peaks in % (day)")
    show = lambda r, N: " ".join("%.3f(%d)" % (100 * p, t) for t, p in peak(r.t, N @ np.exp(r.y[:len(N)]))[:6])
    W, ga, de, N = region(1e-6, 3., 7., Y, .3)
    print("ten unequal cities, eps 1e-6, seeded in the largest:", show(run(W, ga, de, 0 * N, N, 5 * Y), N))
    W, ga, de, N = region(1e-6, 3., 7., Y, 0.)
    for nm, k in (("largest", None), ("smallest", int(np.argmin(N)))):
        print("ten equal cities, eps 1e-6, seeded in the %s:" % nm, show(run(W, ga, de, 0 * N, N, 5 * Y, seed=k), N))

    print("\n== 40 equal cities, seeded at one end: days between the first peaks of first and last city")
    m = 40
    A = np.roll(np.eye(m), 1, 1) + np.roll(np.eye(m), -1, 1)
    A[0, -1] = A[-1, 0] = 0
    N = np.full(m, 1 / m)
    for eps in (.01, .1):
        for nm, W in (("chain", (1 - eps) * np.eye(m) + eps * A / A.sum(1).max()), ("all mixed", (1 - eps) * np.eye(m) + eps / m)):
            W = W + np.diag(1 - W.sum(1))
            r = run(W * 3 / 7, np.full(m, 1 / 7), np.full(m, 1 / Y), np.zeros(m), N, 1.5 * Y, seed=0)
            t = [r.t[np.argmax(c)] for c in np.exp(r.y[:m])]
            print("%-10s eps=%.2f  %d days" % (nm, eps, max(t) - min(t)))
    W = np.array([[1 - 1e-4 * .95, 1e-4 * .95], [1e-4 * .05, 1 - 1e-4 * .05]])
    N = np.array([.05, .95])
    print("two cities, 5 and 95 %, eps 1e-4, seeded in the small one:", show(run(W * 3 / 7, np.full(2, 1 / 7), np.full(2, 1 / Y), np.zeros(2), N, 3 * Y, seed=0), N))


if __name__ == "__main__":
    main()
