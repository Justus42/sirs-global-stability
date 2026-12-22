"""Check of PR 55, theorems 3 and 4, waiting times of 5c, and the rate de R0/3 of 5d. Own code."""
import math, sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from pr055_core import endemic, rate, grow, rho


def flow(W, ga, de, y0, z0, t):
    n = len(ga)

    def rhs(_, s):
        y, z = s[:n], s[n:]
        g = (1 - y - z) * (W @ y)
        return np.r_[g - ga * y, ga * y - de * z]

    def jac(_, s):
        y, z = s[:n], s[n:]
        f = np.diag(W @ y)
        return np.block([[(1 - y - z)[:, None] * W - f - np.diag(ga), -f], [np.diag(ga), -np.diag(de)]])
    s = solve_ivp(rhs, (0, t[-1]), np.r_[y0, z0], method="LSODA", jac=jac, rtol=1e-10, atol=np.r_[np.full(n, 1e-32), np.full(n, 1e-13)], t_eval=t)
    assert s.success
    return s.y


def dist(W, ga, de, y0, z0, t):
    y = endemic(W, ga, de)
    e = np.r_[y, ga * y / de]
    v = flow(W, ga, de, y0, z0, t) - e[:, None]
    n = len(ga)
    return np.maximum(np.abs(v).max(0), np.abs(v[:n] + v[n:]).max(0))


def theorems():
    rng = np.random.default_rng(255)
    print("Theorems 3 and 4: starts with y in one city only, z = 0 / z = 1-y (nobody susceptible) / random; Y0 = 1e-2 ... 1e-14")
    for n, ring in ((1, 0), (2, 0), (3, 1), (5, 1)):
        W, ga, de = np.exp(rng.normal(0, .7, (n, n))), np.exp(rng.normal(0, .5, n)), np.exp(rng.normal(-1, .5, n))
        if ring:
            W = W * np.roll(np.eye(n), 1, axis=1)
        W = W * 2.5 / rho(W, ga)
        r, a = grow(W, ga), rate(W, ga, de)
        al = .9 * a
        lo, hi, con, con_wrong = np.inf, -np.inf, [], []
        for Y0 in 10. ** -np.arange(2, 15, 2):
            T = math.log(1 / Y0) / r + 40 / a + 20 / de.min()
            t = np.linspace(0, T, 20001)
            c = cw = 0
            for city in range(n):
                y0 = np.zeros(n)
                y0[city] = Y0
                for z0 in (np.zeros(n), 1 - y0, (1 - y0) * rng.random(n)):
                    d = dist(W, ga, de, y0, z0, t)
                    last = t[np.nonzero(d > .01)[0][-1]] - math.log(1 / Y0) / r
                    lo, hi = min(lo, last), max(hi, last)
                    ok = d > 1e-9
                    c = max(c, (d * np.exp(al * t))[ok].max() * Y0 ** (al / r))
                    cw = max(cw, (d * np.exp(al * t))[ok].max() * Y0 ** (.7 * al / r))
            con.append(c)
            con_wrong.append(cw)
        print(f"  n={n} ring={ring} r={r:.3f} a*={a:.3f}: T - ln(1/Y0)/r between {lo:.2f} and {hi:.2f}")
        print("     constant of theorem 4 for Y0 = 1e-2 ... 1e-14: " + " ".join(f"{c:.2f}" for c in con) + "   control, exponent 30% smaller: " + " ".join(f"{c:.3g}" for c in con_wrong))


def waiting():
    print("5c waiting time, slope of r_k T in ln(1/eps); start only in city 1")
    E = (1e-3, 1e-5, 1e-7)
    for name, base, links in (("1 -> 2 direct", [3, 2.], [(1, 0)]), ("1 -> 2 -> 3, city 2 below threshold", [3, .5, 2.], [(1, 0), (2, 1)]),
                              ("1 -> 2 -> 3, city 2 above threshold with r=0.4", [3, 1.4, 2.], [(1, 0), (2, 1)])):
        T = []
        n = len(base)
        for e in E:
            W = np.diag(base).astype(float)
            for i, j in links:
                W[i, j] = W[j, i] = e
            t = np.linspace(0, 130, 26001)
            y0 = np.zeros(n)
            y0[0] = .01
            d = dist(W, np.ones(n), np.full(n, .2), y0, np.zeros(n), t)
            T.append(t[np.nonzero(d > .01)[0][-1]])
        print(f"  {name}: T = " + " ".join(f"{v:.2f}" for v in T) + "   slope " + " ".join(f"{(T[k + 1] - T[k]) / math.log(E[k] / E[k + 1]):.3f}" for k in range(2)))


def waves():
    print("5d singular limit de -> 0 (outbreak = final-size relation, pause = entry-exit relation), ga = 1: de R0 T against ln(1/swing), expected slope 3")
    for R in (1.5, 3, 6):
        x, T, out = 1., 0., []
        targets = [1e-1, 1e-2, 1e-3]
        for _ in range(200000):
            h = lambda q: math.log(q) - R * q
            lo = brentq(lambda q: h(q) - h(x), 1e-300, 1 / R * (1 - 1e-12))         # after the outbreak
            # pause: x(t) = 1 - (1-lo) e^(-s), s = de t; exit when int (R x - 1) ds = 0
            s = brentq(lambda s: (R - 1) * s - R * (1 - lo) * (1 - math.exp(-s)), 1e-9, 200)
            x = 1 - (1 - lo) * math.exp(-s)
            T += s
            if targets and R * x - 1 < targets[0]:
                out.append(T * R)
                targets.pop(0)
            if not targets:
                break
        print(f"  R0={R}: " + " ".join(f"{v:.2f}" for v in out) + "   slopes " + " ".join(f"{(b - a) / math.log(10):.3f}" for a, b in zip(out, out[1:])))


{"theorems": theorems, "waiting": waiting, "waves": waves}[sys.argv[1]]()
