"""Settling time: ln(1/Y0)/r law for few initial infections, linked cities, and the slow-waning law for one city.

Integration in (ln y, z), so that tiny y stays accurate."""
import math, sys
import numpy as np
from scipy.integrate import solve_ivp
from model import *


def run(P, y0, z0, T, **kw):
    W, ga, de = P["W"], P["ga"], P["de"]
    n = len(ga)

    def rhs(t, s):
        y, z = np.exp(s[:n]), s[n:]
        g = (1 - y - z) * (W @ y)
        return np.r_[g / y - ga, ga * y - de * z]
    return solve_ivp(rhs, (0, T), np.r_[np.log(y0), z0], method="LSODA", rtol=1e-9, atol=1e-11, dense_output=True, **kw)


def settle(P, y0, z0, T, tol):
    """Last time at which some share is farther than tol from the endemic equilibrium."""
    f, x, y, z = equilibrium(P)
    s = run(P, y0, z0, T).sol
    t = np.linspace(0, T, 200001)
    v = s(t)
    n = len(x)
    d = np.maximum(np.abs(np.exp(v[:n]) - y[:, None]).max(0), np.abs(v[n:] - z[:, None]).max(0))
    bad = np.nonzero(d > tol)[0]
    return t[bad[-1]], d, t


def seeds():
    rng = np.random.default_rng(3)
    print("1. T(Y0) = time until all shares stay within 0.01, start x = 1 - y, z = 0; and start with z = 0.9")
    for n in (1, 2, 4):
        W, ga, de = np.exp(rng.normal(0, .7, (n, n))), np.exp(rng.normal(0, .5, n)), np.exp(rng.normal(-1, .5, n))
        P = dict(W=W * 2.5 / radius(dict(W=W, ga=ga)), ga=ga, de=de)
        r, a = growth(P), rate(P)
        for z0 in (0, .9):
            Y = [1e-4, 1e-8, 1e-12, 1e-16]
            T = [settle(P, np.full(n, e / n), np.full(n, z0), np.log(1 / e) / r + 60 / a, .01)[0] for e in Y]
            slope = [(T[k + 1] - T[k]) / math.log(1e4) * r for k in range(3)]
            print(f"  n={n} z0={z0} r={r:.3f} a*={a:.3f}: T = " + " ".join(f"{t:.2f}" for t in T) + "   r dT/d ln(1/Y0) = " + " ".join(f"{s:.4f}" for s in slope))
    print("2. Decay exponent of the distance along a trajectory against a*")
    for n in (1, 2, 4):
        W, ga, de = np.exp(rng.normal(0, .7, (n, n))), np.exp(rng.normal(0, .5, n)), np.exp(rng.normal(-1, .5, n))
        P = dict(W=W * 2.5 / radius(dict(W=W, ga=ga)), ga=ga, de=de)
        a = rate(P)
        _, d, t = settle(P, np.full(n, .01), np.zeros(n), 22 / a, 1e-9)
        w = [(t > k / a) & (t < (k + 5) / a) for k in (7, 13)]
        print(f"  n={n}: a* = {a:.4f}, observed {np.log(d[w[0]].max() / d[w[1]].max()) / (6 / a):.4f}   (f, de) bound {min(force(P).min(), de.min()):.4f}")
    print("3. Two cities, W = [[3, e], [e, 2]], infection starts in city 1 only (city 2: y = 0): r2 dT/d ln(1/e)")
    T, E = [], (1e-3, 1e-6, 1e-9, 1e-12)
    for e in E:
        P = dict(W=np.array([[3, e], [e, 2.]]), ga=np.ones(2), de=np.full(2, .2))
        f, x, y, z = equilibrium(P)
        rhs = lambda t, s: np.r_[(1 - s[:2] - s[2:]) * (P["W"] @ s[:2]) - s[:2], s[:2] - .2 * s[2:]]
        t = np.linspace(0, 120, 60001)
        v = solve_ivp(rhs, (0, 120), [.01, 0, 0, 0], method="LSODA", rtol=1e-10, atol=1e-22, t_eval=t).y
        T.append(t[np.nonzero(np.abs(v - np.r_[y, z][:, None]).max(0) > .01)[0][-1]])
    print("  T = " + " ".join(f"{t:.2f}" for t in T) + "   " + " ".join(f"{(T[k + 1] - T[k]) / math.log(1e3) * 1:.4f}" for k in range(3)), " (r2 = 1)")


def slow(R0):
    """One city, ga = 1, de -> 0: time until |ln(y/y*)| stays below 0.1, after a start with y = 0.001."""
    out = []
    for de in (1e-2, 1e-3, 1e-4, 1e-5):
        ys = de * (1 - 1 / R0) / (1 + de)
        lys, a = math.log(ys), one_city(de * (R0 - 1) / (1 + de), 1, de)[0]

        def rhs(t, s):
            y = math.exp(min(s[0], 1.))        # solver guesses may overshoot
            return [R0 * (1 - y - s[1]) - 1, y - de * s[1]]
        peak = lambda t, s: R0 * (1 - math.exp(min(s[0], 1.)) - s[1]) - 1        # turning points of ln y
        T = (6 + 3 * math.log(1 / de)) / (de * R0)
        s = solve_ivp(rhs, (0, T), [math.log(1e-3), 0.], method="LSODA", rtol=1e-8, atol=1e-10, events=peak)
        t, amp = s.t_events[0], np.abs(s.y_events[0][:, 0] - lys)
        k = np.nonzero(amp > .1)[0][-1]
        out.append((de, t[k], k // 2 + 1))
    print(f"4. R0={R0}: " + "  ".join(f"de={d:g}: T de R0 = {t * d * R0:.3f}, waves {k}" for d, t, k in out))
    print("     d(T de R0)/d ln(1/de): " + " ".join(f"{(out[k + 1][1] * out[k + 1][0] - out[k][1] * out[k][0]) * R0 / math.log(10):.3f}" for k in range(3)) + "   (heuristic value 3/2; a pure linear decay would give 1)", flush=True)


if sys.argv[1] == "seeds":
    seeds()
else:
    slow(float(sys.argv[1]))
