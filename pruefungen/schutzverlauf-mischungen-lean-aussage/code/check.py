"""Numerical checks for the reader's report on SIRS/MixedProtection/Statement.lean. Floating point, hints only. Needs numpy, scipy."""
import numpy as np
from scipy.integrate import quad


def parts(a, c, m, w, g):
    """stillProtected, groupProtected i, and the part of it after the infectious stage."""
    later = [c * (np.exp(-gi * a) - np.exp(-c * a)) / (c - gi) for gi in g]
    group = [np.exp(-c * a) + x for x in later]
    return np.exp(-m * a) * ((1 - sum(w)) * np.exp(-c * a) + sum(wi * x for wi, x in zip(w, group))), group, later


def durations():
    c, m, w, g = 1.0, 0.05, np.array([.25, .2, .3]), np.array([0., .02, .5])
    T = 1 / (c + m) + sum(c / (c + m) * w / (g + m))
    print("duration: integral", quad(lambda a: parts(a, c, m, w, g)[0], 0, np.inf, limit=500)[0], "formula", T)
    for i in range(3):
        v = quad(lambda a: np.exp(-m * a) * parts(a, c, m, w, g)[1][i], 0, np.inf, limit=500)[0]
        print(f"type {i}: integral {v:.6f}, MeanDurations {1/(c+m) + c/(c+m)/(g[i]+m):.6f}, groupDuration {1/(c+m) + 1/(g[i]+m):.6f}")


def equations(h, R, tmax=150):
    """A course in the sense of IsCourse, infectivity with jumps, against OrdinaryEquations. Type 0: deaths from the disease."""
    c, m, w, g = 1.0, 0.05, np.array([.25, .2, .3]), np.array([0., .02, .5])
    T = 1 / (c + m) + sum(c / (c + m) * w / (g + m))
    N = int(tmax / h); a = (np.arange(N + 1) + .5) * h
    Q, _, later = parts(a, c, m, w, g)
    lam = ((a > .7) & (a < 2.2)) * Q; lam *= R / (lam.sum() * h)
    past = .01 * (a < 20)
    kernels = [Q, lam, np.exp(-(c + m) * a)] + [wi * np.exp(-m * a) * x for wi, x in zip(w, later)]
    X = np.zeros((6, N + 1)); J = np.zeros(N + 1)
    for j in range(N + 1):
        r = J[:j][::-1]
        for k, K in enumerate(kernels):
            X[k, j] = (K[j:] * past[:N + 1 - j]).sum() * h + (K[:j] * r).sum() * h
        X[0, j] = 1 - X[0, j]; J[j] = X[0, j] * X[1, j]
    S, F, y, z = X[0], X[1], X[2], X[3:]
    d = lambda x: (x[2:] - x[:-2]) / (2 * h)
    M, late = slice(1, -1), slice(int(3 / h), int(60 / h))
    res = [d(y) - (J - (c + m) * y)[M]] + [d(z[i]) - (c * w[i] * y - (g[i] + m) * z[i])[M] for i in range(3)]
    res += [d(S) - (m - m * S - J + c * (1 - w.sum()) * y + (g[:, None] * z).sum(0))[M]]
    cond = ((1 / (c + m) + 1 / (g + m)) / T - 1).max() * (R - 1)
    print(f"h {h}, R {R}, condition {cond:.2f}: residuals", [f"{abs(x[late]).max():.1e}" for x in res],
          f"largest step of F {abs(np.diff(F)).max():.3f}, |S+y+z-1| {abs(S + y + z.sum(0) - 1).max():.0e}",
          f"end S {S[-1]:.5f} (1/R {1/R:.5f}), F {F[-1]:.4f} ((R-1)/T {(R-1)/T:.4f})")


def settling(tmax, runs=40, h=.1):
    """Random mixtures of two types with 3 < condition <= 9, infectivity a short pulse."""
    rs = np.random.default_rng(1); out = []
    while len(out) < runs:
        R = rs.uniform(1.5, 10); m = rs.choice([0, rs.uniform(.01, .2)])
        w = rs.dirichlet([1, 1]) * rs.choice([1, rs.uniform(.5, 1)]); g = 10 ** rs.uniform(-2, 1.3, 2)
        if m > 0: g[0] = 0
        T = 1 / (1 + m) + (1 / (1 + m) * w / (g + m)).sum(); cond = ((1 / (1 + m) + 1 / (g + m)) / T - 1).max() * (R - 1)
        if not (3 < cond <= 9 and T < 30): continue
        N = int(tmax / h); a = (np.arange(N + 1) + .5) * h
        Q = parts(a, 1., m, w, g)[0]
        lo = rs.uniform(0, min(T, 8)); lam = ((a > lo) & (a < lo + .4)) * 1.; lam *= R / (lam.sum() * h)
        past = (a < rs.uniform(1, 10)) * 1.; past *= rs.uniform(.01, .9) / ((Q * past).sum() * h)
        S = np.zeros(N + 1); J = np.zeros(N + 1)
        for j in range(N + 1):
            r = J[:j][::-1]; k = N + 1 - j
            S[j] = 1 - (Q[j:] * past[:k]).sum() * h - (Q[:j] * r).sum() * h
            J[j] = S[j] * ((lam[j:] * past[:k]).sum() * h + (lam[:j] * r).sum() * h)
        x = S * R; n = N // 5
        out.append((R, cond, np.ptp(x[n:2 * n]), np.ptp(x[4 * n:]), x[4 * n:].mean()))
    o = np.array(out)
    print(f"{runs} courses to t = {tmax}: swing of R*S in the second fifth up to {o[:, 2].max():.3f}, in the last fifth up to {o[:, 3].max():.3f},",
          f"mean of R*S at the end {o[:, 4].min():.5f} to {o[:, 4].max():.5f}")


durations()
equations(.05, 7.0); equations(.025, 7.0)
settling(250); settling(1000)
