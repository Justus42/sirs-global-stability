"""Numerical checks for the reader's report on SIRS/PartialProtection/Statement.lean. Floating point, hints only. Needs numpy."""
import numpy as np

rs = np.random.default_rng(3)


def equilibrium(c, d, s, R):
    b, q = d + c * (1 - s) - c * s * (R - 1), c * d * (R - 1)
    F = (-b + np.sqrt(b * b + 4 * s * q)) / (2 * s)
    return F / (R * (d + s * F)), F / (c * R), F


def course(c, d, s, R, lo, width, F0, p0, z0, tmax, h):
    """Heun steps for p, z; the infectivity is a pulse on [lo, lo + width] times exp(-c a); F0 need not fit p0, z0."""
    N = int(tmax / h); a = (np.arange(N + 1) + .5) * h
    lam = ((a > lo) & (a < lo + width)) * np.exp(-c * a); lam *= R / (lam.sum() * h)
    L = np.flatnonzero(lam)[-1] + 1; lam = lam[:L]
    p, z, F, J = (np.zeros(N + 1) for _ in range(4)); p[0], z[0] = p0, z0
    f = lambda p, z, F: (c * z - d * p - s * F * p, (1 - p - z + s * p) * F - c * z)
    for j in range(N + 1):
        k = min(j, L)
        F[j] = F0(j * h) + (lam[:k] * J[j - k:j][::-1]).sum() * h
        J[j] = (1 - p[j] - z[j] + s * p[j]) * F[j]
        if j < N:
            k1 = f(p[j], z[j], F[j]); k2 = f(p[j] + h * k1[0], z[j] + h * k1[1], F[j])
            p[j + 1] = p[j] + h / 2 * (k1[0] + k2[0]); z[j + 1] = z[j] + h / 2 * (k1[1] + k2[1])
    return p, z, F


def settling(tmax, runs=60, h=.02):
    worst, low, out = 0, 1, []
    for _ in range(runs):
        c, d, s, R = 1., 10 ** rs.uniform(-1.3, 1), rs.uniform(.02, .98), 1 + 10 ** rs.uniform(-.5, 1.2)
        lo = rs.uniform(0, 4); end = rs.uniform(.5, 5); amp = 10 ** rs.uniform(-2, .5)
        p0, z0, _ = rs.dirichlet([1, 1, 1])
        p, z, F = course(c, d, s, R, lo, .3, lambda t: amp * (t < end), p0, z0, tmax, h)
        E = np.array(equilibrium(c, d, s, R)); n = int(.9 * len(p))
        dev = max(abs(x[n:] / e - 1).max() for x, e in zip((p, z, F), E))
        out.append((dev, d, s, R, lo)); low = min(low, p.min(), z.min(), (1 - p - z).min())
    out.sort(reverse=True)
    print(f"{runs} random courses to t = {tmax}: largest relative deviation from the equilibrium in the last tenth {out[0][0]:.4f},",
          f"median {out[runs // 2][0]:.4f}, smallest fraction {low:.1e}"); print("  worst (deviation, d, sigma, R0, latency):", np.round(out[:3], 3).tolist())


settling(150); rs = np.random.default_rng(3); settling(600)


def slowest():
    """The slowest of these courses, followed for longer."""
    c, d, s, R, lo = 1., .079, .206, 1.73, 3.435
    E = equilibrium(c, d, s, R)
    for h in (.04, .02):
        p, z, F = course(c, d, s, R, lo, .3, lambda t: .3 * (t < 2), .3, .3, 2400, h); n = len(F)
        print(f"slowest case, h = {h}: deviation of F in windows", [float(f"{abs(F[int(n*q):int(n*(q+.1))] / E[2] - 1).max():.2g}") for q in (.1, .3, .5, .7, .9)])


slowest()
