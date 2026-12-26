"""Reviewer's check for pull request 339 (Gripenberg 1981, condition (2.5)/(2.6)).

h = A - int_t^oo a + a*h, condition var(h) < 1.  Floating point: a hint, not a proof.
T = int A is the mean time until susceptibility returns, m = int s a(s) ds the mean
generation time.  Letting z -> 0 in zA^/(1-a^) - 1 gives h(oo) = T/m - 1.
"""
import mpmath as mp
import numpy as np
from scipy.linalg import solve_toeplitz
from scipy.stats import gamma

H, N = 0.01, 6000
t = np.arange(N + 1) * H


def var_h(cdf_a, A):
    """Total variation of h, last value of h, and T/m - 1 (trapezoidal Volterra scheme)."""
    w = np.diff(cdf_a)
    col = np.zeros(N + 1)
    col[0] = 1 - w[0] / 2
    col[1:N] = -(w[:-1] + w[1:]) / 2
    h = solve_toeplitz((col, np.r_[col[0], np.zeros(N)]), A - (1 - cdf_a))
    m = np.sum((1 - cdf_a)[:-1] + (1 - cdf_a)[1:]) * H / 2
    T = np.sum(A[:-1] + A[1:]) * H / 2
    return np.abs(np.diff(h)).sum(), h[-1], T / m - 1


def row(name, cdf_a, A):
    print("%-58s var(h) %8.4f  h(end) %8.4f  T/m-1 %8.4f" % ((name,) + var_h(cdf_a, A)))


def shifted(D, cdf_I):
    """P(I + D > t) for a fixed D."""
    return np.where(t < D, 1.0, 1 - np.interp(t - D, t, cdf_I))


e1, g2 = 1 - np.exp(-t), gamma.cdf(t, 2)
print("1. Proposition of the paper, protection D after infectious period fixed")
for D in (0.5, 0.9, 1.1):
    row("(2.10), t0 = 0, c = 1, D = %.1f (expected var = D)" % D, e1, shifted(D, e1))
for D in (0.5, 0.9, 1.1):
    row("(2.11), c = 1, D = %.1f" % D, (e1 + g2) / 2, shifted(D, g2))
print("2. Counterexamples of the repository, expected var >= 1")
row("A: infectious 1, then protected 5", np.minimum(t, 1), 1.0 * (t < 6 - 1e-9))
row("D: infectious Exp(1), then protected 10", e1, shifted(10, e1))
row("Example 7 with rho = 3 instead of 300 (grid)", 1 - np.exp(-3 * t), 1 - gamma.cdf(t, 3))
print("3. P = exp(-t), infectiousness concentrated at d = 1: var must blow up")
for s in (0.3, 0.1, 0.03):
    row("half width %.2f" % s, np.clip((t - 1 + s) / (2 * s), 0, 1), np.exp(-t))

print("4. Protected for a shorter time than ill, yet unstable")
print("   I ~ Exp(1), then protected exactly 1/2, mean infectiousness ~ exp(-ct), infectious only while I lasts")
D = mp.mpf(1) / 2
P = lambda z: (1 - mp.exp(-D * z) / (1 + z)) / z
for c, R0 in ((1, 2), (45, 2), (200, 3), (200, 6)):
    F = (mp.mpf(R0) - 1) / (1 + D)
    f = lambda z: (1 + F * P(z)) * (c + z) - c  # characteristic function times (c + z)

    # number of zeros with Re z > 0.001: winding number on a large rectangle
    X, Y = 60 + 4 * F, 60 + 4 * F
    corner = [mp.mpc(0.001, -Y), mp.mpc(X, -Y), mp.mpc(X, Y), mp.mpc(0.001, Y), mp.mpc(0.001, -Y)]
    wind = 0
    for p, q in zip(corner, corner[1:]):
        v = [f(p + (q - p) * k / 4000) for k in range(4001)]
        wind += sum(mp.arg(b / a) for a, b in zip(v, v[1:]))
    n = int(mp.nint(wind / (2 * mp.pi)))
    line = "   c = %3d, R0 = %d: %d zeros with Re z > 0.001" % (c, R0, n)
    if n:
        roots = []
        for y in range(1, 60):
            try:
                z = mp.findroot(f, mp.mpc(0.1, y))
            except (ValueError, ZeroDivisionError):
                continue
            if z.real > 0.001 and z.imag > 0:
                roots.append(z)
        z = max(roots, key=lambda r: r.real)
        line += ", e.g. %s (residual %s)" % (mp.nstr(z, 8), mp.nstr(abs(f(z)), 2))
    print(line)
