"""Positive control for any_interval.py: gradual loss, high R0, long intervals (no vaccination is v -> infinity; there the
author of PR 319 found growing oscillations for R0 > 20).  sigma = Gamma distribution functions; last
rows: three steps at 0.05, 0.83, 1.90 with weights 0.0013, 0.0321, 0.9666, cv 0.04, the author's case R0 = 68. Force F per unit time, intervals v up to L.
margin <= 0 = some distribution of intervals, dates not moved by infection, is unstable for short infection. Also the leading zero of khat for the exactly fixed interval L (Newton)."""
import numpy as np
from scipy.special import gammaincc
from any_interval import g_gradual, margin


def run(cv, F, L, n, wmax=12.):
    h = L / n; a = (np.arange(2 * n) + .5) * h
    G = lambda m, cv: 1 - gammaincc(cv ** -2, a / m * cv ** -2)
    s = G(1., cv) if cv else .00125 * G(.053, .04) + .0321 * G(.828, .04) + .96665 * G(1.898, .04)
    g, S = g_gradual(s, F, h, n); om = np.linspace(.5, wmax, 240)
    m, w = margin(g, h, om)
    k = np.array([g[:n - c, c].sum() for c in range(n)])               # kernel of the exactly fixed interval L
    lag = np.arange(n) * h; f = lambda z: (k * np.exp(-z * lag)).sum(); roots = []
    for x in om[::6]:
        z = 1j * x
        for _ in range(60):
            d = f(z) / ((f(z + 1e-5) - f(z - 1e-5)) / 2e-5); z -= d * min(1, .3 / abs(d))
        if abs(d) < 1e-9 and .3 < z.imag < wmax and abs(z.real) < 5:
            roots.append(z)
    z = max(roots, key=lambda z: z.real) if roots else np.nan
    return f"cv={cv} F={F:g} L={L} n={n}: margin {m:+.4f} at omega {w:.2f}; R0 at v=L {L / (S.sum() * h):.1f}; exactly fixed v=L: leading zero {z.real:+.4f}{z.imag:+.3f}i"


if __name__ == "__main__":
    print(__doc__)
    for a in ((.3, 1., 5, 500), (.3, 10., 5, 1000), (.1, 50., 5, 2000), (0, 54.6, 4, 1600), (0, 54.6, 8, 3200), (0, 54.6, 16, 4000), (0, 54.6, 24, 6000)):
        print(run(*a), flush=True)
