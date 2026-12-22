"""Round 3, part A: the one-city inequality behind the no-cycle argument.

For 0 < G < 1, w < 1, 0 < x <= 1:
    H = (1-w)(G/x - 1) + (1-G) log(x/G) - (1-G)(w-G)(x-w)/(1-w) >= 0,
with equality only at x = w = G.  With s = (1-w)/(1-G), r = G/x:
    H/(1-G) = Q = s(r-1) - log r - (1-s)/s (x-G) + (1-G)(1-s)^2/s.
Steps checked symbolically; then a grid search for H < 0, with two wrong
versions of H as controls that the same search must refute.
"""
import numpy as np
import sympy as sp

G, w, x, s, y, z, gam, dl = sp.symbols("G w x s y z gamma delta", positive=True)
H = (1 - w) * (G / x - 1) + (1 - G) * sp.log(x / G) - (1 - G) * (w - G) * (x - w) / (1 - w)
rest = lambda s: -(1 - s) / s * (x - G) + (1 - G) * (1 - s) ** 2 / s
Q = s * (G / x - 1) + sp.log(x / G) + rest(s)
zero = lambda e: sp.simplify(sp.expand_log(sp.expand(sp.together(e)), force=True)) == 0
print("H = (1-G) Q:", zero(H.subs(w, 1 - s * (1 - G)) - (1 - G) * Q))
# Case A, (x - G s)(1 - s) >= 0: use log(x/G) >= 1 - G/x
A = Q - sp.log(x / G) + 1 - G / x
print("case A bound = (1-s)(1-x)(1/s - G/x):", zero(A - (1 - s) * (1 - x) * (1 / s - G / x)))
# Case B, (x - G s)(1 - s) <= 0: use log(x/G) >= log s + 1 - s G/x, then x -> G s, then log s >= 1 - 1/s
B = Q - sp.log(x / G) + sp.log(s) + 1 - s * G / x
Bs = 1 - s + sp.log(s) + (1 - s) ** 2 / s
print("case B bound - its value at x = G s:", zero(B - Bs - (1 - s) / s * (G * s - x)))
print("value at x = G s with log s -> 1 - 1/s is 0:", zero(Bs - sp.log(s) + 1 - 1 / s))
# w = 1 - (gamma+delta) z/gamma satisfies w' = (gamma+delta)(x - w)
wz = 1 - (gam + dl) * z / gam
print("w' = (gamma+delta)(x-w):",
      zero(-(gam + dl) / gam * (gam * y - dl * z) - (gam + dl) * (1 - y - z - wz)))


def lowest(a):
    """Lowest H/(1-G) for a multiplier a(w, G) in H = ... + a (x - w)."""
    best = (np.inf,)
    grid = 1 / (1 + np.exp(-np.linspace(-25, 25, 1501)))
    for g in np.r_[np.logspace(-8, -1.2, 40), np.linspace(.06, .94, 60), 1 - np.logspace(-1.3, -3, 20)]:
        near = g + min(g, 1 - g) * np.linspace(-.1, .1, 81)
        W = np.r_[-np.logspace(-3, 3, 60), grid, near][:, None]  # w < 0 allowed
        X = np.r_[grid, 1.0, near][None, :]
        W = W[W[:, 0] < 1 - 1e-12]
        v = ((1 - W) * (g / X - 1) + (1 - g) * np.log(X / g) + a(W, g) * (X - W)) / (1 - g)
        i = np.unravel_index(v.argmin(), v.shape)
        if v[i] < best[0]:
            best = (float(v[i]), "G=%.4g w=%.4g x=%.4g" % (g, W[i[0], 0], X[0, i[1]]))
    return best


print("control, no multiplier (must be < 0):       ", lowest(lambda w, g: 0 * w))
print("control, multiplier twice as large (must be < 0):", lowest(lambda w, g: -2 * (1 - g) * (w - g) / (1 - w)))
print("H itself (must not be below rounding error):", lowest(lambda w, g: -(1 - g) * (w - g) / (1 - w)))
