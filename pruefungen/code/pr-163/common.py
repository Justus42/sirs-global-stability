"""Own code (reviewer): H(z) = z + p (1 - fv(z)) + F (1 + (1 - f(z))/z), f, fv = E exp(-z X) for the durations X, X_v.
Time unit: mean infectious period.  A duration is a list of (weight, mean, shape); shape inf = fixed, 1 = exponential."""
import numpy as np
INF = float("inf")
def f1(z, dist):
    """1 - E exp(-zX)"""
    out = 0
    for w, m, k in dist:
        out = out - w * (np.expm1(-z * m) if k == INF else np.expm1(-k * np.log1p(z * m / k)))
    return out
def mean(dist): return sum(w * m for w, m, k in dist)
def curve_hat(z, dist): return f1(z, dist) / z            # transform of the protection curve
def turns(fun, w, tol=0.4, depth=14):
    """change of arg fun(iw) along w, refined until each step is below tol"""
    v = fun(1j * w)
    for _ in range(depth):
        a = np.angle(v[1:] / v[:-1]); bad = np.nonzero(abs(a) > tol)[0]
        if not len(bad): return a.sum()
        new = (w[bad] + w[bad + 1]) / 2
        w = np.insert(w, bad + 1, new); v = np.insert(v, bad + 1, fun(1j * new))
    raise RuntimeError("not resolved")
def unstable(F, dist, p=0.0, dv=None):
    """number of roots with positive real part.  |H - z| <= 2p + F + 2F/w, so above W = 4(2p+F)+4 the argument of H/(1+z)
    stays within a disc around 1 and the rest of the turn is just -arg at W."""
    dv = dv or dist
    h = lambda z: (z + p * f1(z, dv) + F * (1 + f1(z, dist) / z)) / (1 + z)
    hi = max([m for _, m, _ in dist] + ([m for _, m, _ in dv] if p else [])); W = 4 * (2 * p + F) + 4
    n = int(W * hi * 3) + 2000
    if n > 600000: raise OverflowError
    w = np.unique(np.r_[np.geomspace(1e-7 / hi, W, 2000), np.linspace(W / n, W, n)])
    t = turns(h, w) - np.angle(h(1j * np.array([W])))[0]
    k = -t / np.pi
    assert abs(k - round(k)) < 1e-3, k
    return int(round(k))
def force(R0, dist, p=0.0, dv=None): return (R0 - 1 - p * mean(dv or dist)) / (1 + mean(dist))
def gamma(m, cv): return [(1.0, m, cv ** -2)]
