"""Search for a violation of (*) by optimisation, for laws of zeta inside and just outside condition (C).

J = N point pulses per period (free times, masses, period).  Such J are limits of bounded ones, and for
them <J/S> is a finite sum of logarithms; only <ln S> needs quadrature.
Psi = ln<J/S> + <ln S> - ln<J>; (*) says Psi >= 0.  Reported: min Psi and min Psi/(ln<S> - <ln S>).
Floating point.  Optimiser: L-BFGS-B with finite differences from random starts.
"""
import sys
from multiprocessing import Pool

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import minimize
from scipy.special import gammaincc

GL = np.polynomial.legendre.leggauss(24)


def expo_mix(terms):
    """P(t) = sum a_i exp(-g_i t); periodised in closed form."""
    a, g = np.array(terms, float).T
    return lambda t, tau: (a * np.exp(-np.multiply.outer(t, g)) / -np.expm1(-g * tau)).sum(-1)


def gamma(k):
    def per(t, tau):
        s = np.zeros_like(t)
        for j in range(int(45 / tau) + 2):
            s += gammaincc(k, t + j * tau)
        return s
    return per


def sirs(c, d):
    return expo_mix([(d / (d - c), c), (-c / (d - c), d)])


def two_class(c, w, a, b):
    out = [0.0, w * c / (c - a), (1 - w) * c / (c - b)]
    out[0] = 1 - out[1] - out[2]
    return expo_mix(list(zip(out, (c, a, b))))


def make(per, tau, lin):
    if lin:
        return lambda t: per(t, tau)
    s = np.linspace(0, 1, 1500) ** 3 * tau       # nodes clustered at 0, where gamma laws are not smooth
    return CubicSpline(s, per(s, tau))


def psi(v, P, tau, n):
    """v: n log gaps, n log masses, 1 logit of the depth."""
    gap = np.exp(np.clip(v[:n], -12, 12)); gap *= tau / gap.sum()
    t = np.concatenate([[0], np.cumsum(gap)[:-1]])
    m = np.exp(np.clip(v[n:2 * n], -25, 25)); m /= m.sum()
    D = (t[:, None] - t[None, :]) % tau
    np.fill_diagonal(D, 0.0)
    K = P(D)                                     # just after pulse i
    zp = K @ m
    m = m * (1 - np.exp(-np.exp(np.clip(v[-1], -8, 4.2)))) / zp.max()
    Sp = 1 - K @ m
    Sm = Sp + m                                  # P(0+) = 1
    x, w = GL
    y = (x + 1) / 2
    y, w = y**2, w / 2 * 2 * y                   # cluster behind the pulse
    tt = t[:, None] + gap[:, None] * y
    Sv = 1 - (P((tt[:, :, None] - t) % tau) @ m)
    if Sp.min() <= 0 or Sv.min() <= 0:
        return 1.0, 1.0
    L = (gap[:, None] * w * np.log(Sv)).sum() / tau
    mS = (gap[:, None] * w * Sv).sum() / tau
    val = np.log(np.log(Sm / Sp).sum()) + L - np.log(m.sum())
    return val, val / max(np.log(mS) - L, 1e-9)


LAWS = {
    "SIRS 1:1.001": (sirs(1, 1.001), True, 2.0), "SIRS 1:5": (sirs(1, 5), True, 1.2),
    "SIRS 1:40": (sirs(1, 40), True, 1.02), "SIRS 1:1000": (sirs(1, 1000), True, 1.0),
    "gamma 1.05": (gamma(1.05), False, 1.05), "gamma 1.5": (gamma(1.5), False, 1.5),
    "gamma 1.9": (gamma(1.9), False, 1.9), "gamma 2": (gamma(2.0), False, 2.0),
    # two classes, protection rates 5 and 1/2, w = 1/2: p = 2.5/2.75 = 0.909, so (C) iff c <= 0.909
    "two classes, c=0.9 (C holds)": (two_class(0.9, .5, 5, .5), True, 2.2),
    "two classes, c=5.5 (C fails, open)": (two_class(5.5, .5, 5, .5), True, 1.3),
    "CONTROL gamma 2.1": (gamma(2.1), False, 2.1), "CONTROL gamma 2.5": (gamma(2.5), False, 2.5),
    "CONTROL gamma 4": (gamma(4.0), False, 4.0),
}


def job(a):
    name, seed = a
    per, lin, T = LAWS[name]
    rng = np.random.default_rng([seed, sum(map(ord, name))])
    n = int(rng.integers(1, 7))
    tau = T * 10 ** rng.uniform(-0.6, 1.2)
    P = make(per, tau, lin)
    v = np.concatenate([rng.normal(0, 1.5, n), rng.normal(0, 2, n), [rng.uniform(-4, 3)]])
    best = [np.inf, np.inf]
    for which in (1, 0):
        r = minimize(lambda v: psi(v, P, tau, n)[which], v, method="L-BFGS-B", options={"maxiter": 60})
        q = psi(r.x, P, tau, n)
        best = [min(best[0], q[0]), min(best[1], q[1])]
    return name, best


if __name__ == "__main__":
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    out = {}
    with Pool() as pool:
        for name, b in pool.imap_unordered(job, [(n, s) for n in LAWS for s in range(runs)]):
            out.setdefault(name, []).append(b)
    print(f"{runs} optimisations per law\n{'law':38s}{'min Psi':>12s}{'min Psi/(ln<S>-<ln S>)':>26s}")
    for n in LAWS:
        a = np.array(out[n])
        print(f"{n:38s}{a[:, 0].min():12.2e}{a[:, 1].min():26.4f}")
