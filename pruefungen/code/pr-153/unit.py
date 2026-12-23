"""One city in the units of the text (Gamma = 1, a*+y* = 1, J* = 1), written from the text of SATZ.md, not from the author's programs.

Rates include births.  A state is (s, Q, T):  s = x/x*, Q = z - z*, T = e/v - 1.  Everything else follows from
N = a + y = 1 - l u - Q  and  N = v (1 + a* T).  Works with numpy arrays and, through the argument m, with mpmath numbers.
"""
import numpy as np

np.seterr(divide="ignore", invalid="ignore", over="ignore", under="ignore")          # empty regions are masked by the callers


def constants(al, ka, ga, de, nu, P):
    G = (al + ka) * ga / (al + ga)
    al, ka, ga, de, nu = al / G, ka / G, ga / G, de / G, nu / G
    l = (1 + de) / ((nu + de) * P)
    return dict(al=al, ka=ka, ga=ga, de=de, nu=nu, P=P, R=1 + P, l=l, n=nu * l, b=1 + nu * l, zs=(1 + nu * l) / de,
                a=ga / (al + ga), y=al / (al + ga), r=al + ka)


def in_d(c, factor=1.0):
    """hypothesis (d) in these units, optionally relaxed by a factor"""
    m = np.minimum(c["r"], c["ga"])
    return (c["ka"] <= c["ga"]) & (c["de"] * (c["ga"] - c["ka"]) <= factor * m * (1 + 1e-12)) & ((c["nu"] <= 1) | (c["de"] <= factor))


def hp(d):
    """h(1 + d) without cancellation"""
    d = np.asarray(d, float)
    small = np.abs(d) < 2e-3
    t = np.where(small, d, 0)
    ser = t * t * (1 / 2 - t * (1 / 3 - t * (1 / 4 - t * (1 / 5 - t / 6))))
    with np.errstate(all="ignore"):
        return np.where(small, ser, d - np.log1p(d))


def slope(c, Q):
    """g(z), table in section 5"""
    slow = c["nu"] <= 1
    rho = np.where(slow, c["de"] ** 2 * c["P"] / ((1 + c["de"]) * c["R"]), c["de"] ** 2 / (c["n"] * c["R"] + 1e-300))
    neg = np.where(slow & (Q > -1 / c["de"]), c["b"] / (c["l"] * c["R"]), 1.0)
    return np.where(Q >= 1, 0.0, np.where(Q >= 0, rho * Q, neg * Q / (c["zs"] + Q)))


def parts(c, s, Q, T, g=None, theta=1.0):
    """the four terms of F in (1) and N.  theta scales the exponent in the reserve (control)"""
    u = s - 1
    N = 1 - c["l"] * u - Q
    v = N / (1 + c["a"] * T)
    D = c["n"] * u - c["de"] * Q
    a, y = c["a"] * v * (1 + T), c["y"] * v
    dz = c["ka"] * a + c["ga"] * y - 1 + D                       # used when the terms are not small
    dz2 = -(1 - c["nu"]) * c["l"] * u - (1 + c["de"]) * Q - (c["ga"] - 1) * c["y"] * v * T
    dz = np.where(np.abs(dz2) < 1e-3, dz2, dz)
    th = np.minimum(1.0, c["ga"] / c["r"]) * theta
    g = slope(c, Q) if g is None else g
    return hp(-u / s), u / s * D, -g * dz, hp(th * T), N


def F_mp(c, s, Q, T, mp):
    """same with mpmath; c must hold mp numbers"""
    de, nu, P, R, l = c["de"], c["nu"], c["P"], c["R"], c["l"]
    h = lambda q: q - 1 - mp.log(q)
    u, N = s - 1, 1 - l * (s - 1) - Q
    v = N / (1 + c["a"] * T)
    x = l * s
    a, y, z = c["a"] * v * (1 + T), c["y"] * v, c["zs"] + Q
    zdot = c["ka"] * a + c["ga"] * y + nu * x - de * z
    if Q >= 1:
        g = 0
    elif Q >= 0:
        g = Q * (de ** 2 * P / ((1 + de) * R) if nu <= 1 else de ** 2 / (c["n"] * R))
    else:
        g = Q / z * (c["b"] / (l * R) if nu <= 1 and Q > -1 / de else 1)
    th = min(mp.mpf(1), c["ga"] / c["r"])
    return h(1 / s) + (u / s) * (c["n"] * u - de * Q) - g * zdot + h(1 + th * T)
