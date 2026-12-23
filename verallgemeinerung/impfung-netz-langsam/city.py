"""Inequality (Z') of SATZ.md for one city, floating point.

Units: Gamma = 1, a* + y* = 1, J* = 1.  Rates already include births (kappa, gamma, nu stand for kappa+mu, ...).
F(x, a, y) >= 0 is the statement that has to hold on x <= X, a >= 0, y >= 0, z > 0.
"""
import numpy as np

np.seterr(divide="ignore", invalid="ignore")          # empty regions are masked afterwards


def h(q):
    return q - 1 - np.log(q)


def h1(d):
    """h(1 + d), accurate for small d"""
    return np.where(np.abs(d) < 1e-3, d * d * (1 / 2 - d / 3 + d * d / 4 - d**3 / 5), d - np.log1p(d))


def city(al, ka, ga, de, nu, P):
    """rescales time so that Gamma = 1 and returns all constants of the proof"""
    G = (al + ka) * ga / (al + ga)
    al, ka, ga, de, nu = al / G, ka / G, ga / G, de / G, nu / G
    r, m, A = al + ka, al + ga, nu + de
    H = A / (1 + de)
    l, R = 1 / (H * P), 1 + P
    b = 1 + nu * l
    return dict(al=al, ka=ka, ga=ga, de=de, nu=nu, P=P, R=R, r=r, m=m, A=A, H=H, l=l, b=b, zs=b / de,
                as_=ga / m, ys=al / m, th=np.minimum(1.0, ga / r))


def slope(c, Q):
    """g(z) = U'(z) as a function of Q = z - z*, SATZ.md section 5"""
    de, nu, P, R, l, b, zs = (c[k] for k in ("de", "nu", "P", "R", "l", "b", "zs"))
    slow = nu <= 1
    rho = np.where(slow, de**2 * P / ((1 + de) * R), de**2 / (nu * l * R))
    cneg = np.where(slow & (Q > -1 / de), b / (l * R), 1.0)
    return np.where(Q >= 1, 0.0, np.where(Q >= 0, rho * Q, cneg * Q / (zs + Q)))


def F(c, s, Q, share, g=None):
    """share = fraction of the infected that are in the first stage; N = a + y follows from s and Q"""
    de, nu, l, ga, as_, ys, th, ka, al = (c[k] for k in ("de", "nu", "l", "ga", "as_", "ys", "th", "ka", "al"))
    u = s - 1
    N = 1 - l * u - Q
    e, v = share * N / as_, (1 - share) * N / ys
    D = nu * l * u - de * Q
    zdot = -(1 - nu) * l * u - (1 + de) * Q + (ga - 1) * ys * (v - e)
    if g is None:
        g = slope(c, Q)
    w1 = np.clip(share / as_ * ys / np.maximum(1 - share, 1e-300) - 1, None, 1e290)      # e/v - 1
    parts = (h1(-u / s), u / s * D, -g * zdot, h1(th * w1))
    scale = sum(np.abs(p) for p in parts)
    return sum(parts), scale, N


def admissible(c, margin=1.0):
    """hypothesis (d): kappa <= gamma, delta (gamma - kappa) <= Gamma min(alpha + kappa, gamma), and delta <= Gamma if nu > Gamma"""
    return (c["ka"] <= c["ga"]) & (c["de"] * (c["ga"] - c["ka"]) <= margin * np.minimum(c["r"], c["ga"])) & ((c["nu"] <= 1) | (c["de"] <= margin))


def load(c):
    """Lambda = delta (gamma - kappa) / (Gamma min(alpha + kappa, gamma)), so (d) for nu <= Gamma is Lambda <= 1"""
    return c["de"] * (c["ga"] - 1) / c["th"]


def extended(c, m1=1.0, m2=1.0):
    """condition (e) of section 8a (kappa <= gamma, nu <= Gamma); m1, m2 weaken its two parts"""
    de, P, R, A, n, L = c["de"], c["P"], c["R"], c["A"], c["nu"] * c["l"], load(c)
    X, B = L**2 * P / ((1 + de) ** 2 * R), c["b"] * P / R
    return ((c["ka"] <= c["ga"]) & (c["nu"] <= 1) & (X <= m1 * (2 - B))
            & (L * de / (A * R) <= m2 * (de * B + np.sqrt((1 + 2 * n) * np.maximum(1 - X / 2, 0)))))
