"""Reduction of one city with disease deaths to normalised coordinates, and its storage function.

Notation follows SATZ.md: l = scaled number of susceptibles at the equilibrium, n = scaled vaccination
flow, b = 1 + n, ze = z/z*, h(q) = q - 1 - ln q.  Everything is vectorised over numpy arrays.
"""
import numpy as np


def h(q):
    return q - 1 - np.log(q)


def phi(c):
    return c - np.log1p(c)


def slope(ze, l, n):
    """g(ze), the slope of the storage function U = z* * integral of g"""
    b = 1 + n
    xi, rho = np.maximum(ze - 1, 0), np.maximum(1 - ze, 0)
    m = b * xi
    up = np.where((l > 0.5) & (m > 1), 1 - 1 / (2 * np.maximum(m, 1)), m / (1 + m)) / (1 + l)
    a = np.maximum(b * rho / (1 + l), (b * rho - 1) / np.maximum(n, 1e-300))
    slow = np.where(ze >= 1, up, -a / ze)
    return np.where(n >= l, 1 - 1 / ze, slow)


def potential(ze, l, n):
    """integral of slope from 1 to ze, in closed form"""
    b = 1 + n
    m = b * np.maximum(ze - 1, 0)
    second = (l > 0.5) & (m > 1)
    up = np.where(second, 1 - np.log(2.0) + m - 1 - np.log(np.maximum(m, 1)) / 2, m - np.log1p(m)) / (b * (1 + l))
    c = b / (1 + l)
    zs = np.clip(1 - (1 + l) / ((1 + l - n) * b), 1e-300, 1)       # where the two branches meet
    nn = np.maximum(n, 1e-300)
    low = c * h(np.maximum(ze, zs)) + np.where(ze < zs, np.log(zs / np.minimum(ze, zs)) - b * (zs - np.minimum(ze, zs)) / nn, 0)
    return np.where(n >= l, h(ze), np.where(ze >= 1, up, low))


def reduce_city(c):
    """original rates and equilibrium (Lam, mu, nu, al, ka, ga, de, da, dy, eta, J) -> normalised parameters"""
    p = dict(c)
    p["r0"] = c["al"] + c["ka"] + c["mu"] + c["da"]
    p["ry"] = c["ga"] + c["mu"] + c["dy"]
    p["ez"] = c["de"] + c["mu"] + c["eta"]
    p["a"] = c["J"] / p["r0"]
    p["y"] = c["al"] * p["a"] / p["ry"]
    # x* and z* solve the two linear balance equations
    det = (c["mu"] + c["nu"]) * p["ez"] - c["de"] * c["nu"]
    inflow = c["ka"] * p["a"] + c["ga"] * p["y"]
    p["x"] = ((c["Lam"] - c["J"]) * p["ez"] + c["de"] * inflow) / det
    p["z"] = (inflow + c["nu"] * p["x"]) / p["ez"]
    p["ret"] = c["de"] / (c["de"] + c["eta"])                       # return probabilities, mu not counted
    p["py"] = p["ret"] * c["ga"] / (c["ga"] + c["dy"])
    p["pa"] = (p["ret"] * c["ka"] + c["al"] * p["py"]) / (c["al"] + c["ka"] + c["da"])
    G = p["r0"] * p["ry"] / (c["al"] * p["py"] / p["pa"] + p["ry"])
    unit = p["pa"] * p["a"] + p["py"] * p["y"]
    p["Gam"], p["unit"] = G, unit
    p["l"] = p["pa"] * p["x"] / unit
    p["n"] = p["ret"] * c["nu"] / p["pa"] / G * p["l"]
    p["zs"] = p["ret"] * p["z"] / unit
    p["psi"] = 1 - p["pa"]
    p["m"] = c["mu"] / G
    p["r"] = p["r0"] / G
    p["k"] = (p["ret"] * c["ka"] / p["pa"] + c["mu"]) / G
    p["g"] = p["ry"] / G
    p["dl"] = (c["de"] + c["eta"]) / G
    p["Ss"] = 1 + p["l"] + p["zs"]
    return p


def best_scale(S, z, p):
    """the maximiser A in the definition of Phi (bisection in ln A, then the best of a grid of stationary points)"""
    psi, Ss, l, n, zs = (np.asarray(p[k], float) for k in ("psi", "Ss", "l", "n", "zs"))

    def value(L):
        A = np.exp(L)
        return (1 - A) * S / psi + Ss / psi * L + zs * potential(A * z / zs, l, n)

    def deriv(L):
        A = np.exp(L)
        return -A * S / psi + Ss / psi + A * z * slope(A * z / zs, l, n)

    # A S = S* + psi z g(z) with -z* <= z g <= min(z, z - z*), so A lies in this interval
    lo = np.log((Ss - psi * zs) / S)
    hi = np.log(Ss / (S - psi * z))
    grid = lo + (hi - lo) * np.linspace(0, 1, 41)[:, None]
    val = value(grid)
    i = np.argmax(val, axis=0)
    j = np.arange(val.shape[1])
    a, b = grid[np.maximum(i - 1, 0), j], grid[np.minimum(i + 1, 40), j]
    for _ in range(60):
        mid = (a + b) / 2
        up = deriv(mid) > 0
        a, b = np.where(up, mid, a), np.where(up, b, mid)
    L = (a + b) / 2
    return np.exp(L), value(L)


def reserve_weight(T, p):
    """w(theta T) in the reserve L, cut off below -1 + eps"""
    r, g, l = p["r"], p["g"], p["l"]
    eps = 1 / (2 + (1 + l) * np.maximum(1, r**2 / (g * (r - 1) ** 2)))
    t = g / r * T
    return np.where(t >= -1 + eps, t / (1 + np.maximum(t, -1 + eps)), -(1 - eps) / eps)


def admissible(c):
    """condition (B)"""
    return c["ka"] * (c["al"] + c["ka"] + c["da"]) <= (c["ka"] * (c["ga"] + c["dy"]) + c["al"] * c["ga"]) * (1 + 1e-12)
