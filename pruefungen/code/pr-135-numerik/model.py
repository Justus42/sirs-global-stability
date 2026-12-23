"""Rates, equilibrium and the conditions (K), (Z), (B) for the ring of 400 pairs.

Written from the equations only; none of the programs of pull request 135 were used.
Model of one city: x' = muS(1-x) - x F + delta z,  y' = x F - (gamma+muI) y,
                   z' = gamma y - (delta+muR) z,   F = weight * y(predecessor).
The decimals in input/rates_n400.txt are taken as exact.
"""
import json
import os

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
KEYS = ("muS", "muI", "muR", "gamma", "delta")


def load(path=None):
    """Return (n, M, C, W_M_from_C, W_C_from_M), rates as mpf."""
    with open(path or os.path.join(HERE, "input", "rates_n400.txt")) as f:
        d = json.load(f)
    M = {k: mp.mpf(d["M"][k]) for k in KEYS}
    C = {k: mp.mpf(d["C"][k]) for k in KEYS}
    return d["n"], M, C, mp.mpf(d["W_M_from_C"]), mp.mpf(d["W_C_from_M"])


def derived(c):
    """r, e, L = re - gamma delta (without cancellation), q1 (smaller root), slope k of y* = k(1-x*)."""
    r, e = c["gamma"] + c["muI"], c["delta"] + c["muR"]
    L = c["gamma"] * c["muR"] + c["delta"] * c["muI"] + c["muI"] * c["muR"]
    q1 = 2 * L / (r + e + mp.sqrt((r - e) ** 2 + 4 * c["gamma"] * c["delta"]))
    return r, e, L, q1, c["muS"] * e / L


def equilibrium(M, C, wM, wC):
    """All equilibria with infection that are equal in all pairs.

    y = k(1-x) from the linear part; x_M wM y_C = r_M y_M and x_C wC y_M = r_C y_C.
    Hence x_M x_C = rho := r_M r_C/(wM wC), and dividing leaves a linear equation in x_M.
    """
    rM, _, _, _, kM = derived(M)
    rC, _, _, _, kC = derived(C)
    rho = rM * rC / (wM * wC)
    # x_M wM kC (1 - rho/x_M) = rM kM (1 - x_M)  is linear in x_M: exactly one root.
    xM = (rM * kM + wM * kC * rho) / (wM * kC + rM * kM)
    xC = rho / xM
    out = {}
    for name, c, x, k in (("M", M, xM, kM), ("C", C, xC, kC)):
        y = k * (1 - x)
        out[name] = (x, y, c["gamma"] * y / (c["delta"] + c["muR"]))
    out["M_F"], out["C_F"] = wM * out["C"][1], wC * out["M"][1]
    return out


def conditions(c, x, F):
    """Left/right sides of (K), (Z), (B) at nu = 0. A ratio <= 1 (for (B): < 1) means satisfied."""
    r, e, L, q1, _ = derived(c)
    a = c["muS"]
    gd = c["gamma"] * c["delta"]
    big_m = a * e
    big_b = e * big_m + a * r**2 + gd * (r + a + e)
    eps = min(a, r * big_m / L, big_b / (r**2 + e**2 + 2 * gd))
    P = 1 / x
    b = max(F / (eps * (1 + P)), F / (2 * (eps - a + a * P)))
    return {"K": a / q1, "Z": a / (2 * q1), "B": b}
