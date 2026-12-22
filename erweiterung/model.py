"""Network model with births/deaths, a first infected stage a and a second one y. Used by the numerical checks.

x' = mu (1-x) + de z - x f,           f_i = sum_j (WA_ij a_j + WI_ij y_j)
a' = x f - (al + kap + mu) a
y' = al a - (ga + mu) y
z' = kap a + ga y - (de + mu) z
SEIRS: WA = 0, kap = 0 (a = latent).  Shares add up to 1 in every city.
"""
import numpy as np


def rhs(P, x, a, y, z):
    f = P["WA"] @ a + P["WI"] @ y
    return (P["mu"] * (1 - x) + P["de"] * z - x * f, x * f - (P["al"] + P["kap"] + P["mu"]) * a,
            P["al"] * a - (P["ga"] + P["mu"]) * y, P["kap"] * a + P["ga"] * y - (P["de"] + P["mu"]) * z)


def equilibrium(P):
    """Endemic equilibrium from the fixed point J = (1 - T J) K J (J = new infections per time); None if R0 <= 1."""
    A = 1 / (P["al"] + P["kap"] + P["mu"])
    Y = A * P["al"] / (P["ga"] + P["mu"])
    Z = (P["kap"] * A + P["ga"] * Y) / (P["de"] + P["mu"])
    K, T = P["WA"] * A + P["WI"] * Y, A + Y + Z
    if np.abs(np.linalg.eigvals(K)).max() <= 1:
        return None
    J = 1 / T
    for _ in range(100000):
        g = K @ J
        new = g / (1 + T * g)
        if np.abs(new / J - 1).max() < 1e-15:
            break
        J = new
    # two Newton steps
    n = len(J)
    for _ in range(3):
        g = K @ J
        F = J - (1 - T * J) * g
        J = J - np.linalg.solve(np.eye(n) + np.diag(T * g) - (1 - T * J)[:, None] * K, F)
    return 1 - T * J, A * J, Y * J, Z * J


def random_network(rng, model, spread=2.0):
    n = rng.integers(1, 6)
    ln = lambda *size: np.exp(rng.normal(0, spread, size))
    ring = np.zeros((n, n))
    ring[np.arange(n), (np.arange(n) + 1) % n] = 1
    mask = np.maximum(ring, rng.random((n, n)) < rng.choice([0, .3, 1]))
    P = dict(WI=ln(n, n) * mask, WA=ln(n, n) * mask, al=ln(n), kap=ln(n), ga=ln(n), de=ln(n),
             mu=ln(n) * rng.choice([0, 1, .05]))
    if model == "seirs":
        P["WA"] = 0 * P["WA"]
        P["kap"] = 0 * P["kap"]
    return P


def weights(P, eq):
    """c, B, D, q, p, k of SATZ.md."""
    x, a, y, z = eq
    n = len(x)
    M = x[:, None] * (P["WA"] * a + P["WI"] * y)
    L = np.diag(M.sum(1)) - M
    c = np.abs(np.linalg.svd(L.T)[2][-1])
    B = c * M.sum(1)
    q = (c[:, None] * x[:, None] * P["WI"] * y).sum(0) / B
    D = c * P["de"] * z
    p = P["kap"] * a / (P["kap"] * a + P["ga"] * y)
    return c, B, D, q, p, a - p * (a + y)
