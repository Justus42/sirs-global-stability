"""Theorem 1: V' <= 0, with V' taken from the definition of V and the model by a complex step (no hand derivative).
Also compares V' with the closed formula of SATZ.md.  Usage: check_theorem1.py MODE [networks]
MODE: ok | wide (three death rates, mu_1 > min(mu_2, mu_3) in every city, condition (A)) | no_phi (Phi dropped) | no_cap (f = u ln u - u + 1 for all u) | half (Phi halved)
"""
import sys
import numpy as np
from model import balance, random_network, rhs, states

G = lambda r: r - 1 - np.log(r)
np.seterr(all="ignore")


def pieces(P, eq, mode):
    ga, de, d, mu, eta = (P[k] for k in ("ga", "de", "d", "mu", "eta"))
    xs, ys, zs = eq
    e, r = de + mu + eta, ga + d + mu
    g = ga * xs / zs
    T = ga + d + e + g
    return dict(T=T, th=g / T, phi=(ga + d) / T, m1=mu / T, ev=e / T, q0=ga * de / (r * e), J=r * ys,
                eps=(d * de + eta * (ga + d)) / T ** 2, nu=mu * xs / (r * ys))


def Phi(Q, n, u, mode):
    eps, cap = Q["eps"], Q["phi"] / Q["eps"] if mode != "no_cap" else np.inf + 0 * Q["eps"]
    lu, k = np.log(u), u * np.log(u) - u + 1
    f = np.where(lu.real > cap, cap * u - np.exp(np.minimum(cap, 600)) + 1, k)
    low = (n - 1 - np.log(n)) / eps + k * np.where(n.real < 1, 1 / n, 1)
    return np.where(u.real < 1, low, (n - 1 - np.log(n - eps * f)) / eps) * dict(no_phi=0, half=.5).get(mode, 1)


def V(P, eq, Q, c, x, y, z, mode):
    s, v, u = x / eq[0], y / eq[1], z / eq[2]
    n = Q["th"] * s + Q["phi"] * u + Q["ev"] * v
    return (c * (eq[0] * G(s) + eq[1] * G(v) + Q["J"] * Q["q0"] / Q["T"] * Phi(Q, n, u, mode))).sum(1)


def formula(P, eq, Q, beta, c, x, y, z):
    p, v, u = x / eq[0], y / eq[1], z / eq[2]
    th, phi, eps, m1 = Q["th"], Q["phi"], Q["eps"], Q["m1"]
    n = th * p + phi * u + Q["ev"] * v
    lu, k, cap = np.log(u), u * np.log(u) - u + 1, phi / eps
    fp = np.minimum(lu, cap)
    f = np.where(lu > cap, cap * u - np.exp(np.minimum(cap, 600)) + 1, k)
    D = n - eps * f
    Pu = np.where(u > 1, fp / D, lu * np.maximum(1, 1 / n))
    Pn = np.where(u > 1, (1 - 1 / D) / eps, (1 - 1 / n) / eps - np.where(n < 1, k / n ** 2, 0))
    E = np.log(p) - u + u / p + Pu * ((1 - th) * u + th * p - n) + Pn * (m1 * (n - 1) + eps * (u - 1))
    city = c * Q["J"] * ((1 - Q["q0"]) * G(1 / p) + Q["nu"] * (p - 1) ** 2 / p + Q["q0"] * E)
    coup = sum(beta[i, j] * G(p[:, i] * v[:, j] / v[:, i]) for i in range(len(c)) for j in range(len(c)) if beta[i, j] > 0)
    return -coup - city.sum(1)


if __name__ == "__main__":
    mode, nets = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    rng = np.random.default_rng(1)
    bad, worst, dev, count, muroya = 0, -1e9, 0, 0, 0
    for _ in range(nets):
        P, eq = random_network(rng, "I", wide=mode == "wide")
        Q = pieces(P, eq, mode)
        beta0 = eq[0][:, None] * P["W"] * eq[1]
        c = balance(beta0)
        x, y, z = states(rng, eq, 3000)
        dx = rhs("I", P, x, y, z)
        h = 1e-30
        dV = V(P, eq, Q, c, *(a + 1j * h * b for a, b in zip((x, y, z), dx)), mode).imag / h
        size = (c * sum(np.abs(b * (1 - e / a)) for a, b, e in zip((x, y), dx, eq))).sum(1) + (c * Q["J"]).sum()
        rel = dV / size
        ok = np.isfinite(rel)
        count += ok.sum()
        worst = max(worst, rel[ok].max())
        bad += (rel[ok] > 1e-9).any()
        muroya += (P["mu"] * eq[0] < P["de"] * eq[2]).any()
        if mode in ("ok", "wide"):
            dev = max(dev, np.nanmax(np.abs(dV - formula(P, eq, Q, c[:, None] * beta0, c, x, y, z)) / size))
    print(f"{mode}: {nets} networks ({muroya} violate mu x* >= de z* somewhere), {count} states, networks with V'>0: {bad}, "
          f"largest V'/size {worst:.2e}" + (f", formula off by at most {dev:.1e}" if mode in ("ok", "wide") else ""))
