"""Theorem 2 (shares, births per head b >= d): V' <= 0 directly from the model.  Usage: check_theorem2.py MODE [networks]
MODE: ok | no_square (quadratic term dropped) | outside (d = 20 b)"""
import sys
import numpy as np
from model import balance, random_network, rhs, states

G = lambda r: r - 1 - np.log(r)
if __name__ == "__main__":
    mode, nets = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    rng = np.random.default_rng(2)
    bad, worst, count = 0, -1e9, 0
    for _ in range(nets):
        while True:
            P, eq = random_network(rng, "B")
            if mode != "outside":
                break
            b = P["d"] / 20                      # rebuild the equilibrium with small b
            y = rng.random(len(b)) ** 2
            E = P["de"] + b - P["d"] * y
            zz = P["ga"] * y / E
            if (E > 0).all() and (y + zz < 1).all():
                xx = 1 - y - zz
                W = P["W"] * ((P["ga"] + P["d"] + b - P["d"] * y) * y / xx / (P["W"] @ y))[:, None]
                P, eq = dict(P, b=b, W=W), (xx, y, zz)
                break
        beta0 = eq[0][:, None] * P["W"] * eq[1]
        c = balance(beta0)
        e = P["de"] + P["b"]
        w = states(rng, eq, 3000)
        N = sum(w)
        x, y, z = (t / N for t in w)
        dx = rhs("B", P, x, y, z)
        lam = P["d"] * eq[1] / e * (mode != "no_square")
        gr = (1 - eq[0] / x, 1 - eq[1] / y, P["de"] * eq[1] / e * (1 - eq[2] / z) + lam * (z / eq[2] - 1))
        dV = (c * sum(a * b for a, b in zip(gr, dx))).sum(1)
        size = (c * sum(np.abs(a * b) for a, b in zip(gr, dx))).sum(1) + beta0.sum() * 1e-3 * c.min()
        rel = dV / size
        bad, worst, count = bad + (rel > 1e-9).any(), max(worst, rel.max()), count + len(rel)
    print(f"{mode}: {nets} networks, {count} states, networks with V'>0: {bad}, largest V'/size {worst:.2e}")
