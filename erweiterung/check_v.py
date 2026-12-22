"""V' computed directly from the model equations (not from the formula), on random networks and states.

Usage: python check_v.py {sirs|seirs|sairs|outside} seed [control]
  sirs   part A, 1 to 5 cities, with and without births
  seirs  part B
  sairs  part C, only networks with 0 <= theta_i <= q_i
  outside  the same function on networks that violate this condition (V' > 0 is expected somewhere)
  control: uses the plain weight without the extra term k in front of G(y); V' > 0 must then be found
Prints the largest V'/scale found, scale = sum of absolute values of the terms.
"""
import sys
import numpy as np
from model import random_network, equilibrium, weights


def states(rng, eq, m):
    e = np.array(eq)                                          # 4 x n
    k = rng.choice([1e-3, .03, .3, 1, 3, 8], (m, 1, 1))
    q = e * np.exp(rng.normal(size=(m,) + e.shape) * k)
    far = rng.random(m) < .4
    q[far] = np.exp(rng.uniform(-25, 0, (far.sum(),) + e.shape) * rng.choice([.1, .4, 1], (far.sum(), 1, 1)))
    q[:, e[:, 0] == 0] = 0
    return q / q.sum(1, keepdims=True)


def vdot_seirs(P, eq, S, control=False):
    x, a, y, z = eq
    c, B, D, q, p, k = weights(P, eq)
    X, A, Y, Z = S[:, 0], S[:, 1], S[:, 2], S[:, 3]
    f = A @ P["WA"].T + Y @ P["WI"].T
    kk = 0 * k if control else k
    parts = [c * (1 - x / X) * t for t in (P["mu"] * (1 - X), P["de"] * Z, -X * f)]
    parts += [c * (1 - a / A) * t for t in (X * f, -(P["al"] + P["kap"] + P["mu"]) * A)]
    wy = (q * B + D * kk) / ((P["ga"] + P["mu"]) * y)
    parts += [wy * (1 - y / Y) * t for t in (P["al"] * A, -(P["ga"] + P["mu"]) * Y)]
    wz = D * (a + y) / ((P["de"] + P["mu"]) * z)
    parts += [wz * (1 - z / Z) * t for t in (P["kap"] * A, P["ga"] * Y, -(P["de"] + P["mu"]) * Z)]
    parts = np.array(parts)
    return parts.sum((0, 2)), np.abs(parts).sum((0, 2))


def vdot_sirs(P, eq, S, control=False):
    x, y, z = eq
    M = x[:, None] * P["WI"] * y
    c = np.abs(np.linalg.svd((np.diag(M.sum(1)) - M).T)[2][-1])
    X, Y, Z = S[:, 0], S[:, 1], S[:, 2]
    f = Y @ P["WI"].T
    wz = c * P["de"] * y / (P["de"] + P["mu"]) * (0 if control else 1)
    parts = [c * (1 - x / X) * t for t in (P["mu"] * (1 - X), P["de"] * Z, -X * f)]
    parts += [c * (1 - y / Y) * t for t in (X * f, -(P["ga"] + P["mu"]) * Y)]
    parts += [wz * (1 - z / Z) * t for t in (P["ga"] * Y, -(P["de"] + P["mu"]) * Z)]
    parts = np.array(parts)
    return parts.sum((0, 2)), np.abs(parts).sum((0, 2))


def main(model, seed, control=False, nets=1500, m=4000):
    rng = np.random.default_rng(seed)
    worst, pos, used, skipped, posnets = -np.inf, 0, 0, 0, 0
    while used < nets:
        P = random_network(rng, model)
        if model == "sirs":                                   # same equilibrium solver with a very short first stage removed
            g, T = P["WI"] / (P["ga"] + P["mu"]), (1 + P["ga"] / (P["de"] + P["mu"])) / (P["ga"] + P["mu"])
            if np.abs(np.linalg.eigvals(g)).max() <= 1.001:
                continue
            J = 1 / T
            for _ in range(20000):
                J = (g @ J) / (1 + T * (g @ J))
            y = J / (P["ga"] + P["mu"])
            eq = (1 - T * J, y, P["ga"] * y / (P["de"] + P["mu"]))
            S, fn = states(rng, eq, m), vdot_sirs
        else:
            eq = equilibrium(P)
            if eq is None or min(e.min() for e in eq) < 1e-9:
                continue
            c, B, D, q, p, k = weights(P, eq)
            th = k / (eq[1] + eq[2])
            inside = ((th >= 0) & (th <= q)).all()
            wy = q * B + D * k
            if (model == "sairs" and not inside) or (model == "outside" and (inside or wy.min() <= 0)):
                skipped += 1
                continue
            S, fn = states(rng, eq, m), vdot_seirs
        val, sc = fn(P, eq, S, control)
        r = val / sc
        used += 1
        n_pos = int((r > 1e-9).sum())
        pos += n_pos
        posnets += n_pos > 0
        worst = max(worst, r.max())
    print(f"{model}{' CONTROL' if control else ''} seed {seed}: {used} networks, {used * m} states, V' > 0 in {pos} states "
          f"({posnets} networks), largest V'/scale {worst:.3g}" + (f"; {skipped} networks not of this kind skipped" if skipped else ""))


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), len(sys.argv) > 3)
