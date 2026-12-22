"""Point 3: sign of V' (explicit weights of point 2) near y = 0, two cities.

For y = rho*(u_1 y_1*, u_2 y_2*) and rho -> 0, with t = u_2/u_1 and s_i = (1-z_i)/x_i*:
    V' -> beta_12 (s_1 + s_2 - s_1 t - s_2/t) - sum_i b_i (gamma_i+delta_i)(z_i-z_i*)^2,
maximal at t = sqrt(s_2/s_1), where the bracket is (sqrt(s_1)-sqrt(s_2))^2.
"""
import json
import random
from fractions import Fraction as Q
from math import isqrt

import numpy as np
import sympy as sp

from model import DISTRIBUTIONS, sample_parameters
from p2_identity import left_kernel, random_system
from weights import System, adversary, find_weights


def symbolic():
    s1, s2, t, k, v1, v2 = sp.symbols("s1 s2 t k v1 v2", positive=True)
    f = s1 + s2 - s1 * t - s2 / t
    opt = sp.sqrt(s2 / s1)
    a = sp.simplify(sp.expand(f.subs(t, opt) - (sp.sqrt(s1) - sp.sqrt(s2)) ** 2)) == 0
    b = sp.simplify(sp.diff(f, t).subs(t, opt)) == 0 and sp.diff(f, t, 2) == -2 * s2 / t**3
    # identical cities, z = z*: s_i = 1 + k(1-v_i), k = y*/x*. The mixed terms are <= 0.
    S1, S2 = 1 + k * (1 - v1), 1 + k * (1 - v2)
    g = S1 * (1 - v2 / v1) + S2 * (1 - v1 / v2)
    c = sp.simplify(g + (1 + k) * (v1 - v2) ** 2 / (v1 * v2)) == 0
    return a, b, c


def vdot_exact(W, g, d, xs, ys, y, z):
    """V' from its definition, explicit weights, exact rationals."""
    M = [[xs[i] * W[i][j] * ys[j] for j in range(2)] for i in range(2)]
    c = [Q(int(q.p), int(q.q)) for q in left_kernel(M)[0]]
    if c[0] < 0:
        c = [-q for q in c]
    total = Q(0)
    for i in range(2):
        x, zs = 1 - y[i] - z[i], g[i] * ys[i] / d[i]
        assert min(x, y[i], z[i]) > 0
        inf = x * sum(W[i][j] * y[j] for j in range(2))
        total += (c[i] / xs[i] * (x - xs[i]) * (d[i] * z[i] - inf)
                  + c[i] * d[i] / (xs[i] * g[i]) * (z[i] - zs) * (g[i] * y[i] - d[i] * z[i])
                  + c[i] * (1 - ys[i] / y[i]) * (inf - g[i] * y[i]))
    return total


def sqrt_q(q, digits=20):
    return Q(isqrt(q.numerator * 10 ** (2 * digits) // q.denominator), 10**digits)


def critical_state_exact(rnd):
    """Number of random rational systems where V' > 0 holds exactly."""
    hits = trials = 0
    for _ in range(500):
        W, g, d, xs, ys = random_system(rnd, 2, sparse=False)
        s = [1 + ys[i] / xs[i] for i in range(2)]
        if s[0] == s[1]:
            continue
        trials += 1
        t = sqrt_q(s[1] / s[0])
        zs = [g[i] * ys[i] / d[i] for i in range(2)]
        for k in range(2, 16):
            rho = Q(1, 10**k)
            if vdot_exact(W, g, d, xs, ys, [rho * ys[0], rho * t * ys[1]], zs) > 0:
                hits += 1
                break
    return hits, trials


def identical_counterexample():
    """Two identical cities, W of rank one, all rates exact."""
    W = [[Q(5), Q(5)], [Q(5), Q(5)]]
    g, d = [Q(1)] * 2, [Q(1, 100)] * 2
    xs = [Q(1, 10)] * 2
    ys = [(1 - xs[0]) * d[0] / (g[0] + d[0])] * 2
    assert xs[0] * (W[0][0] + W[0][1]) == g[0]
    best = None
    for i in range(1, 100):
        for j in range(i + 1, 100):
            z = [Q(i, 100), Q(j, 100)]
            t = sqrt_q((1 - z[1]) / (1 - z[0]), 3)
            y = [Q(1, 10**6), t * Q(1, 10**6)]
            if max(y[k] + z[k] for k in range(2)) >= 1:
                continue
            val = vdot_exact(W, g, d, xs, ys, y, z)
            if best is None or val > best[0]:
                best = (val, y, z)
    return dict(W="[[5,5],[5,5]]", gamma="1", delta="1/100", x_star="1/10", y_star=str(ys[0]),
                y=[str(q) for q in best[1]], z=[str(q) for q in best[2]],
                Vdot_exact_positive=best[0] > 0, Vdot=float(best[0]))


def explicit_weights(S):
    """Explicit weights in the scaled coordinates of weights.System (n = 2)."""
    M = S.x[:, None] * S.W * S.y
    c = np.array([M[1, 0], M[0, 1]])
    w = np.concatenate([c, c, c])
    return w / w.sum()


def random_pairs(rng, dist, m, identical):
    """How often does the adversary find V' > 0 for the explicit weights?"""
    pos = cond = cond_pos = free = 0
    for _ in range(m):
        while True:
            W, g, d = sample_parameters(rng, 2, dist)
            if not identical:
                break
            W, g, d = np.array([[W[0, 0], W[0, 1]], [W[0, 1], W[0, 0]]]), g[[0, 0]], d[[0, 0]]
            if W[0].sum() > g[0]:
                break
        S = System(W, g, d)
        q, val = adversary(S, explicit_weights(S), rng)
        found = val.max() > 1e-9
        pos += found
        if identical:
            x, y = S.x[0], S.y[0]
            suff = W[0, 1] * g[0] * x * (1 - x) / (x + y) > 2 * (g[0] + d[0]) ** 2
            cond += suff
            cond_pos += suff and found
            free += find_weights(S, rng)["status"] == "feasible"
    out = dict(pairs=m, positive=int(pos))
    if identical:
        out.update(sufficient_condition=int(cond), of_these_positive=int(cond_pos),
                   other_weights_found=int(free))
    return out


def main():
    res = {"symbolic (max value, stationary+concave, identical at z*)": symbolic()}
    res["exact V'>0 at the critical state (hits, trials)"] = critical_state_exact(random.Random(3))
    res["identical cities, exact example"] = identical_counterexample()
    for i, dist in enumerate(DISTRIBUTIONS):
        rng = np.random.default_rng([3, i])
        res[f"different cities, {dist}"] = random_pairs(rng, dist, 200, False)
        res[f"identical cities, {dist}"] = random_pairs(rng, dist, 200, True)
    text = json.dumps(res, indent=1)
    print(text)
    return text


if __name__ == "__main__":
    main()
