"""Second check of the stored certificates with 40-digit arithmetic (mpmath).

Shares no code with weights.py or certificates.py: solves for the equilibrium by
root finding and evaluates V' directly from its definition. Also tests that every
one of 3000 random weight vectors is violated at one of the stored states."""
import json
import random

from mpmath import findroot, mp, mpf

mp.dps = 40
random.seed(6)


def load(name):
    with open(f"results/p4_{name}_certificate.json") as f:
        c = json.load(f)
    num = lambda v: [num(t) for t in v] if isinstance(v, list) else mpf(str(v))
    return c, num(c["W"]), num(c["gamma"]), num(c["delta"])


def check(name):
    c, W, g, d = load(name)

    def balance(p, q):
        y = (p, q)
        return [(1 - y[i] * (1 + g[i] / d[i])) * (W[i][0] * p + W[i][1] * q) - g[i] * y[i]
                for i in (0, 1)]

    root = findroot(balance, c["y_star"])
    ys = [root[0], root[1]]
    zs = [g[i] * ys[i] / d[i] for i in (0, 1)]
    xs = [1 - ys[i] - zs[i] for i in (0, 1)]

    def vdot(w, y, z):
        total = 0
        for i in (0, 1):
            x = 1 - y[i] - z[i]
            ydot = x * (W[i][0] * y[0] + W[i][1] * y[1]) - g[i] * y[i]
            zdot = g[i] * y[i] - d[i] * z[i]
            total += (w[i] * (x - xs[i]) * (-ydot - zdot) + w[2 + i] * (z[i] - zs[i]) * zdot
                      + w[4 + i] * (1 - ys[i] / y[i]) * ydot)
        return total

    # JSON floats are exact binary numbers: mpf(float), not mpf(str)
    states = [([mpf(v) for v in y], [mpf(v) for v in z]) for y, z in zip(c["y"], c["z"])]
    sums = [sum(mpf(lam) * vdot([int(k == j) for j in range(6)], *s)
                for lam, s in zip(c["multipliers"], states)) for k in range(6)]
    surviving = 0
    for _ in range(3000):
        w = [mpf(10) ** random.uniform(-6, 6) for _ in range(6)]
        surviving += max(vdot(w, *s) for s in states) <= 0
    print(f"{name}: smallest sum {float(min(sums)):.6f}, random weights surviving: {surviving} of 3000")


if __name__ == "__main__":
    check("example")
    check("identical")
