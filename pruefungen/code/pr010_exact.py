"""Check of pull request 10 with exact fractions; written without code from the pull request.

Run directly: examples E1, E2 (condition B), E3 (condition B0), Jacobian at the equilibrium and the
sign of V' at exact states. The states include one city at y = 0, y -> 0 and the equilibrium's surroundings.
"""
import random
from fractions import Fraction as Q

R = range(2)


def system(W, x, y, z):
    """All quantities of SATZ.md, section 1. The rates follow from the equilibrium."""
    W = [[Q(c) for c in r] for r in W]
    x, y, z = ([Q(c) for c in u] for u in (x, y, z))
    assert all(x[i] + y[i] + z[i] == 1 and min(x[i], y[i], z[i]) > 0 for i in R)
    I = [sum(W[i][j] * y[j] for j in R) for i in R]
    g = [x[i] * I[i] / y[i] for i in R]
    d = [g[i] * y[i] / z[i] for i in R]
    N = x[1] * W[1][0] * y[0] ** 2 + x[0] * W[0][1] * y[1] ** 2
    p = [x[1] * W[1][0] * y[0] / N, x[0] * W[0][1] * y[1] / N]
    P = [p[i] * x[i] for i in R]
    b = [[W[i][j] / p[j] for j in R] for i in R]
    m = [b[i][0] - b[i][1] for i in R]
    assert p[0] * y[0] + p[1] * y[1] == 1
    assert all(sum(P[i] * W[i][j] for i in R) == g[j] * p[j] for j in R)
    assert P[0] * m[0] + P[1] * m[1] == g[0] - g[1]
    k = [d[i] * (g[i] + d[i]) / g[i] for i in R]
    return dict(W=W, g=g, d=d, x=x, y=y, z=z, p=p, P=P, b=b, m=m, I=I, k=k, th=p[0] * y[0])


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)))


def form(D, mu, eta, j, u):
    """F_j at u = (a1, a2, zeta1, zeta2)."""
    a, c, G = u[:2], u[2:], sum(u)
    v, s = D["th"] * G - a[0] - c[0], 0
    for i in R:
        l = 1 - mu[i]
        A = l / D["P"][i]
        s += (eta * A * D["b"][i][j] * a[i] ** 2 + A * D["k"][i] * c[i] ** 2
              + G * (D["b"][i][j] - l * D["I"][i]) * a[i] + v * l * D["m"][i] * a[i])
    return s


def condition_B(D, mu, eta):
    """The twelve numbers of condition B: eight minors (matrix by polarisation of F_j), four of (B2)."""
    E = [[Q(int(r == s)) for s in range(4)] for r in range(4)]
    minors, corners = [], []
    for j in R:
        diag = [form(D, mu, eta, j, e) for e in E]
        M = [[(form(D, mu, eta, j, [a + b for a, b in zip(E[r], E[s])]) - diag[r] - diag[s]) / 2
              for s in range(4)] for r in range(4)]
        minors += [det([r[:n] for r in M[:n]]) for n in (1, 2, 3, 4)]
    s, th, l = eta / (1 - eta), D["th"], [1 - c for c in mu]
    w = [1 - th, -th]
    K = [l[i] / D["P"][i] * D["k"][i] for i in R]
    c = max(Q(0), l[1] * D["m"][1] - l[0] * D["m"][0])
    for j in R:
        for q in R:
            L = [D["b"][i][j] - l[i] * D["I"][i] + s * l[i] * (D["b"][i][q] - D["I"][i]) for i in R]
            r = [th - s * w[q], 1 - th + s * w[q]]
            corners.append(sum(L[i] * r[i] - L[i] ** 2 / (4 * K[i]) for i in R) - c * s ** 2 * w[q] ** 2)
    return minors, corners


def condition_B0(D):
    """Smallest slack in B0 (positive if B0 holds) and kappa."""
    kappa = min([D["I"][i] / 2 for i in R] + [D["k"][i] / (4 * D["P"][i]) for i in R])
    slack = [kappa - 18 * abs(c) for c in D["m"]]
    slack += [D["b"][i][j] - 24 * abs(c) * D["P"][i] for i in R for j in R for c in D["m"]]
    return min(slack), kappa


def vdot(D, mu, y, z):
    """V' from the model equations."""
    x = [1 - y[i] - z[i] for i in R]
    inf = [x[i] * sum(D["W"][i][j] * y[j] for j in R) for i in R]
    dx = [-inf[i] + D["d"][i] * z[i] for i in R]
    dy = [inf[i] - D["g"][i] * y[i] for i in R]
    dz = [D["g"][i] * y[i] - D["d"][i] * z[i] for i in R]
    h = sum(D["p"][i] * y[i] for i in R)
    return (sum((1 - mu[i]) * D["p"][i] / D["x"][i]
                * ((x[i] - D["x"][i]) * dx[i] + D["d"][i] / D["g"][i] * (z[i] - D["z"][i]) * dz[i]) for i in R)
            + (1 - 1 / h) * sum(D["p"][i] * dy[i] for i in R))


def jacobian_det(D):
    """Determinant of the linearisation in (y1, y2, z1, z2) at the equilibrium."""
    M = [[Q(0)] * 4 for _ in range(4)]
    for i in R:
        for j in R:
            M[i][j] += D["x"][i] * D["W"][i][j]
        M[i][i] -= D["I"][i] + D["g"][i]
        M[i][2 + i] -= D["I"][i]
        M[2 + i][i] += D["g"][i]
        M[2 + i][2 + i] -= D["d"][i]
    return det(M)


def fractions3(rnd, low=0):
    u = [Q(rnd.randint(low, 40)) for _ in range(3)]
    return [c / sum(u) for c in u] if sum(u) else [Q(1), Q(0), Q(0)]


def attack(D, mu, rnd, count):
    """V' < 0 at exact admissible states. Returns (states, states with one city at y = 0, max V'/dist^2)."""
    n = edge = 0
    worst = None
    for t in range(count):
        s = [fractions3(rnd), fractions3(rnd)]
        y, z = [s[i][1] for i in R], [s[i][2] for i in R]
        kind = t % 6
        if kind in (1, 5):
            y[t // 6 % 2] = Q(0)
        if kind in (3, 5) and rnd.random() < .7:
            z = list(D["z"])
        if kind in (2, 3, 5):
            f = Q(1, 10 ** rnd.randint(0, 12))
            y = [c * f for c in y]
        if kind == 4:
            f = Q(1, 10 ** rnd.randint(1, 8))
            y = [D["y"][i] + f * (y[i] - D["y"][i]) for i in R]
            z = [D["z"][i] + f * (z[i] - D["z"][i]) for i in R]
        y = [y[i] if y[i] + z[i] <= 1 else y[i] * (1 - z[i]) for i in R]
        if y == [0, 0] or (y == D["y"] and z == D["z"]):
            continue
        assert min(y + z) >= 0 and all(y[i] + z[i] <= 1 for i in R)
        val = vdot(D, mu, y, z)
        assert val < 0, (D, mu, y, z, val)
        dist = sum((y[i] - D["y"][i]) ** 2 + (z[i] - D["z"][i]) ** 2 for i in R)
        n, edge = n + 1, edge + (0 in y)
        worst = max(float(val / dist), worst if worst is not None else -1e99)
    return n, edge, worst


def examples():
    half, quarter = [Q(1, 2)] * 2, [Q(1, 4)] * 2
    E1 = system([[1, 2], [3, 1]], half, quarter, quarter)
    E2 = system([[5, 5], [5, Q(24, 5)]], [Q(1, 10)] * 2, [Q(1, 100)] * 2, [Q(89, 100)] * 2)
    E3 = system([[1, Q(101, 100)], [Q(51, 50), 1]], half, quarter, quarter)
    assert E1["g"] == E1["d"] == [Q(3, 2), 2]
    assert E2["g"] == [1, Q(49, 50)] and E2["d"] == [Q(1, 89), Q(49, 4450)]
    assert E3["g"] == E3["d"] == [Q(201, 200), Q(101, 100)]
    return E1, E2, E3


if __name__ == "__main__":
    rnd = random.Random(77)
    E1, E2, E3 = examples()
    for name, D, mu, eta in (("E1", E1, [Q(1, 4)] * 2, Q(1, 4)),
                             ("E2", E2, [Q(1, 50)] * 2, Q(1, 20))):
        minors, corners = condition_B(D, mu, eta)
        print(name, "condition B:", min(minors + corners) > 0, "minors", ["%.3g" % float(c) for c in minors],
              "corners", ["%.3g" % float(c) for c in corners])
        print("  det J =", jacobian_det(D), " attack:", attack(D, mu, rnd, 12000))
    slack, kappa = condition_B0(E3)
    print("E3 condition B0:", slack > 0, "kappa", kappa, "slack %.3g" % float(slack))
    print("  det J =", jacobian_det(E3), " attack:", attack(E3, [kappa / c for c in E3["I"]], rnd, 12000))
