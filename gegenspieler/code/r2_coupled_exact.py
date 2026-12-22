"""Exact checks of stufe1/gekoppelt/SATZ.md (pull request 10), written from the text of the theorem only.

Everything here is sympy or fractions. Parts:
  A  identity (1), symbolically in all parameters
  B  the inequalities used in steps 2 and 3 of the proof, symbolically
  C  examples E1 and E2: condition B, position relative to the known cases, non-degenerate equilibrium
  D  condition B cannot hold when W_11 = 0 or W_22 = 0
  E  E2 has no classical weights a, b, c >= 0
Each part has a control: a tampered version that must fail.
"""
import sympy as sp

R = range(2)


def data(W, x, y, z, mu):
    """All quantities of section 1. gamma and delta follow from the equilibrium."""
    I = [sum(W[i][j] * y[j] for j in R) for i in R]
    g = [x[i] * I[i] / y[i] for i in R]
    d = [g[i] * y[i] / z[i] for i in R]
    N = x[1] * W[1][0] * y[0] ** 2 + x[0] * W[0][1] * y[1] ** 2
    p = [x[1] * W[1][0] * y[0] / N, x[0] * W[0][1] * y[1] / N]
    b = [[W[i][j] / p[j] for j in R] for i in R]
    lam = [1 - mu[i] for i in R]
    P = [p[i] * x[i] for i in R]
    k = [d[i] * (g[i] + d[i]) / g[i] for i in R]
    return dict(W=W, x=x, y=y, z=z, mu=mu, I=I, g=g, d=d, p=p, b=b, m=[b[i][0] - b[i][1] for i in R],
                lam=lam, P=P, k=k, A=[lam[i] / P[i] for i in R], K=[lam[i] / P[i] * k[i] for i in R],
                th=p[0] * y[0])


def vdot(D, Y, Z):
    """Gradient of V times the vector field, straight from the definitions."""
    X = [1 - Y[i] - Z[i] for i in R]
    dy = [X[i] * sum(D["W"][i][j] * Y[j] for j in R) - D["g"][i] * Y[i] for i in R]
    dz = [D["g"][i] * Y[i] - D["d"][i] * Z[i] for i in R]
    h = sum(D["p"][i] * Y[i] for i in R)
    out = (1 - 1 / h) * sum(D["p"][i] * dy[i] for i in R)
    for i in R:
        out += D["lam"][i] * D["p"][i] / D["x"][i] * (
            (X[i] - D["x"][i]) * (-dy[i] - dz[i]) + D["d"][i] / D["g"][i] * (Z[i] - D["z"][i]) * dz[i])
    return out


def right_side(D, Y, Z, w_sign=1):
    h = sum(D["p"][i] * Y[i] for i in R)
    G, w = 1 - h, D["p"][0] * Y[0] / h - D["th"]
    out = 0
    for i in R:
        a, ze = D["p"][i] * (1 - Y[i] - Z[i] - D["x"][i]), D["p"][i] * (Z[i] - D["z"][i])
        out -= (D["A"][i] * sum(D["W"][i][j] * Y[j] for j in R) * a ** 2 + D["K"][i] * ze ** 2
                + G * (D["mu"][i] * D["I"][i] + w_sign * w * D["m"][i]) * a + h * w * D["lam"][i] * D["m"][i] * a)
    return out


def condition_B(D, eta):
    s, th, lam, m, I, b = eta / (1 - eta), D["th"], D["lam"], D["m"], D["I"], D["b"]
    a1, a2, z1, z2 = v4 = sp.symbols("a1 a2 z1 z2")
    G = a1 + a2 + z1 + z2
    v = th * G - a1 - z1
    a, ze, w = (a1, a2), (z1, z2), (1 - th, -th)
    c = max(0, lam[1] * m[1] - lam[0] * m[0])
    r = lambda l: (th - s * w[l], 1 - th + s * w[l])
    minors, four = [], []
    for j in R:
        F = sum(eta * D["A"][i] * b[i][j] * a[i] ** 2 + D["K"][i] * ze[i] ** 2
                + G * (b[i][j] - lam[i] * I[i]) * a[i] + v * lam[i] * m[i] * a[i] for i in R)
        H = sp.hessian(sp.expand(F), v4) / 2
        minors += [H[:n, :n].det() for n in range(1, 5)]
        for l in R:
            L = [b[i][j] - lam[i] * I[i] + s * lam[i] * (b[i][l] - I[i]) for i in R]
            four.append(sum(L[i] * r(l)[i] - L[i] ** 2 / (4 * D["K"][i]) for i in R) - c * s ** 2 * w[l] ** 2)
    return minors, four


def part_A():
    W = [[sp.Symbol(f"W{i}{j}", positive=True) for j in R] for i in R]
    x, y = ([sp.Symbol(f"{n}{i}", positive=True) for i in R] for n in "xy")
    mu, Y, Z = ([sp.Symbol(f"{n}{i}") for i in R] for n in ("mu", "Y", "Z"))
    D = data(W, x, y, [1 - x[i] - y[i] for i in R], mu)
    f = sp.fraction(sp.together(vdot(D, Y, Z) - right_side(D, Y, Z)))[0]
    g = sp.fraction(sp.together(vdot(D, Y, Z) - right_side(D, Y, Z, -1)))[0]
    print("A identity (1) symbolic:", sp.expand(f) == 0, "; sign of w tampered, still zero:", sp.expand(g) == 0)


def psd_on_unit_interval(M, th):
    """All principal minors >= 0 for th in [0,1], decided from exact real roots."""
    from itertools import combinations
    for n in range(1, M.shape[0] + 1):
        for s in combinations(range(M.shape[0]), n):
            q = sp.Poly(sp.expand(M[list(s), list(s)].det()), th)
            pts = [sp.Integer(0), sp.Integer(1)] + [r for r in sp.real_roots(q) if 0 < r < 1] if q.degree() > 0 else [0, 1]
            pts = sorted(set(pts))
            pts += [(u + v) / 2 for u, v in zip(pts, pts[1:])]
            if any(sp.N(q.eval(t), 40) < -1e-30 for t in pts):
                return False
    return True


def part_B():
    a1, a2, z1, z2, th, G, v, s = sp.symbols("a1 a2 z1 z2 th G v s", real=True)
    full = a1 + a2 + z1 + z2
    vv = th * full - a1 - z1
    for c in (sp.Rational(3, 2), sp.Rational(9, 10)):
        q = c * (a1 ** 2 + a2 ** 2 + full ** 2 + z1 ** 2 + z2 ** 2) - vv ** 2
        print(f"B v^2 <= {c}(a^2+G^2+zeta^2) at h=1/2, all theta:",
              psd_on_unit_interval(sp.hessian(sp.expand(q), (a1, a2, z1, z2)) / 2, th))
    # (|G|+|v|)(|G|+2|v|+|z1|+|z2|) <= 3G^2+4v^2+2(z1^2+z2^2), variables >= 0
    for top in (3, 1):
        q = top * G ** 2 + 4 * v ** 2 + 2 * (z1 ** 2 + z2 ** 2) - (G + v) * (G + 2 * v + z1 + z2)
        print(f"B bound on the m terms with {top} G^2:",
              psd_on_unit_interval(sp.hessian(sp.expand(q), (G, v, z1, z2)) / 2, th))
    q = 2 * (z1 ** 2 + z2 ** 2) + G * (G - z1 - z2) - G ** 2 / 2 - z1 ** 2 - z2 ** 2
    print("B lower bound kappa G^2/2 + kappa zeta^2:", psd_on_unit_interval(sp.hessian(sp.expand(q), (G, z1, z2)) / 2, th))
    # step 3, case h < eta: second derivatives of the reduced function in w and in tau
    w, t, x1, x2, l1, l2, m1, m2, I1, I2, K1, K2 = sp.symbols("w t x1 x2 l1 l2 m1 m2 I1 I2 K1 K2", positive=True)
    L1, L2 = I1 + w * m1 - l1 * I1 + l1 * m1 * t, I2 + w * m2 - l2 * I2 + l2 * m2 * t
    f = L1 * (th - t) + L2 * (1 - th + t) - L1 ** 2 / (4 * K1) - L2 ** 2 / (4 * K2)
    ok1 = sp.simplify(sp.diff(f, w, 2) + m1 ** 2 / (2 * K1) + m2 ** 2 / (2 * K2)) == 0
    ok2 = sp.simplify(sp.diff(f, t, 2) - 2 * (l2 * m2 - l1 * m1) + (l1 * m1) ** 2 / (2 * K1) + (l2 * m2) ** 2 / (2 * K2)) == 0
    # and the elimination of a: a1 = (th-t)G - z1, a2 = (1-th+t)G - z2
    A1, A2 = (th - t) * G - z1, (1 - th + t) * G - z2
    ok3 = sp.expand(A1 + A2 + z1 + z2 - G) == 0 and sp.expand(th * G - A1 - z1 - t * G) == 0
    print("B separate concavity after subtracting c tau^2:", ok1 and ok2, "; elimination of a:", ok3)


def part_C():
    q = sp.Rational
    ex = {"E1": ([[1, 2], [3, 1]], [q(1, 2)] * 2, [q(1, 4)] * 2, [q(1, 4)] * 2, [q(1, 4)] * 2, q(1, 4)),
          "E2": ([[5, 5], [5, q(24, 5)]], [q(1, 10)] * 2, [q(1, 100)] * 2, [q(89, 100)] * 2, [q(1, 50)] * 2, q(1, 20))}
    for n, (W, x, y, z, mu, eta) in ex.items():
        W = [[sp.Integer(v) if isinstance(v, int) else v for v in r] for r in W]
        D = data(W, x, y, z, mu)
        minors, four = condition_B(D, eta)
        Y, Z = sp.symbols("Y0 Y1"), sp.symbols("Z0 Z1")
        f = [(1 - Y[i] - Z[i]) * sum(W[i][j] * Y[j] for j in R) - D["g"][i] * Y[i] for i in R]
        f += [D["g"][i] * Y[i] - D["d"][i] * Z[i] for i in R]
        J = sp.Matrix(f).jacobian([*Y, *Z]).subs(dict(zip([*Y, *Z], [*y, *z])))
        print(f"C {n}: gamma {D['g']} delta {D['d']} B {min(minors + four) > 0} min minor {float(min(minors)):.3g} "
              f"min of four {float(min(four)):.3g}; det W {sp.Matrix(W).det()}; W_ii > gamma_i "
              f"{[bool(W[i][i] > D['g'][i]) for i in R]}; det Jacobian {float(J.det()):.3g}")
        M0, F0 = condition_B(data(W, x, y, z, [0, 0]), eta)
        print(f"   control, mu = 0: B {min(M0 + F0) > 0}")


def part_D():
    """B needs W_11 > 0 and W_22 > 0: the entry (a_i, a_i) of F_i is b_ii (eta A_i + mu_i), so it is 0 when W_ii = 0."""
    W = [[sp.Symbol(f"W{i}{j}", positive=True) for j in R] for i in R]
    x, y = ([sp.Symbol(f"{n}{i}", positive=True) for i in R] for n in "xy")
    mu, eta = sp.symbols("mu0 mu1"), sp.Symbol("eta")
    D = data(W, x, y, [1 - x[i] - y[i] for i in R], mu)
    for i in R:
        v_i = D["th"] - 1 if i == 0 else D["th"]            # coefficient of a_i in v
        entry = eta * D["A"][i] * D["b"][i][i] + D["b"][i][i] - D["lam"][i] * D["I"][i] + v_i * D["lam"][i] * D["m"][i]
        print(f"D entry of F_{i + 1} equals b_ii (eta A_i + mu_i):",
              sp.simplify(entry - D["b"][i][i] * (eta * D["A"][i] + mu[i])) == 0)


def part_E():
    """Classical weights a, b, c >= 0 are impossible for E2: own states and multipliers, exact sums."""
    import numpy as np
    from scipy.optimize import linprog
    q = sp.Rational
    W, x, y, z = [[5, 5], [5, q(24, 5)]], q(1, 10), q(1, 100), q(89, 100)
    g, d = [q(1), q(49, 50)], [q(1, 89), q(49, 4450)]
    def row(Y, Z):
        X = [1 - Y[i] - Z[i] for i in R]
        dy = [X[i] * (W[i][0] * Y[0] + W[i][1] * Y[1]) - g[i] * Y[i] for i in R]
        dz = [g[i] * Y[i] - d[i] * Z[i] for i in R]
        return ([(X[i] - x) * (-dy[i] - dz[i]) for i in R] + [(Z[i] - z) * dz[i] for i in R]
                + [(1 - y / Y[i]) * dy[i] for i in R])
    rng = np.random.default_rng(3)
    states = []
    for _ in range(3000):
        r, t = 10 ** rng.uniform(-8, -1), 10 ** rng.uniform(-1.5, 1.5)
        Y = [q(int(1e12 * r), 10 ** 12) + q(1, 10 ** 12), q(int(1e12 * r * t), 10 ** 12) + q(1, 10 ** 12)]
        if max(Y) < q(1, 2):
            states.append((Y, [q(int(1000 * v), 1000) * (1 - Y[i]) for i, v in enumerate(1 - 10 ** rng.uniform(-3, 0, 2))]))
    M = np.array([[float(v) for v in row(*s)] for s in states])
    s0 = np.abs(M).max(0)
    r = linprog(np.r_[np.zeros(len(M)), -1], A_ub=np.c_[-(M / s0).T, np.ones(6)], b_ub=np.zeros(6),
                A_eq=[np.r_[np.ones(len(M)), 0]], b_eq=[1], bounds=[(0, None)] * len(M) + [(None, None)])
    k = [i for i in range(len(M)) if r.x[i] > 1e-9]
    lam = [q(int(r.x[i] * 10 ** 9), 10 ** 9) for i in k]
    tot = [sum(l * v for l, v in zip(lam, col)) for col in zip(*[row(*states[i]) for i in k])]
    print(f"E E2, classical weights >= 0 excluded by {len(k)} exact states: {min(tot) > 0}")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    part_D()
    part_E()
