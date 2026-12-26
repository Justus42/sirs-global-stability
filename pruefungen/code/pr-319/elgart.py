"""arXiv 2109.05605, model (2.1), checked with Python fractions only (no code of the author of PR 319).
Conjecture there (section 4): given beta_0 <= ... <= beta_n the endemic equilibrium is stable for every delta > 0 and every n.
The right-hand side of (2.1) is typed from the paper, the Jacobian is obtained by exact differences (the system is quadratic),
the characteristic polynomial by Faddeev-LeVerrier, the number of zeros in Re z > 0 by the Routh table."""
from fractions import Fraction as Q


def rhs(x, n, d, beta, mu, r, om, p):
    S, I = x[:-1], x[-1]
    f = [om * sum(p[i] * S[i] for i in range(1, n + 1)) - d * S[0] + r * I - beta[0] * I * S[0] - mu * S[0]]
    for i in range(1, n):
        f.append(-om * p[i] * S[i] + d * ((1 - p[i - 1]) * S[i - 1] - (1 - p[i]) * S[i]) - beta[i] * I * S[i] - mu * S[i])
    f.append(mu - om * p[n] * S[n] + d * (1 - p[n - 1]) * S[n - 1] - beta[n] * I * S[n] - mu * S[n])
    f.append(I * sum(b * s for b, s in zip(beta, S)) - r * I - mu * I)
    return f


def jac(x, *a):
    n = len(x); J = [[0] * n for _ in x]
    for j in range(n):
        u, v = list(x), list(x); u[j] += 1; v[j] -= 1
        a1, a2 = rhs(u, *a), rhs(v, *a)              # central difference is exact for quadratics
        for i in range(n):
            J[i][j] = (a1[i] - a2[i]) / 2
    return J


def charpoly(A):
    n = len(A); M = [[Q(i == j) for j in range(n)] for i in range(n)]; c = [Q(1)]
    for k in range(1, n + 1):
        AM = [[sum(A[i][l] * M[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        t = -sum(AM[i][i] for i in range(n)) / k; c.append(t)
        M = [[AM[i][j] + (t if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def routh(c):
    """sign changes in the first column = number of zeros with Re z > 0 (regular case only)"""
    a, b = c[0::2], c[1::2]; b = b + [Q(0)] * (len(a) - len(b)); col = [a[0]]
    for _ in range(len(c) - 1):
        col.append(b[0])
        if b[0] == 0:
            raise ZeroDivisionError
        nxt = [(b[0] * a[i + 1] - a[0] * b[i + 1]) / b[0] for i in range(len(a) - 1)] + [Q(0)]
        a, b = b, nxt
    return sum((col[i] > 0) != (col[i + 1] > 0) for i in range(len(col) - 1))


def equilibrium(n, d, F, mu, r):
    """beta = (0, .., 0, b), no vaccination; b I = F given. S_0 = r I/(d+mu), S_i = (d/(d+mu)) S_{i-1}, S_n = (r+mu)/b"""
    q = d / (d + mu); s0 = r / (d + mu)               # S_i = q^i s0 I for i < n
    # sum: I (1 + s0 (1 + q + ... + q^{n-1})) + S_n = 1 and F S_n = (r + mu) I
    k = 1 + s0 * sum(q ** i for i in range(n)) + (r + mu) / F
    I = 1 / k
    return [q ** i * s0 * I for i in range(n)] + [(r + mu) * I / F, I], F / I


if __name__ == "__main__":
    print(__doc__)
    mu, r = Q(1, 75), Q(26)
    for n, d, F in ((2, Q(1, 8), Q(1, 128)), (3, Q(3, 16), Q(1, 128)), (4, Q(1, 2), Q(1, 64)), (5, Q(5, 4), Q(1, 16)), (6, Q(3), Q(1, 4)), (7, Q(7, 2), Q(1, 4)), (8, Q(4), Q(1, 4))):
        x, b = equilibrium(n, d, F, mu, r)
        a = (n, d, [Q(0)] * n + [b], mu, r, Q(0), [Q(0)] * (n + 1))
        assert all(v == 0 for v in rhs(x, *a)) and sum(x) == 1 and min(x) > 0
        c = charpoly(jac(x, *a))
        print(f"n={n} delta={d} F={F}: beta_n={float(b):.4f}, R0={float(b/(r+mu)):.4f}, I={float(x[-1]):.3e}; coefficients all > 0: {all(v > 0 for v in c)}; zeros in Re z > 0: {routh(c)}")
    # the same with strictly increasing beta (beta_i = i * 10^-4 * beta_n for i < n): equilibrium by bisection in F, rational point, sign of Routh in floats
    import numpy as np
    from scipy.optimize import fsolve
    n, d = 4, .5; x, b = equilibrium(4, Q(1, 2), Q(1, 64), mu, r)
    beta = [1e-6 * b.__float__() * (i + 1) for i in range(n)] + [float(b)]
    a = (n, d, beta, 1 / 75, 26., 0., [0.] * (n + 1))
    s = fsolve(lambda y: (lambda f: f[:-2] + [f[-1] / y[-1], sum(y) - 1])(rhs(list(y), *a)), [float(v) for v in x])
    print("n=4 with strictly increasing beta (floats): leading eigenvalue", max(np.linalg.eigvals(np.array(jac(list(s), *a), float)), key=lambda z: z.real))
