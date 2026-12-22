"""Exact side: data of the coupled function, condition B, V' (fractions and sympy only).

Notation as in SATZ.md. A system is given by W and a rational equilibrium (x, y, z); the rates
gamma and delta then follow from the equilibrium equations.
"""
from fractions import Fraction as Q

R2 = range(2)


class Coupled:
    def __init__(self, W, x, y, z, mu):
        W = [[Q(v) for v in r] for r in W]
        x, y, z, mu = ([Q(v) for v in u] for u in (x, y, z, mu))
        assert all(x[i] + y[i] + z[i] == 1 and min(x[i], y[i], z[i]) > 0 for i in R2)
        self.W, self.x, self.y, self.z, self.mu = W, x, y, z, mu
        self.I = [sum(W[i][j] * y[j] for j in R2) for i in R2]
        self.gamma = [x[i] * self.I[i] / y[i] for i in R2]
        self.delta = [self.gamma[i] * y[i] / z[i] for i in R2]
        q = [x[1] * W[1][0] * y[0], x[0] * W[0][1] * y[1]]
        N = q[0] * y[0] + q[1] * y[1]
        self.p = [v / N for v in q]
        self.th = self.p[0] * y[0]
        self.w = [1 - self.th, -self.th]
        self.b = [[W[i][j] / self.p[j] for j in R2] for i in R2]
        self.m = [self.b[i][0] - self.b[i][1] for i in R2]
        self.lam = [1 - v for v in mu]
        self.P = [self.p[i] * x[i] for i in R2]
        self.k = [self.delta[i] * (self.gamma[i] + self.delta[i]) / self.gamma[i] for i in R2]
        self.A = [self.lam[i] / self.P[i] for i in R2]
        self.K = [self.A[i] * self.k[i] for i in R2]

    def vdot(self, y, z):
        """V' directly from the model equations and the definition of V."""
        x = [1 - y[i] - z[i] for i in R2]
        inf = [x[i] * sum(self.W[i][j] * y[j] for j in R2) for i in R2]
        dy = [inf[i] - self.gamma[i] * y[i] for i in R2]
        dz = [self.gamma[i] * y[i] - self.delta[i] * z[i] for i in R2]
        h = sum(self.p[i] * y[i] for i in R2)
        al = [self.lam[i] * self.p[i] / self.x[i] for i in R2]
        be = [al[i] * self.delta[i] / self.gamma[i] for i in R2]
        return (sum(al[i] * (x[i] - self.x[i]) * (-dy[i] - dz[i])
                    + be[i] * (z[i] - self.z[i]) * dz[i] for i in R2)
                + (1 - 1 / h) * sum(self.p[i] * dy[i] for i in R2))

    def minus_q(self, y, z):
        """-Q from the identity (1) of SATZ.md."""
        a = [self.p[i] * (1 - y[i] - z[i] - self.x[i]) for i in R2]
        c = [self.p[i] * (z[i] - self.z[i]) for i in R2]
        h = sum(self.p[i] * y[i] for i in R2)
        G, w = 1 - h, self.p[0] * y[0] / h - self.th
        inf = [sum(self.W[i][j] * y[j] for j in R2) for i in R2]
        return -sum(self.A[i] * inf[i] * a[i] ** 2 + self.K[i] * c[i] ** 2
                    + G * (self.mu[i] * self.I[i] + w * self.m[i]) * a[i]
                    + h * w * self.lam[i] * self.m[i] * a[i] for i in R2)

    def matrix(self, j, eta):
        """Symmetric matrix of the form F_j in (a1, a2, c1, c2)."""
        th, G = self.th, [Q(1)] * 4
        unit = [[Q(int(r == s)) for s in range(4)] for r in range(4)]
        v = [th - unit[0][s] - unit[2][s] for s in range(4)]
        M = [[Q(0)] * 4 for _ in range(4)]
        for i in R2:
            lin = [G[s] * (self.b[i][j] - self.lam[i] * self.I[i]) + v[s] * self.lam[i] * self.m[i]
                   for s in range(4)]
            M[i][i] += eta * self.A[i] * self.b[i][j]
            M[2 + i][2 + i] += self.K[i]
            for s in range(4):
                M[i][s] += lin[s] / 2
                M[s][i] += lin[s] / 2
        return M

    def low(self, j, k, eta):
        s, lam, I = eta / (1 - eta), self.lam, self.I
        a = [self.th - s * self.w[k], 1 - self.th + s * self.w[k]]
        L = [self.b[i][j] - lam[i] * I[i] + s * lam[i] * (self.b[i][k] - I[i]) for i in R2]
        c = max(Q(0), lam[1] * self.m[1] - lam[0] * self.m[0])
        return sum(L[i] * a[i] - L[i] ** 2 / (4 * self.K[i]) for i in R2) - c * (s * self.w[k]) ** 2

    def condition_B(self, eta):
        """Condition B: eight leading minors and four numbers must be positive."""
        eta = Q(eta)
        minors = [det([r[:n] for r in self.matrix(j, eta)[:n]]) for j in R2 for n in range(1, 5)]
        lows = [self.low(j, k, eta) for j in R2 for k in R2]
        ok = 0 < eta < 1 and min(self.lam) > 0 and min(self.p) > 0 and min(minors + lows) > 0
        return ok, minors, lows


def neighbourhood_B0(W, x, y, z):
    """Condition B0. Returns (holds, kappa)."""
    S = Coupled(W, x, y, z, (0, 0))
    M = max(abs(v) for v in S.m)
    kappa = min(min(S.I[i] / 2, S.k[i] / (4 * S.P[i])) for i in R2)
    ok = 18 * M < kappa and all(24 * M * S.P[i] < S.b[i][j] for i in R2 for j in R2)
    return ok, kappa


def det(M):
    M, d = [r[:] for r in M], Q(1)
    for i in range(len(M)):
        piv = next((r for r in range(i, len(M)) if M[r][i] != 0), None)
        if piv is None:
            return Q(0)
        if piv != i:
            M[i], M[piv], d = M[piv], M[i], -d
        d *= M[i][i]
        for r in range(i + 1, len(M)):
            f = M[r][i] / M[i][i]
            M[r] = [u - f * v for u, v in zip(M[r], M[i])]
    return d


# name: (W, x*, y*, z*, mu, eta)
h, f, t, u, v = Q(1, 2), Q(1, 4), Q(1, 10), Q(1, 100), Q(89, 100)
EXAMPLES = {
    "E1": ([[1, 2], [3, 1]], (h, h), (f, f), (f, f), (f, f), f),
    "E2": ([[5, 5], [5, Q(24, 5)]], (t, t), (u, u), (v, v), (Q(1, 50),) * 2, Q(1, 20)),
}
