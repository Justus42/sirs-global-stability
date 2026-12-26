"""Independent check of the four-group examples for Tudor (1985), system (2.4).

Written from Tudor's paper and the parameter table alone. Standard library only for
everything that is rigorous: own interval arithmetic on integers scaled by 2**-P.
NumPy supplies starting points and approximate inverses, whose accuracy is not trusted.

Existence and local uniqueness: Krawczyk test in the 8 variables (S, I).
Stability: interval characteristic polynomial (Faddeev-LeVerrier) and Routh table.
"""
from fractions import Fraction as Fr
import numpy as np

P = 400
ONE = 1 << P


class Iv:
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        assert a <= b
        self.a, self.b = a, b

    @staticmethod
    def of(q):
        if isinstance(q, Iv):
            return q
        q = Fr(q)
        n = q.numerator << P
        return Iv(n // q.denominator, -((-n) // q.denominator))

    def __add__(self, o):
        o = Iv.of(o)
        return Iv(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.b, -self.a)

    def __sub__(self, o):
        return self + (-Iv.of(o))

    def __rsub__(self, o):
        return Iv.of(o) - self

    def __mul__(self, o):
        o = Iv.of(o)
        c = (self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b)
        return Iv(min(c) >> P, -((-max(c)) >> P))

    __rmul__ = __mul__

    def inv(self):
        assert self.a > 0 or self.b < 0, "division by an interval containing zero"
        sq = ONE * ONE
        return Iv(sq // self.b, -((-sq) // self.a))

    def __truediv__(self, o):
        return self * Iv.of(o).inv()

    def sign(self):
        return 1 if self.a > 0 else -1 if self.b < 0 else 0

    def mid(self):
        return Fr(self.a + self.b, 2 * ONE)

    def inside(self, o):
        return o.a < self.a and self.b < o.b


def parameters(k):
    F = Fr
    if k in (1, 2):
        N = [F(15), F(10), F(35), F(15)]
    else:
        N = [F(30), F(1), F(42), F(2)]
    mu, theta, phi = [F(0)] * 3, [F(0)] * 4, F(0)
    lam = [[F(0)] * 4 for _ in range(4)]
    if k == 1:
        lam[0][3], lam[1][1], lam[2][1], lam[3][3] = F(104), F(52), F(130), F(156)
    if k == 2:
        mu, theta, phi = [F(1, 1000), F(1, 1000), F(1, 200)], [F(1, 1000)] * 4, F(1, 100)
        lam = [[F(1, 2)] * 4 for _ in range(4)]
        lam[0][3], lam[1][1], lam[2][1], lam[3][3] = F(200), F(52), F(200), F(200)
    if k == 3:
        m = [[F(1, 100)] * 4 for _ in range(4)]
        for i, j, v in ((0, 3, 9), (1, 2, 5), (1, 1, 55), (3, 3, 50)):
            m[i][j] = m[j][i] = F(v)
        lam = [[m[i][j] * N[i] for j in range(4)] for i in range(4)]
        assert all(lam[i][j] * N[j] == lam[j][i] * N[i] for i in range(4) for j in range(4))
    # demography: births = 1 per unit time, (2.3a) and (2.3b)
    births, rho, d = F(1), [], [F(1) / N[0]]
    for i in range(3):
        rho.append(d[i] - mu[i])
        d.append(rho[i] * N[i] / N[i + 1])
    rho.append(F(0))
    mu = mu + [d[3]]
    gamma, eps = [F(26)] * 4, [F(0)] * 4
    p = dict(N=N, mu=mu, rho=rho, theta=theta, phi=phi, gamma=gamma, eps=eps, lam=lam, births=births)
    # Tudor's assumptions
    assert births / N[0] == rho[0] + mu[0]
    for i in range(1, 4):
        assert rho[i - 1] * N[i - 1] / N[i] == rho[i] + mu[i]
    assert all(r > 0 for r in rho[:3]) and rho[3] == 0 and all(m >= 0 for m in mu)
    assert all(g > t >= 0 for g, t in zip(gamma, theta)) and all(e == 0 for e in eps)
    assert 0 <= phi < 1 and all(x >= 0 for r in lam for x in r)
    return p


def field(p, S, I):
    """Right-hand side of (2.4), all terms as printed, epsilon included."""
    N, n = p["N"], 4
    out = []
    for i in range(n):
        force = sum((p["lam"][i][j] * N[j] / N[i]) * I[j] for j in range(n))
        inS = (1 - p["phi"]) * p["births"] / N[0] if i == 0 else (p["rho"][i - 1] * N[i - 1] / N[i]) * S[i - 1]
        out.append(inS - force * S[i] - (p["rho"][i] + p["mu"][i] + p["theta"][i] + p["eps"][i]) * S[i]
                   - p["eps"][i] * I[i] + p["eps"][i])
    for i in range(n):
        force = sum((p["lam"][i][j] * N[j] / N[i]) * I[j] for j in range(n))
        inI = 0 if i == 0 else (p["rho"][i - 1] * N[i - 1] / N[i]) * I[i - 1]
        out.append(force * S[i] + inI - (p["rho"][i] + p["mu"][i] + p["gamma"][i]) * I[i])
    return out


def jacobian(p, S, I, zero):
    N, n = p["N"], 4
    J = [[zero for _ in range(8)] for _ in range(8)]
    for i in range(n):
        c = [p["lam"][i][j] * N[j] / N[i] for j in range(n)]
        force = sum(c[j] * I[j] for j in range(n))
        J[i][i] = J[i][i] - force - (p["rho"][i] + p["mu"][i] + p["theta"][i])
        J[n + i][i] = J[n + i][i] + force
        for j in range(n):
            J[i][n + j] = J[i][n + j] - c[j] * S[i]
            J[n + i][n + j] = J[n + i][n + j] + c[j] * S[i]
        J[n + i][n + i] = J[n + i][n + i] - (p["rho"][i] + p["mu"][i] + p["gamma"][i])
        if i:
            r = p["rho"][i - 1] * N[i - 1] / N[i]
            J[i][i - 1] = J[i][i - 1] + r
            J[n + i][n + i - 1] = J[n + i][n + i - 1] + r
    return J


def charpoly(A, zero, one):
    """Coefficients 1, c1, ..., cn of det(xI - A)."""
    n = len(A)
    M = [[zero] * n for _ in range(n)]
    c = [one]
    for k in range(1, n + 1):
        AM = [[sum((A[i][l] * M[l][j] for l in range(n)), zero) for j in range(n)] for i in range(n)]
        M = [[AM[i][j] + (c[-1] if i == j else zero) for j in range(n)] for i in range(n)]
        tr = sum((A[i][l] * M[l][i] for i in range(n) for l in range(n)), zero)
        c.append(tr * Fr(-1, k))
    return c


def routh(c, sign, zero):
    """Number of roots with positive real part. All first-column signs must be definite,
    which also excludes roots on the imaginary axis."""
    r0, r1 = list(c[0::2]), list(c[1::2])
    col = [r0[0]]
    for _ in range(len(c) - 1):
        assert sign(r1[0]) != 0
        col.append(r1[0])
        ext = r1 + [zero] * (len(r0) - len(r1))
        q = r0[0] / r1[0]
        r0, r1 = r1, [r0[j + 1] - q * ext[j + 1] for j in range(len(r0) - 1)]
        if not r1:
            break
    s = [sign(x) for x in col]
    assert len(col) == len(c) and 0 not in s, s
    return sum(1 for a, b in zip(s, s[1:]) if a != b)


def float_equilibria(p, seed, starts=3000):
    rng = np.random.default_rng(seed)
    f = {k: (np.array(v, dtype=float) if isinstance(v, list) else float(v)) for k, v in p.items()}
    found = []
    for _ in range(starts):
        I = np.exp(rng.uniform(np.log(1e-7), np.log(3e-2), 4))
        S = rng.uniform(0, 1, 4)
        z = np.r_[S, I]
        for _ in range(60):
            S, I = z[:4], z[4:]
            J = np.array(jacobian(f, S, I, 0.0), dtype=float)
            F = np.array(field(f, S, I), dtype=float)
            try:
                step = np.linalg.solve(J, F)
            except np.linalg.LinAlgError:
                break
            z = z - step
            if not np.all(np.isfinite(z)) or np.abs(z).max() > 1e3:
                break
            if np.abs(step).max() < 1e-14:
                if z.min() > 1e-9 and all(np.abs(z - w).max() > 1e-9 for w in found):
                    found.append(z)
                break
    return sorted(found, key=lambda z: z[4])


def krawczyk(p, z0, radius=Fr(1, 10**20)):
    m = [Fr(float(v)) for v in z0]
    Y = np.linalg.inv(np.array([[float(x) for x in r] for r in jacobian(p, m[:4], m[4:], Fr(0))]))
    Y = [[Fr(float(v)) for v in r] for r in Y]
    for _ in range(14):
        F = field(p, m[:4], m[4:])
        m = [m[i] - sum(Y[i][j] * F[j] for j in range(8)) for i in range(8)]
        m = [Fr(round(v * ONE), ONE) for v in m]

    X = [Iv.of(v) + Iv(int(-radius * ONE), int(radius * ONE)) for v in m]
    F = field(p, [Iv.of(v) for v in m[:4]], [Iv.of(v) for v in m[4:]])
    J = jacobian(p, X[:4], X[4:], Iv.of(0))
    ok, K = True, []
    for i in range(8):
        s = Iv.of(m[i]) - sum((Y[i][j] * F[j] for j in range(8)), Iv.of(0))
        for j in range(8):
            e = Iv.of(int(i == j)) - sum((Y[i][l] * J[l][j] for l in range(8)), Iv.of(0))
            s = s + e * (X[j] - m[j])
        K.append(s)
        ok = ok and s.inside(X[i])
    return ok, X, K


if __name__ == "__main__":
    fsign = lambda x: (x > 0) - (x < 0)
    for k in (1, 2, 3):
        p = parameters(k)
        N = p["N"]
        print(f"=== example {k}: assumptions hold exactly; mu4 = {p['mu'][3]}, rho = {[str(r) for r in p['rho']]}")
        Sst = []
        for i in range(4):
            d = p["rho"][i] + p["mu"][i]
            Sst.append(d * ((1 - p["phi"]) if i == 0 else Sst[-1]) / (d + p["theta"][i]))
        assert all(v == 0 for v in field(p, Sst, [Fr(0)] * 4))
        J0 = jacobian(p, Sst, [Fr(0)] * 4, Fr(0))
        A = [r[4:] for r in J0[4:]]
        c = charpoly(A, Fr(0), Fr(1))
        # exact lower bound for S(A): largest real root found by exact sign change of charpoly
        val = lambda x: sum(ci * x ** (4 - i) for i, ci in enumerate(c))
        lo = Fr(int(max(np.linalg.eigvals(np.array(A, dtype=float)).real)) - 1)
        hi = lo + 3
        print("    S(A) > ", lo, ": sign change of charpoly on (lo, lo+3):", val(lo) * val(hi) < 0,
              "; roots with Re > 0 (exact Routh):", routh(c, fsign, Fr(0)))
        eq = float_equilibria(p, 7 + k)
        print("    float Newton finds", len(eq), "interior equilibria")
        boxes = []
        for z in eq:
            ok, X, K = krawczyk(p, z)
            assert ok
            boxes.append(X)
            # positivity, S+I<1
            assert all(v.a > 0 for v in K) and all((K[i] + K[i + 4]).b < ONE for i in range(4))
            J = jacobian(p, K[:4], K[4:], Iv.of(0))
            un = routh(charpoly(J, Iv.of(0), Iv.of(1)), Iv.sign, Iv.of(0))
            w = float(max(Fr(v.b - v.a, ONE) for v in K))
            ev = max(np.linalg.eigvals(np.array([[float(x.mid()) for x in r] for r in J])).real)
            print("    I% =", " ".join(f"{100*float(v.mid()):.5f}" for v in K[4:]),
                  f"| width < {w:.1e} | roots Re>0: {un} | float max Re {ev:+.6f}")
        for a in range(len(boxes)):
            for b in range(a):
                assert any(x.b < y.a or y.b < x.a for x, y in zip(boxes[a], boxes[b]))
        print("    boxes pairwise disjoint; all S, I > 0 and S + I < 1")
        # negative control: shift the box away from the root
        z = eq[0].copy()
        X = krawczyk(p, z)[1]
        bad = [Iv(v.a + ONE // 10**15, v.b + ONE // 10**15) for v in X]
        Fm = field(p, bad[:4], bad[4:])
        print("    control: shifted box, some component of F excludes 0:", any(f.sign() for f in Fm))
