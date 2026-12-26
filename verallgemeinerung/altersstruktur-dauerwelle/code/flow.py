"""Rigorous flow of Tudor's SIR model with n = 3 age groups. Ball arithmetic (Arb, python-flint).

State y = (S_1,S_2,S_3,I_1,I_2,I_3) divided by the endemic equilibrium, so the equilibrium is
(1,...,1). Every Arb operation returns a ball that contains the exact result; the truncation
error of the Taylor series is bounded by the next Taylor term on an a-priori enclosure
(Moore/Lohner). No floating point result is trusted anywhere; floats only choose step
sizes, centres and coordinate frames.

    S_i' = a_i + b_i S_{i-1} - c_i S_i - mix_i S_i
    I_i' = k_i mix_i S_i + g_i I_{i-1} - e_i I_i,      mix_i = sum_j m_ij I_j
"""
from fractions import Fraction as Q

from flint import arb, arb_mat, ctx

ctx.prec = 80
D = 6


def ball(q):
    """Exact rational -> ball."""
    q = Q(q)
    return arb(q.numerator) / arb(q.denominator)


def hull(lo, hi):
    return arb(lo).union(arb(hi))


def sym(r):
    """[-r, r] for an upper bound r (float or ball)."""
    r = arb(r).abs_upper()
    return (-r).union(r)


def inside(a, b):
    """Is ball a contained in the interior of ball b?"""
    return bool(a.lower() > b.lower()) and bool(a.upper() < b.upper())


class Model:
    """Example with parameters as Fractions; checks the equilibrium exactly."""

    def __init__(self, N, rho, mu, gam, lam, theta, phi, eq):
        n = 3
        out = [rho[i] + mu[i] for i in range(n)]
        g = [Q(0)] + [Q(rho[i - 1] * N[i - 1]) / N[i] for i in range(1, n)]
        assert rho[2] == 0 and all(g[i] == out[i] for i in range(1, n))       # (2.3b)
        S, I = eq[:3], eq[3:]
        w = [[lam[i][j] * N[j] / N[i] for j in range(n)] for i in range(n)]
        m = [[w[i][j] * I[j] for j in range(n)] for i in range(n)]
        a = [(1 - phi) * out[0] / S[0], Q(0), Q(0)]
        b = [Q(0)] + [g[i] * S[i - 1] / S[i] for i in range(1, n)]
        c = [out[i] + theta[i] for i in range(n)]
        k = [S[i] / I[i] for i in range(n)]
        gi = [Q(0)] + [g[i] * I[i - 1] / I[i] for i in range(1, n)]
        e = [out[i] + gam[i] for i in range(n)]
        self.eq, self.q = eq, (a, b, c, k, gi, e, m)
        one = [Q(1)] * 6
        assert all(v == 0 for v in self.rhs(one, exact=True))                 # equilibrium
        self.set_prec()

    def set_prec(self):
        a, b, c, k, gi, e, m = self.q
        f = lambda v: [ball(x) for x in v]
        self.a, self.b, self.c, self.k, self.g, self.e = map(f, (a, b, c, k, gi, e))
        self.m = [f(r) for r in m]
        # sparse contact rows: (column, coefficient)
        self.ms = [[(j, ball(r[j])) for j in range(3) if r[j] != 0] for r in m]

    def rhs(self, y, exact=False):
        a, b, c, k, g, e, m = self.q if exact else (self.a, self.b, self.c, self.k, self.g, self.e, self.m)
        dS, dI = [], []
        for i in range(3):
            mix = sum(m[i][j] * y[3 + j] for j in range(3))
            s = a[i] - (c[i] + mix) * y[i]
            t = k[i] * mix * y[i] - e[i] * y[3 + i]
            if i:
                s += b[i] * y[i - 1]
                t += g[i] * y[2 + i]
            dS.append(s)
            dI.append(t)
        return dS + dI

    def jac(self, y):
        z = arb(0)
        J = [[z] * 6 for _ in range(6)]
        for i in range(3):
            mix = sum(self.m[i][j] * y[3 + j] for j in range(3))
            J[i][i] = -self.c[i] - mix
            J[3 + i][i] = self.k[i] * mix
            for j in range(3):
                J[i][3 + j] = -self.m[i][j] * y[i]
                J[3 + i][3 + j] = self.k[i] * self.m[i][j] * y[i]
            J[3 + i][3 + i] = J[3 + i][3 + i] - self.e[i]
            if i:
                J[i][i - 1] = self.b[i]
                J[3 + i][2 + i] = self.g[i]
        return J

    # ---- Taylor coefficients -------------------------------------------------
    def taylor(self, y, K):
        """x[i][k], k = 0..K, and mix[i][k] for the solution through y."""
        x = [[v] for v in y]
        mix = [[] for _ in range(3)]
        dot = arb.dot if hasattr(arb, "dot") else None
        for k in range(K):
            r = arb(1) / (k + 1)
            new = [None] * 6
            for i in range(3):
                mx = arb(0)
                for j, w in self.ms[i]:
                    mx += w * x[3 + j][k]
                mix[i].append(mx)
                Si = x[i]
                p = arb(0)
                mi = mix[i]
                for l in range(k + 1):
                    p += mi[l] * Si[k - l]
                s = -p - self.c[i] * Si[k]
                t = self.k[i] * p - self.e[i] * x[3 + i][k]
                if i:
                    s += self.b[i] * x[i - 1][k]
                    t += self.g[i] * x[2 + i][k]
                elif k == 0:
                    s += self.a[0]
                new[i], new[3 + i] = s * r, t * r
            for i in range(6):
                x[i].append(new[i])
        return x, mix

    def taylor_var(self, x, mix, col, K):
        """Coefficients of one column of the variational equation V' = Df(x) V."""
        v = [[c] for c in col]
        dm = [[] for _ in range(3)]
        for k in range(K):
            r = arb(1) / (k + 1)
            new = [None] * 6
            for i in range(3):
                mx = arb(0)
                for j, w in self.ms[i]:
                    mx += w * v[3 + j][k]
                dm[i].append(mx)
                p = arb(0)
                mi, di, Si, Vi = mix[i], dm[i], x[i], v[i]
                for l in range(k + 1):
                    p += mi[l] * Vi[k - l] + di[l] * Si[k - l]
                s = -p - self.c[i] * Vi[k]
                t = self.k[i] * p - self.e[i] * v[3 + i][k]
                if i:
                    s += self.b[i] * v[i - 1][k]
                    t += self.g[i] * v[2 + i][k]
                new[i], new[3 + i] = s * r, t * r
            for i in range(6):
                v[i].append(new[i])
        return v

    # ---- enclosures over a whole time interval -------------------------------
    def apriori(self, y, T):
        """Box B with phi_t(x) in B for all x in y and all t in the ball T (0 in T)."""
        B = [v + T * d for v, d in zip(y, self.rhs(y))]
        for _ in range(60):
            infl = [v + sym(v.rad() * arb(0.1) + arb(2) ** (-ctx.prec)) for v in B]
            N = [v + T * d for v, d in zip(y, self.rhs(infl))]
            if all(inside(p, q) for p, q in zip(N, infl)):
                return N
            B = [p.union(q) for p, q in zip(N, infl)]
        raise ArithmeticError("no a-priori enclosure, step too large")

    def growth(self, B, T):
        """e with |entries of Dphi_t - Id| <= e for t in T along B (max-norm, Gronwall)."""
        J = self.jac(B)
        L = max((sum((abs(v) for v in row), arb(0)).abs_upper() for row in J), key=float)
        return ((L * T.abs_upper()).exp() - 1).abs_upper()

    def flow(self, y, h, K):
        """Enclosure of phi_h(y) for a ball h >= 0, and the enclosure over [0, h]."""
        B = self.apriori(y, hull(0, h.upper()))
        x, _ = self.taylor(y, K)
        rem, _ = self.taylor(B, K + 1)
        out = []
        for i in range(6):
            v = rem[i][K + 1]
            for k in range(K, -1, -1):
                v = v * h + x[i][k]
            out.append(v)
        return out, B

    def dflow(self, y, h, K, B=None):
        """Enclosure of Dphi_h over the box y."""
        if B is None:
            B = self.apriori(y, hull(0, h.upper()))
        e = self.growth(B, h)
        x, mx = self.taylor(y, K)
        bx, bm = self.taylor(B, K + 1)
        cols = []
        for j in range(6):
            col = [arb(int(i == j)) for i in range(6)]
            v = self.taylor_var(x, mx, col, K)
            r = self.taylor_var(bx, bm, [c + sym(e) for c in col], K + 1)
            c = []
            for i in range(6):
                s = r[i][K + 1]
                for k in range(K, -1, -1):
                    s = s * h + v[i][k]
                c.append(s)
            cols.append(c)
        return arb_mat([[cols[j][i] for j in range(6)] for i in range(6)])


def example1():
    lam3 = Q(1454419637, 320301)
    eq = [Q(3, 11), Q(9, 121), Q(27, 1331), Q(24, 1133), Q(8208, 1283689), Q(2562408, 1454419637)]
    z = Q(0)
    return Model([Q(1)] * 3, [Q(3), Q(3), z], [z, z, Q(3)], [Q(100)] * 3, [[z, z, lam3]] * 3, [z] * 3, z, eq)


def example2():
    lam = [[Q(1), Q(1), Q("14189586940344286236839/3093989620779464022")],
           [Q(1), Q(1), Q("425672840682284290805/93757261235741334")],
           [Q(1), Q(1), Q("13904820544686476956291/3093989620779464022")]]
    eq = [Q("14949/55150"), Q("2989800/40185599"), Q("4933170000/241555635589"),
          Q("39864/1893851"), Q("7502384868/1172977449211"), Q("126285290644059756/71191598914452320137")]
    return Model([Q(1), Q(99, 100), Q(49, 50)], [Q(3), Q(3), Q(0)], [Q(1, 50), Q(1, 33), Q(297, 98)], [Q(100)] * 3,
                 lam, [Q(1, 100)] * 3, Q(1, 100), eq)
