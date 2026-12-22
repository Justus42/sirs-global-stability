"""Check 2 (standard library only, no shared formulas with check 1).
Right hand side coded straight from equation (2) of the paper with e_ij; Jacobian by exact dual numbers;
characteristic polynomial by Faddeev-LeVerrier; Routh table; equilibria counted by sign changes and degree."""
from fractions import Fraction as F
from examples import EXAMPLES


class Dual:
    def __init__(self, v, e=0):
        self.v, self.e = F(v), F(e)

    def __add__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.v + o.v, self.e + o.e)
    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.v, -self.e)

    def __sub__(self, o):
        return self + (-o if isinstance(o, Dual) else Dual(-F(o)))

    def __mul__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.v * o.v, self.v * o.e + self.e * o.v)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.v / o.v, (self.e * o.v - self.v * o.e) / o.v ** 2)


def rhs(p, u, delta):
    n = len(p["A"])
    S, I, R = u[:n], u[n:2 * n], u[2 * n:]
    N = [S[i] + I[i] + R[i] for i in range(n)]
    den = sum(((1 - delta[k]) * p["b"][k] * N[k] for k in range(n)), Dual(0))
    out = [None] * (3 * n)
    for i in range(n):
        force = Dual(0)
        for j in range(n):
            e = (1 - delta[i]) * (1 - delta[j]) * p["b"][j] * N[j] / den + (delta[i] if i == j else 0)
            force = force + e * I[j] / N[j]
        new = p["b"][i] * p["tau"][i] * S[i] * force
        out[i] = Dual(p["A"][i]) - new - p["d"][i] * S[i] + p["xi"][i] * R[i]
        out[n + i] = new - (p["g"][i] + p["d"][i] + p["al"][i]) * I[i]
        out[2 * n + i] = p["g"][i] * I[i] - (p["d"][i] + p["xi"][i]) * R[i]
    return out


def solve_group(p, i, phi):
    """Linear equations of one group for a given force b*tau*phi, by elimination: R from I, S from N-balance."""
    lam = p["b"][i] * p["tau"][i] * phi
    k = F(p["g"][i]) / (p["d"][i] + p["xi"][i])
    out = F(p["g"][i] + p["d"][i] + p["al"][i])
    # A = d S + (d+al) I + d R ,  lam S = out I
    I = F(p["A"][i]) / (p["d"][i] * out / lam + p["d"][i] + p["al"][i] + p["d"][i] * k)
    return out * I / lam, I, k * I


def balance(p, phi):
    n = len(p["A"])
    z = [solve_group(p, i, phi) for i in range(n)]
    return sum(p["b"][i] * z[i][1] for i in range(n)) - phi * sum(p["b"][i] * sum(z[i]) for i in range(n))


def charpoly(M):
    n = len(M)
    c, B = [F(1)], [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        B = [[sum(M[i][l] * B[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        c.append(-sum(M[i][l] * B[l][i] for i in range(n) for l in range(n)) / k)
    return c


def routh(c):
    rows = [c[0::2], c[1::2]]
    w = len(rows[0])
    rows = [r + [F(0)] * (w - len(r)) for r in rows]
    for _ in range(len(c) - 2):
        a, b = rows[-2], rows[-1]
        assert b[0] != 0
        rows.append([(b[0] * a[j + 1] - a[0] * b[j + 1]) / b[0] for j in range(w - 1)] + [F(0)])
    col = [r[0] for r in rows]
    assert all(col)
    return sum(1 for u, v in zip(col, col[1:]) if u * v < 0)


for name, p in EXAMPLES.items():
    n = len(p["A"])
    zero = [F(0)] * n
    # sign changes of the balance function between and outside the listed values, 0 < phi < 1
    pts = [F(1, 10 ** 9)] + [(u + v) / 2 for u, v in zip(p["phi"], p["phi"][1:])] + [F(1)]
    signs = [1 if balance(p, z) > 0 else -1 for z in pts]
    print(f"[{name}] balance(phi) zero at {[str(z) for z in p['phi']]}: {all(balance(p, z) == 0 for z in p['phi'])},"
          f" signs around them {signs}")
    for phi in p["phi"]:
        z = [solve_group(p, i, phi) for i in range(n)]
        u = [z[i][k] for k in range(3) for i in range(n)]
        assert all(v > 0 for v in u) and all(v.v == 0 for v in rhs(p, [Dual(v) for v in u], zero))
        J = [[None] * (3 * n) for _ in range(3 * n)]
        for k in range(3 * n):
            col = rhs(p, [Dual(v, int(l == k)) for l, v in enumerate(u)], zero)
            for l in range(3 * n):
                J[l][k] = col[l].e
        c = charpoly(J)
        print(f"   phi = {phi}: residual 0, unstable eigenvalues {routh(c)}, characteristic polynomial {[str(v) for v in c][:4]} ...")
