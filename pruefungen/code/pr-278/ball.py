"""Rigorous check, pure Python integers, no interval library and none of the PR's code.

Complex balls: midpoint (x + i y) / 2^P with integers x, y, radius r / 2^P (r integer, always rounded up).
Matrix exponential: scaling, Taylor polynomial with remainder bound, repeated squaring, all in balls.

Eigenvalue proof (Rouche + Cauchy), for the entire function F(z) = int H j - int H i:
  M  >= |F| on |z - z0| <= R   (one evaluation with z a ball of radius R)
  F' (z0) from a difference quotient with step t, error <= M t / (R^2 (1 - t/R))
  if |F(z0)| + M q^2/(1-q) < |F'(z0)| rho, q = rho/R, then F has exactly one zero in |z - z0| < rho.
H may be piecewise LINEAR in age (value at the start of the step and slope), the other rates are constant on steps.
"""
from fractions import Fraction as Fr
from math import isqrt
P = 900
ONE = 1 << P


class B:
    __slots__ = "x", "y", "r"
    def __init__(s, x, y=0, r=0): s.x, s.y, s.r = x, y, r
    def __add__(a, b): return B(a.x + b.x, a.y + b.y, a.r + b.r)
    def __sub__(a, b): return B(a.x - b.x, a.y - b.y, a.r + b.r)
    def __mul__(a, b):
        r = a.r * (abs(b.x) + abs(b.y) + b.r) + b.r * (abs(a.x) + abs(a.y))
        return B((a.x * b.x - a.y * b.y) >> P, (a.x * b.y + a.y * b.x) >> P, (r >> P) + 3)
    def up(s): return isqrt(s.x * s.x + s.y * s.y) + 1 + s.r            # upper bound of |.|, scaled
    def lo(s): return max(0, isqrt(s.x * s.x + s.y * s.y) - s.r)         # lower bound of |.|, scaled


def q(f):                                                               # exact rational -> ball
    f = Fr(f); n = f.numerator * ONE
    return B(n // f.denominator, 0, 1 if n % f.denominator else 0)


def scale(a, f):                                                        # ball times nonnegative/any rational
    return a * q(f)


ZERO = B(0)


def matmul(A, C):
    n, m = len(A), len(C[0]); out = []
    for row in A:
        nz = [(k, v) for k, v in enumerate(row) if v.x or v.y or v.r]; o = []
        for j in range(m):
            t = ZERO
            for k, v in nz:
                c = C[k][j]
                if c.x or c.y or c.r: t = t + v * c
            o.append(t)
        out.append(o)
    return out


def expm(M):
    n = len(M); norm = max(sum(e.up() for e in row) for row in M); k = 0
    while (norm >> k) * 4 > ONE: k += 1
    k += 1                                                              # now |M| / 2^k < 1/4 surely
    f = Fr(1, 1 << k); X = [[scale(e, f) for e in row] for row in M]
    I = [[B(ONE) if i == j else ZERO for j in range(n)] for i in range(n)]
    N, E, T = 130, I, I
    for m in range(1, N + 1):
        T = [[scale(e, Fr(1, m)) for e in row] for row in matmul(T, X)]
        E = [[a + b for a, b in zip(r1, r2)] for r1, r2 in zip(E, T)]
    fact = 1
    for m in range(2, N + 2): fact *= m
    rem = int(Fr(ONE) * 2 / (4 ** (N + 1) * fact)) + 1
    E = [[B(e.x, e.y, e.r + rem) for e in row] for row in E]
    for _ in range(k): E = matmul(E, E)
    return E


def evaluate(z, ex, usual=True):
    """(int H i, int H j) as balls. State: s, i, 1, p, j, K_i, L_i, K_j, L_j with K = int, L = int K on the step."""
    y = [[B(ONE)], [ZERO], [B(ONE)], [ZERO], [ZERO]]; Ii = Ij = ZERO
    w, J = ex["w"], ex["J"]
    for D, b, g, (h0, h1) in zip(ex["d"], ex["b"], ex["g"], ex["H"]):
        l = J * b; M = [[ZERO] * 9 for _ in range(9)]
        M[0][0], M[0][2] = q(-l - w), q(w)
        M[1][0], M[1][1] = q(l), q(-g)
        M[3][0], M[3][3] = q(l), q(-l - w) - z
        M[4][0], M[4][3], M[4][4] = q(l), q(-l), q(-g) - z
        if usual: M[0][1], M[3][4] = q(-w), q(w)
        M[5][1] = M[6][5] = M[7][4] = M[8][7] = q(1)
        E = expm([[scale(e, D) for e in row] for row in M])
        v = matmul(E, y[:5] + [[ZERO]] * 4)
        sl = Fr(h1 - h0) / D                                            # H = h0 + sl (a - a_k)
        Ii = Ii + v[5][0] * q(h1) - v[6][0] * q(sl)                     # int (a-a_k) i = D K - L
        Ij = Ij + v[7][0] * q(h1) - v[8][0] * q(sl)
        y = v[:5]
    return Ii, Ij


def r0(ex):
    """R0 / (value at J*) = int H i0 / int H i, i0' = J b - g i0, exact closed forms avoided: same exponential."""
    y = [[ZERO], [B(ONE)]]; I0 = ZERO
    for D, b, g, (h0, h1) in zip(ex["d"], ex["b"], ex["g"], ex["H"]):
        M = [[ZERO] * 4 for _ in range(4)]
        M[0][0], M[0][1], M[2][0], M[3][2] = q(-g), q(ex["J"] * b), q(1), q(1)
        v = matmul(expm([[scale(e, D) for e in row] for row in M]), y + [[ZERO]] * 2)
        I0 = I0 + v[2][0] * q(h1) - v[3][0] * q(Fr(h1 - h0) / D); y = v[:2]
    return I0


def fl(n): return n / ONE if abs(n) < (1 << (P + 60)) else float(Fr(n, ONE))


def certify(name, ex, z, usual=True):
    ex = {k: ([Fr(x) if not isinstance(x, tuple) else tuple(map(Fr, x)) for x in v] if isinstance(v, list) else Fr(v)) for k, v in ex.items()}
    F = lambda u: (lambda t: t[1] - t[0])(evaluate(u, ex, usual))
    def fz(u): return complex(fl(u.x), fl(u.y))
    z0 = B(int(z.real * 2 ** 60) << (P - 60), int(z.imag * 2 ** 60) << (P - 60))
    h = P - 440                                                         # derivative step 2^-440
    def deriv(u, Fu):
        d = F(B(u.x + (1 << h), u.y)) - Fu
        return B(d.x << 440, d.y << 440, d.r << 440)
    f0 = F(z0); D = deriv(z0, f0)
    for _ in range(9):                                                  # Newton on midpoints, no rigour needed
        den = D.x * D.x + D.y * D.y
        z0 = B(z0.x - ((f0.x * D.x + f0.y * D.y) << P) // den, z0.y - ((f0.y * D.x - f0.x * D.y) << P) // den)
        f0 = F(z0)
        if f0.up() < 1 << (P - 420): break
        D = deriv(z0, f0)
    D = deriv(z0, f0)
    R, t, rho = Fr(1, 1 << 170), Fr(1, 1 << 440), Fr(1, 1 << 400)
    M = Fr(F(B(z0.x, z0.y, int(R * ONE))).up(), ONE)
    derr = M * t / (R * R * (1 - t / R)); qq = rho / R
    lhs = Fr(f0.up(), ONE) + M * qq * qq / (1 - qq); rhs = (Fr(D.lo(), ONE) - derr) * rho
    ok = lhs < rhs
    Ii, _ = evaluate(ZERO, ex, usual); I0 = r0(ex)
    rlo, rhi = Fr(I0.x - I0.r, Ii.x + Ii.r), Fr(I0.x + I0.r, Ii.x - Ii.r)
    c = Fr(ex["J"]) * ONE / Ii.x
    print(f"{name} ({'usual SIRS' if usual else 'variant K'}): exactly one eigenvalue within 2^-400 of {fl(z0.x):.12f} + {fl(z0.y):.12f}i : {ok};"
          f"  Re > 0: {Fr(z0.x, ONE) - rho > 0};  R0 in [{float(rlo):.10f}, {float(rhi):.10f}], R0 > 1: {rlo > 1};  scale c = {float(c):.10f}", flush=True)
    return ex, Fr(ex["J"]) * ONE / (Ii.x - Ii.r)


def unique(ex, c):
    """Upper bound for J max b at ANY steady state of the usual SIRS (r <= 1 gives int_0^a g i <= 1 + w a) against
    (sqrt g - sqrt w)^2 of the lemma in altersstruktur-realismus/BERICHT.md section 3.  g constant, H <= H_last after step n-1."""
    g, w, d = ex["g"][0], ex["w"], ex["d"]; top = max(max(h) for h in ex["H"]); last = max(ex["H"][-1])
    Jm = c / g * (last * (1 + w * sum(d)) + (top - last) * (1 + w * sum(d[:-1])))
    L = Jm * max(ex["b"])                                               # L <= (sqrt g - sqrt w)^2  <=>  2 sqrt(gw) <= g + w - L
    print(f"    any steady state: J max b <= {float(L):.5f};  lemma applies: {g >= w and g + w - L > 0 and 4 * g * w <= (g + w - L) ** 2}", flush=True)
