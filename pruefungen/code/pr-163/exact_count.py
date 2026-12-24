"""Own exact check of Theorem 3 (no code taken from the artefact).
Model as ODE with SEPARATE stages after infection (10) and after vaccination (10): 22 states, exact rationals (FLINT).
Roots with Re > 0 are counted by Sturm's theorem (Cauchy index of Im/Re on the imaginary axis), not by a Routh array.
Second route: the function H itself, expanded as a polynomial.  Rational arithmetic only."""
from flint import fmpq, fmpq_mat, fmpq_poly
K, TAU = 10, 5
R0 = fmpq(2)

def ode_charpoly(p):
    n = 2 + 2 * K                                   # s, i, r1..r10, v1..v10
    s = 1 / R0; i = (1 - s - p * s * K * TAU) / (1 + K * TAU)
    d = fmpq(1, TAU); J = [[fmpq(0)] * n for _ in range(n)]
    def flow(a, b, partials):                       # flow a -> b with the given partial derivatives
        for c, v in partials.items():
            J[a][c] -= v; J[b][c] += v
    flow(0, 1, {0: R0 * i, 1: R0 * s})              # infection
    flow(1, 2, {1: fmpq(1)})                        # recovery
    flow(0, 2 + K, {0: p})                          # vaccination of susceptibles
    for base in (2, 2 + K):
        for j in range(K):
            flow(base + j, base + j + 1 if j < K - 1 else 0, {base + j: d})
    # equilibrium check
    x = [s, i] + [i * TAU] * K + [p * s * TAU] * K
    assert sum(x, fmpq(0)) == 1 and all(v >= 0 for v in x) and R0 * s == 1
    return i, fmpq_mat(J).charpoly()

def h_poly(p):
    """z (1+5z)^10 H(z) with H = z + p(1-u) + F(1 + (1-u)/z), u = (1+5z)^-10"""
    F = R0 * (1 - 1 / R0 - p / R0 * 50) / 51
    z = fmpq_poly([0, 1]); q = fmpq_poly([1, 5]) ** 10; o = fmpq_poly([1])
    return z * z * q + p * z * (q - o) + F * (z * q + q - o)

def sign_changes(v):
    v = [x for x in v if x != 0]
    return sum((a > 0) != (b > 0) for a, b in zip(v, v[1:]))

def rhp(f):
    """number of roots with Re > 0; asserts that none lies on the imaginary axis"""
    n = f.degree(); c = [f[k] for k in range(n + 1)]
    re = [fmpq(0)] * (n + 1); im = [fmpq(0)] * (n + 1)     # f(iw) = re(w) + i im(w)
    for k, a in enumerate(c):
        [re, im, re, im][k % 4][k] += a * [1, 1, -1, -1][k % 4]
    re, im = fmpq_poly(re), fmpq_poly(im)
    assert re.gcd(im).degree() == 0                        # excludes roots on the axis (and pairs z, -z)
    # arg f(iw) grows by pi (n - 2 N) over the real line; index via a Sturm chain
    a, b = (re, im) if re.degree() >= im.degree() else (im, re)
    ch = [a, b]
    while ch[-1].degree() > 0:
        r = -(ch[-2] % ch[-1])
        if r == 0: break
        ch.append(r)
    lead = lambda g, s: g[g.degree()] * (s ** g.degree())
    idx = sign_changes([lead(g, -1) for g in ch]) - sign_changes([lead(g, 1) for g in ch])   # Cauchy index of b/a
    # n even: a = re, index of im/re = -(change of arg)/pi ; n odd: a = im, index of re/im = +(change of arg)/pi
    turn = -idx if n % 2 == 0 else idx
    assert (n - turn) % 2 == 0
    return (n - turn) // 2

P = lambda *r: __import__("functools").reduce(lambda u, v: u * v, [fmpq_poly(list(x)) for x in r])
if __name__ == "__main__":
    # controls of the counter: known roots
    assert rhp(P((1, 1), (2, 1), (3, 1))) == 0 and rhp(P((-1, 1), (2, 1), (3, 1))) == 1
    assert rhp(P((1, -1, 1), (1, 1), (2, 1))) == 2 and rhp(P((1, -1, 1), (1, 1))) == 2 and rhp(P((-1, 1), (-2, 1), (5, 2, 1), (5, -4, 1))) == 4
    z = fmpq_poly([0, 1])
    for p in (fmpq(0), fmpq(1, 200), fmpq(9, 500)):
        i, c = ode_charpoly(p)
        h = h_poly(p)
        assert c[0] == 0 and h[0] == 0
        c1 = fmpq_poly([c[k] for k in range(1, c.degree() + 1)]); h1 = fmpq_poly([h[k] for k in range(1, h.degree() + 1)])
        # ODE polynomial = h1 (monic) times (z+1/5)^10 from the split into two chains
        assert c1 == h1 * (1 / h1[h1.degree()]) * fmpq_poly([fmpq(1, 5), 1]) ** 10
        roots = max((r for r, m in h1.complex_roots()), key=lambda r: float(r.real.mid()))
        print("p", p, "i*", i, "deg", h1.degree(), "| Re>0: H", rhp(h1), " ODE(21)", rhp(c1), "| leading root", roots.str(8))
