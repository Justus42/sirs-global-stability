"""New example of Theorem 3 in head 216cd16: R0 = 3, 16 stages of mean 13/4, p = 0, 1/43, 1/28.  Exact rationals.
Route 1: Jacobian of the model with SEPARATE chains after infection and vaccination (34 states).  Route 2: the function H.
Counting by Sturm chains (rhp from exact_count.py).  Also the exact edges of the unstable range of p, to 1/43000."""
from flint import fmpq as Q, fmpq_mat, fmpq_poly
from exact_count import rhp
K, TAU, R0 = 16, Q(13, 4), Q(3)
T = K * TAU

def ode(p):
    n = 2 + 2 * K; s = 1 / R0; i = (1 - s - p * s * T) / (1 + T); d = 1 / TAU
    J = [[Q(0)] * n for _ in range(n)]
    def flow(a, b, c, v): J[a][c] -= v; J[b][c] += v
    flow(0, 1, 0, R0 * i); flow(0, 1, 1, R0 * s); flow(1, 2, 1, Q(1)); flow(0, 2 + K, 0, p)
    for base in (2, 2 + K):
        for j in range(K): flow(base + j, base + j + 1 if j < K - 1 else 0, base + j, d)
    x = [s, i] + [i * TAU] * K + [p * s * TAU] * K
    assert sum(x, Q(0)) == 1 and min(x) >= 0 and i > 0
    return i, fmpq_mat(J).charpoly()

def viaH(p):
    F = (R0 - 1 - p * T) / (1 + T); z = fmpq_poly([0, 1]); q = fmpq_poly([1, TAU]) ** K; o = fmpq_poly([1])
    return z * z * q + p * z * (q - o) + F * (z * q + q - o)

def cut(f): assert f[0] == 0; return fmpq_poly([f[k] for k in range(1, f.degree() + 1)])

if __name__ == "__main__":
    for p in (Q(0), Q(1, 43), Q(1, 28)):
        i, c = ode(p); c = cut(c); h = cut(viaH(p))
        assert c == h * (1 / h[h.degree()]) * fmpq_poly([1 / TAU, 1]) ** K
        lead = max((r for r, m in h.complex_roots()), key=lambda r: float(r.real.mid()))
        print("p", p, "i*", i, "degree", h.degree(), "| Re>0: H", rhp(h), " ODE(33)", rhp(c), "| leading root", lead.str(6))
    n = lambda k: rhp(cut(viaH(Q(k, 43000))))
    for a, b in ((0, 1000), (1500, 1000)):          # a stable, b unstable
        while abs(a - b) > 1:
            m = (a + b) // 2; a, b = (a, m) if n(m) else (m, b)
        print("edge of the unstable range between p =", a / 1000, "/43 and", b / 1000, "/43 (bisection, one sign change assumed)")
