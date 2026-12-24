"""Is (B_v) needed in Theorem 2?  Exact example (rationals): 4 equal cities in a directed ring, city k infected only by city k-1.
gamma = 1, natural protection exponential with mean T (convex, so (B) holds), vaccine protection M equal stages with mean Tv, rate p.
Mode mu (mu^4 = 1) of the ring:  (z + 1 - mu) V + lam D = 0,  lam = R0 i*.  mu = i gives a polynomial over Q(i); its roots with Re > 0
are counted exactly by a Sturm chain."""
from flint import fmpq, fmpq_poly
from exact_count import sign_changes
def mode_poly(M, Tv, T, p, lam, mu):
    """real and imaginary coefficient polynomials of (z+1-mu) V + lam D times z (1+z Tv/M)^M (1+Tz)"""
    z = fmpq_poly([0, 1]); o = fmpq_poly([1]); q = fmpq_poly([1, fmpq(Tv) / M]) ** M; e = fmpq_poly([1, T])
    V = z * q + p * (q - o); D = o * (1 + T) + z * T             # V z q ;  D (1+Tz) = 1+Tz+T
    a = V * e; b = lam * D * z * q
    return ((z + 1 - mu[0]) * a + b), (-mu[1] * a)
def rhp_complex(A, B):
    """f = A + iB (A, B rational): zero at z = 0 removed beforehand; count Re > 0"""
    n = max(A.degree(), B.degree()); re = [fmpq(0)] * (n + 1); im = [fmpq(0)] * (n + 1)
    for k in range(n + 1):
        c, d = [fmpq(1), fmpq(0)] if k % 4 == 0 else [fmpq(0), fmpq(1)] if k % 4 == 1 else [fmpq(-1), fmpq(0)] if k % 4 == 2 else [fmpq(0), fmpq(-1)]
        x, y = A[k], B[k]
        re[k] += x * c - y * d; im[k] += x * d + y * c
    re, im = fmpq_poly(re), fmpq_poly(im)
    assert re.gcd(im).degree() == 0
    a, b = (re, im) if re.degree() > im.degree() else (im, re)
    assert a.degree() > b.degree()
    ch = [a, b]
    while ch[-1].degree() > 0: ch.append(-(ch[-2] % ch[-1]))
    lead = lambda g, s: g[g.degree()] * s ** g.degree()
    idx = sign_changes([lead(g, -1) for g in ch]) - sign_changes([lead(g, 1) for g in ch])
    turn = -idx if a is re else idx
    assert (n - turn) % 2 == 0
    return (n - turn) // 2
def drop0(A, B):
    assert A[0] == 0 and B[0] == 0
    return fmpq_poly([A[k] for k in range(1, A.degree() + 1)]), fmpq_poly([B[k] for k in range(1, max(B.degree(), 0) + 1)] or [0])
def count(M, Tv, T, p, lam, mu): return rhp_complex(*drop0(*mode_poly(M, Tv, T, p, lam, mu)))
if __name__ == "__main__":
    Q = fmpq
    for M, Tv, T, p, lam in ((60, 120, Q(1, 5), Q(3, 4), Q(14)), (60, 80, Q(1, 2), Q(7), Q(64))):
        R0 = 1 + p * Tv + lam * (1 + T)
        print("stages", M, "Tv", Tv, "T", T, "p", p, "R0", R0, "i*", lam / R0, "| roots with Re > 0 for mu = 1, i, -1, -i:",
              [count(M, Tv, T, p, lam, mu) for mu in ((1, 0), (0, 1), (-1, 0), (0, -1))])
