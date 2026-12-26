"""Exact checks with rational arithmetic (python-flint), no floating point in the statements marked EXACT.
1. arXiv 2109.05605 (S. Elgart, "A perturbative approach to the analysis of many-compartment models ..."), model (2.1):
   compartments S_0..S_n, waning rate delta, birth = death rate mu, recovery rate r. The paper checks small n and
   conjectures that the endemic equilibrium is stable for every n. Case beta_i = 0 for i < n, no vaccination.
   The force F = beta_n I is chosen rational, then the equilibrium and the characteristic polynomial are rational.
2. Theorem E of SATZ.md: root of  Phi(z) = q z (1-w)(1+2w) + (1-q)(z-3+3w)(1+w),  w = exp(-z/3), near 3 ln 2 + 3 pi i."""
import numpy as np
from flint import fmpq, fmpq_mat, fmpq_poly, acb, arb, ctx


def case(n, delta, mu, r, F):
    """returns (char poly, R0, I) for beta = (0,..,0,b), b chosen such that b I = F at the equilibrium"""
    K = n + 1
    # unknown S_0..S_n, I: stationarity of S_0..S_{n-1}, dI/dt = 0 reads F S_n = (r + mu) I, sum = 1
    A = fmpq_mat(K + 1, K + 1); b = fmpq_mat(K + 1, 1)
    A[0, 0] = -delta - mu; A[0, K] = r
    for i in range(1, n):
        A[i, i - 1] = delta; A[i, i] = -delta - mu
    A[n, n] = F; A[n, K] = -(r + mu)
    for i in range(K + 1):
        A[K, i] = fmpq(1)
    b[K, 0] = fmpq(1)
    x = A.solve(b)
    S = [x[i, 0] for i in range(K)]; I = x[K, 0]; beta = F / I
    assert S[n] * beta == r + mu and all(s > 0 for s in S) and I > 0
    J = fmpq_mat(K + 1, K + 1)
    for i in range(n):
        J[i, i] = -delta - mu; J[i + 1, i] = delta
    J[0, K] = r
    J[n, n] = -F - mu; J[n, K] = -beta * S[n]
    J[K, n] = F
    # stationarity of S_n: mu + delta S_{n-1} - F S_n - mu S_n = 0
    assert mu + delta * S[n - 1] - F * S[n] - mu * S[n] == 0
    return J.charpoly(), beta / (r + mu), I


def part1():
    mu, r = fmpq(1, 75), fmpq(26)
    for n in range(2, 9):
        best = None
        for d in (fmpq(1, 4), fmpq(1, 2), fmpq(1), fmpq(2), fmpq(4), fmpq(8)):
            for k in range(-10, 7):
                F = fmpq(2) ** k if k >= 0 else fmpq(1, 2 ** (-k))
                try:
                    p, R0, I = case(n, d * n / 4, mu, r, F)
                except AssertionError:
                    continue
                if not (R0 > 1):
                    continue
                z = [complex(q) for q, _ in fmpq_poly(p).complex_roots()]
                m = max((q for q in z if abs(q.imag) > 1e-9), key=lambda q: q.real, default=None)
                if m is not None and (best is None or m.real > best[0].real):
                    best = m, d * n / 4, F, R0, I, p
        m, d, F, R0, I, p = best
        rts = [q for q, _ in p.complex_roots()]
        ex = [q for q in rts if q.real > 0]                 # certified: ball lies in Re > 0
        print("n=%d  largest oscillating mode %+.4f %+.4fi per year, delta=%s F=%s R0=%.3f infected %.3f %%; EXACT number of zeros in Re z > 0: %d; signs of the polynomial all positive: %s" % (
            n, m.real, abs(m.imag), d, F, float(R0.p) / float(R0.q), 100 * float(I.p) / float(I.q), len(ex), all(p[i] > 0 for i in range(p.degree() + 1))))


def part2():
    ctx.prec = 128

    def phi(z, q):
        w = (-z / 3).exp()
        return q * z * (1 - w) * (1 + 2 * w) + (1 - q) * (z - 3 + 3 * w) * (1 + w)

    def dphi(z, q):
        w = (-z / 3).exp(); d = -w / 3
        return (q * ((1 - w) * (1 + 2 * w) + z * (-d * (1 + 2 * w) + (1 - w) * 2 * d))
                + (1 - q) * ((1 + 3 * d) * (1 + w) + (z - 3 + 3 * w) * d))
    for num in (99, 90, 70, 50, 30, 20, 10, 5, 1):
        q = arb(num) / 100
        z = 2.0 * num / 100 + 9.3j
        for _ in range(60):                                # plain Newton for the centre
            zz = acb(z); s = complex(phi(zz, q)) / complex(dphi(zz, q))
            z -= s * min(1, .3 / max(abs(s), 1e-30))
        # interval Newton: N(X) = c - phi(c) / phi'(X) inside X proves a unique zero in X
        c = acb(z); X = acb(arb(z.real, 1e-6), arb(z.imag, 1e-6))
        N = c - phi(c, q) / dphi(X, q)
        print("q=%.2f  zero %.8f %+.8fi  EXACT (interval Newton contracts, Re > 0): %s" % (num / 100, z.real, z.imag, X.contains(N) and bool(N.real > 0)))


if __name__ == "__main__":
    print(__doc__)
    part1()
    part2()
