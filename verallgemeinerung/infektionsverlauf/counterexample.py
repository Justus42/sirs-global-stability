"""Exact one-city counterexamples: SIRS with K infection stages, one immune stage.

Rational arithmetic only for the instability claim.  Two independent routes:
  (1) Hurwitz determinants of the characteristic polynomial (Faddeev-LeVerrier on the Jacobian),
  (2) Routh array of the polynomial obtained from the closed formula 1 - a(l) + f*S(l) = 0.
Then a floating point simulation (illustration only) and controls.
"""
from fractions import Fraction as F
import numpy as np
from scipy.integrate import solve_ivp


def equilibrium(beta, r, d):
    n = len(r)
    R0 = sum(b / q for b, q in zip(beta, r))
    x = 1 / R0
    J = (1 - x) / (sum(1 / q for q in r) + 1 / d)
    return x, [J / q for q in r], J / d, R0


def rhs(state, beta, r, d):
    *i, z = state
    x = 1 - sum(i) - z
    J = x * sum(b * q for b, q in zip(beta, i))
    out = [J - r[0] * i[0]] + [r[k - 1] * i[k - 1] - r[k] * i[k] for k in range(1, len(r))]
    return out + [r[-1] * i[-1] - d * z]


def jacobian(beta, r, d):
    n = len(r)
    x, i, z, _ = equilibrium(beta, r, d)
    f = sum(b * q for b, q in zip(beta, i))
    A = [[F(0)] * (n + 1) for _ in range(n + 1)]
    for c in range(n + 1):
        A[0][c] -= f
        if c < n:
            A[0][c] += x * beta[c]
    for k in range(n):
        A[k][k] -= r[k]
        A[k + 1][k] += r[k]
    A[n][n] -= d
    assert all(v == 0 for v in rhs(i + [z], beta, r, d))
    return A


def charpoly(A):
    """Faddeev-LeVerrier, highest coefficient first."""
    n = len(A)
    M = [[F(0)] * n for _ in range(n)]
    c = [F(1)]
    for k in range(1, n + 1):
        M = [[sum(A[i][l] * M[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        AM = [[sum(A[i][l] * M[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c.append(-sum(AM[i][i] for i in range(n)) / k)
    return c


def det(M):
    M = [row[:] for row in M]
    n, s = len(M), F(1)
    for i in range(n):
        p = next((q for q in range(i, n) if M[q][i] != 0), None)
        if p is None:
            return F(0)
        if p != i:
            M[i], M[p], s = M[p], M[i], -s
        s *= M[i][i]
        for q in range(i + 1, n):
            t = M[q][i] / M[i][i]
            M[q] = [a - t * b for a, b in zip(M[q], M[i])]
    return s


def hurwitz(c):
    n = len(c) - 1
    H = [[c[2 * j - i + 1] if 0 <= 2 * j - i + 1 <= n else F(0) for j in range(n)] for i in range(n)]
    return [det([row[:k] for row in H[:k]]) for k in range(1, n + 1)]


def pmul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, p in enumerate(a):
        for j, q in enumerate(b):
            out[i + j] += p * q
    return out


def padd(a, b):
    n = max(len(a), len(b))
    a, b = [F(0)] * (n - len(a)) + a, [F(0)] * (n - len(b)) + b
    return [p + q for p, q in zip(a, b)]


def poly_from_formula(beta, r, d):
    """prod(l+r)(l+d) * (1 - a(l) + f S(l)), a = x sum beta_k F_k, S = sum F_k + G,
    F_k = r_1..r_{k-1}/((l+r_1)..(l+r_k)), G = r_1..r_n/((l+r_1)..(l+r_n)(l+d))."""
    x, i, z, _ = equilibrium(beta, r, d)
    f = sum(b * q for b, q in zip(beta, i))
    fac = [[F(1), q] for q in r] + [[F(1), d]]
    full = [F(1)]
    for q in fac:
        full = pmul(full, q)
    total, pre = full, F(1)
    for k in range(len(r) + 1):
        tail = [F(1)]
        for q in fac[k + 1:]:
            tail = pmul(tail, q)
        w = (f - x * beta[k]) if k < len(r) else f
        total = padd(total, [pre * w * c for c in tail])
        if k < len(r):
            pre *= r[k]
    return total


def routh_sign_changes(c):
    rows = [c[0::2], c[1::2]]
    rows[1] += [F(0)] * (len(rows[0]) - len(rows[1]))
    for _ in range(len(c) - 2):
        a, b = rows[-2], rows[-1]
        assert b[0] != 0
        rows.append([(b[0] * a[j + 1] - a[0] * b[j + 1]) / b[0] for j in range(len(a) - 1)] + [F(0)])
    col = [row[0] for row in rows[: len(c)]]
    return sum(1 for p, q in zip(col, col[1:]) if p * q < 0)


def report(name, beta, r, d, tmax=None):
    beta, r, d = [F(b) for b in beta], [F(q) for q in r], F(d)
    x, i, z, R0 = equilibrium(beta, r, d)
    A = jacobian(beta, r, d)
    c = charpoly(A)
    c2 = poly_from_formula(beta, r, d)
    c2 = [q / c2[0] for q in c2]
    assert c == c2, "two routes disagree"
    H = hurwitz(c)
    k = routh_sign_changes(c2)
    ev = np.linalg.eigvals(np.array([[float(v) for v in row] for row in A]))
    print(f"\n{name}\n  beta={[str(b) for b in beta]} rates={[str(q) for q in r]} delta={d}  R0={R0} = {float(R0):.4f}")
    print(f"  equilibrium x={float(x):.4f} stages={[round(float(q), 5) for q in i]} z={float(z):.4f}")
    print(f"  char. polynomial (exact) {[str(q) for q in c]}")
    print(f"  Hurwitz determinants signs {['+' if h > 0 else '-' for h in H]}, eigenvalues in the right half plane (Routh, exact): {k}")
    print(f"  float check: eigenvalues {np.round(ev[np.argsort(-ev.real)], 5)}")
    if tmax:
        y0 = np.array([float(q) for q in i] + [float(z)]) * 0.98
        fb, fr, fd = [float(b) for b in beta], [float(q) for q in r], float(d)
        s = solve_ivp(lambda t, y: rhs(y, fb, fr, fd), (0, tmax), y0, method="LSODA", rtol=1e-10, atol=1e-13,
                      t_eval=np.linspace(0, tmax, 40001))
        x_t = 1 - s.y.sum(0)
        for a, b in ((0, .1), (.45, .55), (.8, .9), (.9, 1)):
            w = x_t[int(a * 40000): int(b * 40000) + 1]
            print(f"  simulation, x in [{w.min():.5f}, {w.max():.5f}] for t in {a * tmax:.0f}..{b * tmax:.0f}")
    return k


if __name__ == "__main__":
    ok = []
    ok.append(report("K = 3, only stage 1 infectious", [321, 0, 0], [300, 1, 1], 1, 3000) == 2)
    ok.append(report("K = 3, all stages infectious", [321, F(1, 50000), F(1, 50000)], [300, 1, 1], 1) == 2)
    ok.append(report("K = 4, only stage 1 infectious", [110, 0, 0, 0], [100, 1, 1, 1], 1, 1500) == 2)
    ok.append(report("K = 4, all stages infectious", [110, F(1, 5000), F(1, 5000), F(1, 5000)], [100, 1, 1, 1], 1) == 2)
    print("\nControls (must be stable: 0)")
    ok.append(report("K = 2, only stage 1 infectious", [321, 0], [300, 1], 1) == 0)
    ok.append(report("K = 4, constant infectivity", [F(3, 10)] * 4, [1, 1, 1, 1], 1) == 0)
    # all rates of the K=2 family on a rational grid
    bad = 0
    grid = [F(1, 50), F(1, 3), 1, 7, 200]
    for r2 in grid:
        for d in grid:
            for R in (F(11, 10), 2, 30):
                for q in (0, F(1, 2), 1):
                    b = [R * (1 - q), R * q * r2]
                    c = charpoly(jacobian([F(v) for v in b], [F(1), F(r2)], F(d)))
                    bad += any(h <= 0 for h in hurwitz(c))
    print("K = 2 grid, 225 cases, not stable:", bad)
    ok.append(bad == 0)
    print("\nALL AS EXPECTED" if all(ok) else "\nMISMATCH", ok)
