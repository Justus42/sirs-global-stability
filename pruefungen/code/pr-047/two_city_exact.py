"""Two cities, three equal stages: each closed city stable, the coupled pair unstable.  Rational arithmetic only.

W = (w1 w1; w2 w2), gamma = 200, delta = 1.  w1 = 104, w2 is chosen near 118 so that the equilibrium is rational.
'Closed city' keeps its total contacts at home: beta_i = 2 w_i.
"""
from fractions import Fraction as Q

from three_stages_exact import city, det_char, right_roots


def char_poly(A):
    """Hessenberg-free: Faddeev-LeVerrier, returned lowest degree first."""
    n = len(A)
    M, c = [[Q(0)] * n for _ in range(n)], [Q(1)]
    for k in range(1, n + 1):
        M = [[sum(A[i][l] * M[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        c.append(-sum(A[i][l] * M[l][i] for i in range(n) for l in range(n)) / k)
    return c[::-1]


def pair(w, gamma, y, d):
    """Checks the equilibrium in the differential equations and returns the exact characteristic polynomial."""
    m = len(d)
    k = 1 + gamma * sum(1 / e for e in d)
    f = [wi * sum(y) for wi in w]
    x = [1 - k * yi for yi in y]
    assert all(xi > 0 and yi > 0 and xi * fi == gamma * yi for xi, yi, fi in zip(x, y, f))
    N = 2 * (m + 1)
    J = [[Q(0)] * N for _ in range(N)]
    for i in range(2):
        r = i * (m + 1)
        for j in range(2):
            J[r][j * (m + 1)] += x[i] * w[i]
        J[r][r] -= gamma
        for a in range(m + 1):
            J[r][r + a] -= f[i]
        for a in range(m):
            J[r + 1 + a][r + a] += gamma if a == 0 else d[a - 1]
            J[r + 1 + a][r + 1 + a] -= d[a]
    return char_poly(J)


if __name__ == "__main__":
    A = [[Q(2), Q(-1), Q(3)], [Q(5), Q(1, 2), Q(0)], [Q(-4), Q(7), Q(1)]]
    assert char_poly(A) == det_char(A)
    gamma, w1 = Q(200), Q(104)
    for d in ([Q(1)] * 3, [Q(2, 3)] * 2):
        k = 1 + gamma * sum(1 / e for e in d)
        # Y = y1 + y2 near the equilibrium of w2 = 118, by bisection of the exact balance
        lo, hi = Q(1, 10**9), Q(1)
        for _ in range(60):
            mid = (lo + hi) / 2
            if 104 / (gamma + k * 104 * mid) + 118 / (gamma + k * 118 * mid) > 1:
                lo = mid
            else:
                hi = mid
        Y = lo.limit_denominator(20000)
        y1 = w1 * Y / (gamma + k * w1 * Y)
        y2 = Y - y1
        w2 = gamma * y2 / (1 - k * y2) / Y
        p = pair([w1, w2], gamma, [y1, y2], d)
        print(f"{len(d)} stages: gamma=200, delta={d[0]}, w1=104, w2={w2} = {float(w2):.6f}, y1+y2={Y}")
        print("  eigenvalues with positive real part, exact: pair", right_roots(p),
              "| closed cities", right_roots(city(2 * w1, gamma, d)[1]), right_roots(city(2 * w2, gamma, d)[1]),
              "| R0 closed %.4f %.4f, R0 pair %.4f, R0 with own contacts only %.4f %.4f"
              % tuple(float(a / gamma) for a in (2 * w1, 2 * w2, w1 + w2, w1, w2)))
    p = city(200 * Q(111, 100), 200, (1, 1, 1))[1]
    print("one closed city with R0 = 1.11 (the pair's R0):", right_roots(p))
