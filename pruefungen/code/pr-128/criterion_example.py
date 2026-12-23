"""Example in pr-073.md, section 3.3, recomputed independently (numerical check, not a proof).

u' = G u - v, v' = G v + u, w' = -L w with G = (rho-1)(2-rho), rho = u^2+v^2, L = 200.
On the circle rho = 1, every row of B = P' P^-1 + P J2 P^-1 should have a negative mean, while the mean
of the largest row is positive. J2 is the second additive compound matrix in the basis uv, uw, vw.
"""
import math

L, N, H = 200.0, 200000, 1e-6


def frame(t):
    """P(t) = [p | q] + 1, period 2 pi, in four quarters."""
    t %= 2 * math.pi
    quarter = int(t // (math.pi / 2))
    f = 1 + 3 * math.sin(2 * t) ** 2
    p = {0: (f, 1.0), 2: (1.0, f)}.get(quarter, (1.0, 1.0))
    psi = [0, math.pi / 2 * math.cos(t) ** 2, math.pi / 2, math.pi / 2 * math.sin(t) ** 2][quarter]
    return [[p[0], -math.sin(psi), 0], [p[1], math.cos(psi), 0], [0, 0, 1]]


def mul(a, b):
    return [[sum(x * b[k][j] for k, x in enumerate(row)) for j in range(3)] for row in a]


means, largest, top = [0.0] * 3, 0.0, -math.inf
for n in range(N):
    t = (n + 0.5) * 2 * math.pi / N
    u, v = math.cos(t), math.sin(t)
    jac = [[2 * u * u, 2 * u * v - 1], [2 * u * v + 1, 2 * v * v]]  # G(1) = 0, G'(1) = 1
    j2 = [[jac[0][0] + jac[1][1], 0, 0], [0, jac[0][0] - L, jac[0][1]], [0, jac[1][0], jac[1][1] - L]]
    P, up, down = frame(t), frame(t + H), frame(t - H)
    det = P[0][0] * P[1][1] - P[0][1] * P[1][0]
    inverse = [[P[1][1] / det, -P[0][1] / det, 0], [-P[1][0] / det, P[0][0] / det, 0], [0, 0, 1]]
    left = [[(up[i][j] - down[i][j]) / (2 * H) + x for j, x in enumerate(r)] for i, r in enumerate(mul(P, j2))]
    B = mul(left, inverse)
    rows = [B[i][i] + sum(abs(B[i][j]) for j in range(3) if j != i) for i in range(3)]
    means = [m + r / N for m, r in zip(means, rows)]
    largest += max(rows) / N
    top = max(top, max(rows))
print("row means:", [round(m, 2) for m in means], " mean of the largest row:", round(largest, 2),
      " largest value of a row:", round(top, 2))
