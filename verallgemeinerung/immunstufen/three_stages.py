"""Three immunity stages, one city: exact instability of the endemic equilibrium (rational arithmetic only)."""
from fractions import Fraction as Q


def char_poly(A):
    """Coefficients 1, a1, ..., an of det(lambda I - A) by Faddeev-LeVerrier."""
    n = len(A)
    mul = lambda P, R: [[sum(P[i][k] * R[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    B, coeff = [[Q(int(i == j)) for j in range(n)] for i in range(n)], [Q(1)]
    for k in range(1, n + 1):
        AB = mul(A, B)
        a = -sum(AB[i][i] for i in range(n)) / k
        coeff.append(a)
        B = [[AB[i][j] + a * (i == j) for j in range(n)] for i in range(n)]
    return coeff


def analyse(beta, gamma, d1, d2, d3):
    beta, gamma, d1, d2, d3 = map(Q, (beta, gamma, d1, d2, d3))
    x = gamma / beta
    y = (1 - x) / (1 + gamma * (1 / d1 + 1 / d2 + 1 / d3))
    z = [gamma * y / d for d in (d1, d2, d3)]
    assert x + y + sum(z) == 1 and y > 0
    assert beta * x * y - gamma * y == 0 and gamma * y - d1 * z[0] == 0
    assert d1 * z[0] - d2 * z[1] == 0 and d2 * z[1] - d3 * z[2] == 0
    F = beta * y
    J = [[-F, -F, -F, -F], [gamma, -d1, 0, 0], [0, d1, -d2, 0], [0, 0, d2, -d3]]   # coordinates y, z1, z2, z3
    _, a1, a2, a3, a4 = char_poly([[Q(e) for e in row] for row in J])
    H2 = a1 * a2 - a3
    H3 = a3 * H2 - a1**2 * a4
    print(f"beta={beta} gamma={gamma} delta=({d1},{d2},{d3})  R0={beta / gamma}")
    print(f"  equilibrium x={x} y={y} z={', '.join(map(str, z))}")
    print(f"  characteristic polynomial: 1, {a1}, {a2}, {a3}, {a4}")
    print(f"  Routh column: 1, a1={a1}, H2/a1={H2 / a1}, H3/H2={H3 / H2}, a4={a4}   (H3={H3} = {float(H3):.4f})")
    column = [Q(1), a1, H2 / a1, H3 / H2, a4]
    changes = sum((p > 0) != (r > 0) for p, r in zip(column, column[1:]))
    print(f"  roots with positive real part (sign changes): {changes}")
    return changes


if __name__ == "__main__":
    assert analyse(152, 133, 1, 1, 1) == 2
    assert analyse(160, 140, 1, 1, 1) == 2
    assert analyse(1050, 1000, 1, 1, 1) == 2
    print("controls (stable):")
    assert analyse(114, 100, 1, 1, 1) == 0
    assert analyse(266, 133, 1, 1, 1) == 0
