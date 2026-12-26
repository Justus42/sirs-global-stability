"""Tudor's three-group SIR model, eq. (2.4) with eps = 0, written from the paper.

States are divided by the endemic equilibrium E, so E = (1,1,1,1,1,1).
Everything here is an exact fraction.  x' = c + L x + sum_{(i,j)} q x_i x_j.
"""
from fractions import Fraction as F


def tudor(n):
    if n == 1:
        N, rho, mu = [F(1)] * 3, [F(3), F(3), F(0)], [F(0), F(0), F(3)]
        gam, th, phi = [F(100)] * 3, [F(0)] * 3, F(0)
        lam = [[F(0), F(0), F(1454419637, 320301)] for _ in range(3)]
        E = [F(3, 11), F(9, 121), F(27, 1331),
             F(24, 1133), F(8208, 1283689), F(2562408, 1454419637)]
    else:
        N, rho = [F(1), F(99, 100), F(49, 50)], [F(3), F(3), F(0)]
        mu = [F(1, 50), F(1, 33), F(297, 98)]
        gam, th, phi = [F(100)] * 3, [F(1, 100)] * 3, F(1, 100)
        l3 = [F(14189586940344286236839, 3093989620779464022),
              F(425672840682284290805, 93757261235741334),
              F(13904820544686476956291, 3093989620779464022)]
        lam = [[F(1), F(1), l] for l in l3]
        E = [F(14949, 55150), F(2989800, 40185599), F(4933170000, 241555635589),
             F(39864, 1893851), F(7502384868, 1172977449211),
             F(126285290644059756, 71191598914452320137)]
    # unscaled: c, L, quadratic terms (row, a, b, coefficient)
    c = [F(0)] * 6
    L = [[F(0)] * 6 for _ in range(6)]
    Q = []
    c[0] = (1 - phi) * (rho[0] + mu[0])
    for i in range(3):
        L[i][i] -= rho[i] + mu[i] + th[i]
        L[3 + i][3 + i] -= rho[i] + mu[i] + gam[i]
        if i:
            a = rho[i - 1] * N[i - 1] / N[i]
            assert a == rho[i] + mu[i]                       # (2.3b)
            L[i][i - 1] += a
            L[3 + i][3 + i - 1] += a
        for j in range(3):
            if lam[i][j]:
                k = lam[i][j] * N[j] / N[i]
                Q.append((i, i, 3 + j, -k))
                Q.append((3 + i, i, 3 + j, k))
    # scale x = E * y
    c = [c[i] / E[i] for i in range(6)]
    L = [[L[i][j] * E[j] / E[i] for j in range(6)] for i in range(6)]
    Q = [(r, a, b, k * E[a] * E[b] / E[r]) for r, a, b, k in Q]
    for r in range(6):                                       # E is an equilibrium
        assert c[r] + sum(L[r]) + sum(k for s, _, _, k in Q if s == r) == 0
    return c, L, Q, E
