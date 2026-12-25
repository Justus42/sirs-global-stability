"""Checks for literatur/2026-12-25_chen-wu-volltext.md (Chen and Wu 2026, 10.1007/s00285-026-02397-z).

Exact fractions throughout, standard library only. Parts 1 to 3 use system (1.3) of the paper without
travel loss, except part 3a. Part 4 uses our example D, once as it is and once with births, deaths and
lifelong immunity instead of waning immunity.
"""
from fractions import Fraction as F

from exakt import charpoly, routh


def rhs(state, lam, b_i, b_j, k_i, k_j, m_s, m_i, m_j, loss=0):
    """System (1.3) with d = 1. Pairs b, k are (patch 1, patch 2), pairs m are (m12, m21).

    k = d + alpha + gamma; loss is the travel loss of infected hosts in both directions.
    """
    s1, i1, j1, s2, i2, j2 = state
    keep = 1 - loss
    return (
        lam[0] - s1 * (b_i[0] * i1 + b_j[0] * j1) - (1 + m_s[1]) * s1 + m_s[0] * s2,
        (b_i[0] * s1 - k_i[0] - m_i[1]) * i1 + m_i[0] * keep * i2,
        (b_j[0] * s1 - k_j[0] - m_j[1]) * j1 + m_j[0] * keep * j2,
        lam[1] - s2 * (b_i[1] * i2 + b_j[1] * j2) - (1 + m_s[0]) * s2 + m_s[1] * s1,
        (b_i[1] * s2 - k_i[1] - m_i[0]) * i2 + m_i[1] * keep * i1,
        (b_j[1] * s2 - k_j[1] - m_j[0]) * j2 + m_j[1] * keep * j1,
    )


def line_of_equilibria(name, point, *rates, **kw):
    """The right-hand side is quadratic in t, so three zeros in t prove that it vanishes for all t."""
    for t in (F(1, 20), F(1, 10), F(1, 5)):
        assert min(point(t)) > 0 and rhs(point(t), *rates, **kw) == (0,) * 6
    print(f"{name}: a line of equilibria, e.g. {[str(F(z)) for z in point(F(1, 10))]}")


def example_d(births):
    """Number of eigenvalues with positive real part at the coexistence equilibrium, exact."""
    w, m = [[3, 1, 1], [0, 2, 4], [3, 0, 1]], [[2, 6, 0], [0, 5, 2], [1, 0, 0]]
    x, delta = [F(1, 6), F(1, 6), F(1, 3)], F(1, 100)
    scale = F(1, 1200) if births else F(1, 1212)
    u, v = [scale * z for z in (4, 6, 6)], [scale * z for z in (6, 4, 2)]
    a = [[F(0)] * 9 for _ in range(9)]
    for i in range(3):
        fu, fv = sum(w[i][j] * u[j] for j in range(3)), sum(m[i][j] * v[j] for j in range(3))
        refill = delta * (1 - x[i]) if births else delta * (1 - x[i] - u[i] - v[i])
        assert refill == x[i] * (fu + fv) and x[i] * fu == u[i] and x[i] * fv == v[i]
        a[i][i] -= delta + fu + fv
        a[3 + i][i], a[6 + i][i] = fu, fv
        a[3 + i][3 + i] -= 1
        a[6 + i][6 + i] -= 1
        for j in range(3):
            a[i][3 + j] -= x[i] * w[i][j]
            a[i][6 + j] -= x[i] * m[i][j]
            a[3 + i][3 + j] += x[i] * w[i][j]
            a[6 + i][6 + j] += x[i] * m[i][j]
        if not births:
            a[i][3 + i] -= delta
            a[i][6 + i] -= delta
    return routh(charpoly(a))


if __name__ == "__main__":
    none, one = (0, 0), (1, 1)
    # 1. Theorem 1 and Corollary 2.1, (H1) with equality
    line_of_equilibria("1a. Theorem 1, case (1), Cor. 2.1", lambda t: (1, 1 - 2 * t, 2 * t, 1, 1 - 2 * t, t),
                       (3, 3), (2, 2), (2, 4), (2, 2), (2, 4), none, one, (1, F(1, 2)))
    line_of_equilibria("1b. Theorem 1, case (2)", lambda t: (F(2, 3), F(2, 3) - t, t) * 2,
                       (2, 2), (3, 3), (3, 3), (2, 2), (2, 2), none, one, (2, 2))
    # 2. Theorem 3: E1 need not exist
    rates = ((2, 2), (4, 4), (3, 3), (2, 2), (2, 2), (1, 6), none, none)
    assert rhs((F(3, 4), 0, 0, F(13, 4), 0, 0), *rates) == (0,) * 6
    print("2.  Theorem 3: R0^I =", [str(4 * s / 2) for s in (F(3, 4), F(13, 4))],
          " R0^J =", [str(3 * s / 2) for s in (F(3, 4), F(13, 4))])
    half = F(1, 2)  # S* = k / beta in both patches, then the S equations give I*
    print("    E1 would need I* =", [str(F(z)) for z in ((2 - 7 * half + half) / 2, (2 - 2 * half + 6 * half) / 2)])
    assert rhs((F(5, 14), 0, 0, half, F(11, 7), 0), *rates) == (0,) * 6
    # 3. Theorem 4
    line_of_equilibria("3a. Theorem 4, identical strains", lambda t: (F(7, 10), F(13, 21) - t, t) * 2,
                       (2, 2), (3, 3), (3, 3), (2, 2), (2, 2), none, one, one, loss=F(1, 10))
    line_of_equilibria("3b. Theorem 4, different strains", lambda t: (F(2, 3), F(2, 3) - 2 * t, t) * 2,
                       (2, 2), (3, 3), (6, 6), (2, 2), (4, 4), none, one, one)
    # 3c. Equal traits but m21^J = 2 m21^I: balance holds and the determinant is not zero
    assert rhs((1, 1, 1, 1, 1, 2), (5, 7), (2, 2), (2, 2), (2, 2), (2, 2), none, one, (1, 2)) == (0,) * 6
    balance_i, balance_j, det = F(1 * 1, 1 * 1), F(1 * 2, 2 * 1), 2 * 1 * 2 * 2 - 2 * 1 * 2 * 1
    assert balance_i == balance_j and det != 0
    print("3c. Theorem 4, equal beta ratios, different migration: balance holds, determinant", det)
    # 4. Example D
    print("4.  Example D, eigenvalues with positive real part: waning immunity", example_d(False),
          " births and lifelong immunity", example_d(True))
