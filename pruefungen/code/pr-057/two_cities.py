"""Exact check of the counterexample in SATZ.md, section 6 (births b N, infection by numbers, two cities).  Standard library only (Fraction)."""
from fractions import Fraction as Q

b, mu, d, ga, de, s = Q(2), Q(1), Q(4), Q(1), Q(1), Q(3, 5)
x, y, z = Q(10), Q(4), Q(2)


def field(q, own):
    a, c = s * own, s * (1 - own)
    out = []
    for i in (0, 3):
        X, Y, Z = q[i:i + 3]
        f = a * q[i + 1] + c * q[4 - i]
        out += [b * (X + Y + Z) - mu * X + de * Z - X * f, X * f - (ga + d + mu) * Y, ga * Y - (de + mu) * Z]
    return out


def jacobian(q, own):
    """The field is quadratic, so central differences with step 1 are exact."""
    cols = []
    for j in range(6):
        up, dn = list(q), list(q)
        up[j] += 1
        dn[j] -= 1
        cols.append([(a - c) / 2 for a, c in zip(field(up, own), field(dn, own))])
    return [list(r) for r in zip(*cols)]


def charpoly(A):
    """Faddeev-LeVerrier, coefficients from the leading one down."""
    n, c = len(A), [Q(1)]
    M = [[Q(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        M = [[sum(A[i][l] * M[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        AM = [[sum(A[i][l] * M[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c.append(-sum(AM[i][i] for i in range(n)) / k)
    return c


mul = lambda a, c: [sum(a[i] * c[k - i] for i in range(len(a)) if 0 <= k - i < len(c)) for k in range(len(a) + len(c) - 1)]
val = lambda c, t: sum(a * t ** (len(c) - 1 - i) for i, a in enumerate(c))
hurwitz3 = lambda c: all(a > 0 for a in c) and c[1] * c[2] > c[0] * c[3]      # Routh-Hurwitz for a cubic

if __name__ == "__main__":
    q = [x, y, z] * 2
    sym = [Q(5), Q(17), Q(62), Q(60)]
    for own, anti in ((Q(0), [5, 77, 122, -60]), (Q(1, 4), [5, 62, 107, -30]), (Q(3, 4), [5, 32, 77, 30])):
        c = charpoly(jacobian(q, own))
        anti = [Q(a) for a in anti]
        assert field(q, own) == [0] * 6
        assert [25 * a for a in c] == mul(sym, anti)
        assert hurwitz3(sym)
        neg = val(anti, Q(0)) < 0
        lo, hi = Q(0), Q(1)
        if neg:
            assert val(anti, hi) > 0
            for _ in range(30):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if val(anti, mid) < 0 else (lo, mid)
        print(f"own share {own}: equilibrium exact, 6x6 characteristic polynomial = {[int(a) for a in sym]} * {[int(a) for a in anti]} / 25, "
              + (f"positive root in [{float(lo):.9f}, {float(hi):.9f}]" if neg else f"all roots have negative real part: {hurwitz3(anti)}"))
    # determinant of the antisymmetric block for kappa = 2 own - 1: affine in kappa, so two values fix it
    for kap in (Q(-1), Q(0), Q(1, 2), Q(1), Q(7, 3)):
        f = s * y
        M = [[b - mu - f, b - kap * x * s, b + de], [f, kap * x * s - (ga + d + mu), Q(0)], [Q(0), ga, -(de + mu)]]
        det = sum(sg * M[0][i] * M[1][j] * M[2][k] for (i, j, k), sg in
                  {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (2, 1, 0): -1, (1, 0, 2): -1, (0, 2, 1): -1}.items())
        assert det == -12 * kap
    print("antisymmetric determinant = -12 kappa at 5 values (it is affine in kappa)")
    # uniqueness: in each city b(1 + f/r + ga f/(r e)) = mu + f - de ga f/(r e) is linear in f
    r, e = ga + d + mu, de + mu
    f = (b - mu) / (1 - de * ga / (r * e) - b / r - b * ga / (r * e))
    print("force of infection at an infected equilibrium is forced to be", f, "-> y of the other city", f / s)
    assert f / s == y and r * y / f == x and ga * y / e == z
