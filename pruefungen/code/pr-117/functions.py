"""The functions V of SATZ.md (sections 4 and 5), typed in from the text.  Works with Fractions and with floats."""
from fractions import Fraction as F


def mat_inv(a, b, c, d):
    D = a * d - b * c
    return (d / D, -b / D, -c / D, a / D)


def case(al, ka, ga, de, nu, P, rootnu=None):
    """which function the text prescribes; returns (name, psi, S0', S1' builders as gradient functions)"""
    m, r, A, Si, B = al + ga, al + ka, nu + de, al + ka + ga, 1 - ka
    D1, D0, h, Z0, f = Si + de, m * (1 + de), A / (1 + de), (nu - 1) / (1 + de), Si - 1
    k, ell, th = nu - ka, 1 / (h * P), nu / A
    b1 = k - Z0 * D1; c1 = b1 * D1 + Z0 * D0; N = A * D1 - D0
    C = max(0, (1 + de) * c1 / N) if N > 0 else None
    # (z, y) from (xi, xi')
    a11, a12, a21, a22 = m * (nu - 1), k, -al * A, -al
    if a11 * a22 == a12 * a21:
        return None
    inv = mat_inv(a11, a12, a21, a22)
    # a form is (p, q, r): p xi'^2 + q xi xi' + r xi^2.
    Sab = lambda a, b: (-(b + a * D1) / 2, -a * D0, -b * D0 / 2)
    add = lambda *L: tuple(sum(c * S[i] for c, S in L) for i in range(3))

    def deriv(S):
        def d(zh, yh, dz, dy):
            x0, x1 = inv[0] * zh + inv[1] * yh, inv[2] * zh + inv[3] * yh
            e0, e1 = inv[0] * dz + inv[1] * dy, inv[2] * dz + inv[3] * dy
            return 2 * S[0] * x1 * e1 + S[1] * (x0 * e1 + x1 * e0) + 2 * S[2] * x0 * e0
        return d
    psiP = lambda g: (de * (g * g - 1) + 2 * (g - 1)) / (1 + de)
    sq = rootnu is not None                # form (delta/A) and condition (N) contain sqrt(nu)
    formN = add((de / ell, Sab(-Z0, b1)), (de / ell / (1 + de), (D1, 0, D1 * D0)), (de / ell * 2 * m * (1 - rootnu), (0, 1, 0))) if sq else None
    j = (C or 0) / (1 + de)
    beta = tuple(de / ell * t for t in Sab(-Z0 - j, b1 - j * A))
    if nu >= 1:
        q1 = k * (ka + de) + m * B
        L2 = max(k * k / q1, Z0)
        A0 = th * (1 + de); B0 = A0 * (1 - de * L2 / nu)
        assert 0 <= B0 <= 1 <= A0 <= min(nu, 1 + de)
        a, b = A0 / P, B0 / P
        # S' = -z(z - L2 x) - ...
        q0 = m * (nu - 1)
        Sd = tuple(de * de * t for t in (L2 * k / 2, L2 * q0, L2 * (k * D0 + D1 * q0) / 2 - k * q0))
    else:
        bt = de / A * max(1 - nu, (1 + de) * b1 * b1 / c1)
        d = max(0, bt - 1)
        T, G = r * (1 + de) / A, 1 + (r - nu) / ga
        assert d <= F(1, 2) and d <= F(5, 13) + F(35, 52) / T and T > G > 1
        a, b = 1 / P, -d / P
        S = Sab(-Z0, b1)
        Sd = (-de * (1 + d) * h * S[0] + de * de * Z0 * b1, -de * (1 + d) * h * S[1], -de * (1 + d) * h * S[2])
    if nu < 1:
        P1 = min(F(13, 10), 1 + F(7, 4) / T)
        if d == 0 or P >= P1:
            Lam = 1 / ((1 + a) * (1 + b)); name = 'I disc'
            psi = lambda g: max((g * g - 1) / (g * g), Lam * ((a + b) * (g * g - 1) - 2))
            S0 = S1 = deriv(tuple(Lam * t for t in Sd))
        else:
            name = 'I psi=0'; psi = lambda g: F(0); g1 = A + ga
            S0 = deriv(tuple(r / ell * t for t in ((g1 + D1) / 2, ga * A + D0, (D1 * ga * A + D0 * g1) / 2)))
            ys, tau, X, y1 = al / m, T / P, 1 + T - G, G - 1

            def S1(zh, yh, dz, dy):
                U, dU, v, dv = -r * (zh + yh), -r * (dz + dy), yh / ys, dy / ys
                return 2 * (U + y1 * v) * (dU + y1 * dv) / (2 * tau * A * X) + 2 * v * dv / (2 * tau * ga)
    elif nu <= 4 * Si:
        x0 = Si / de
        if P <= 4 * x0 * (1 + x0): return None
        if C <= F(185, 100):
            if not sq: return None
            name, psi, S0, S1 = 'II beta', psiP, deriv(formN), deriv(beta)
        else:
            Lam = 2 / ((1 + a) * (1 + b)); name = 'II disc'
            psi = lambda g: max((g * g - 1) / (g * g), Lam * ((a + b) * (g * g - 1) - 2))
            S0 = S1 = deriv(tuple(Lam * t for t in Sd))
    else:
        if not sq: return None
        Nok = nu * (f * f / (1 + de) - B) + ka * (Si + de) >= m * (1 - 2 * rootnu)
        if Nok:
            if P <= 4 * nu / de * (1 + nu / de): return None
            name, psi, S0, S1 = 'III beta', psiP, deriv(formN), deriv(beta)
        else:
            S0 = deriv(tuple(P / A0 * t for t in Sd))
            if P >= F(2, 5):
                name, psi, S1 = 'corner beta', psiP, deriv(beta)
            else:
                name, psi = 'corner small', lambda g: g * g - 1
                S1 = lambda zh, yh, dz, dy: de / (nu * ell) * zh * dz
    return name, psi, S0, S1, ell
