"""F of (2) in 60 digits, model in original rates, S' by a central difference along the flow (step 1e-25)."""
from mpmath import mp, mpf, exp, log, findroot
mp.dps = 80
H = lambda q: q - 1 - log(q)
def F(v):
    al, ga, dk, w, ex, lP, ls, le, lv = map(mpf, map(float, v)); al, ga = exp(al), exp(ga); ka = ga * (1 + exp(dk)); nu = ka / (1 + exp(w))
    de = max((ga - nu) * (al + ka - nu) / (ka - nu), mpf(0)) + exp(ex); r, m = al + ka, al + ga; g = r * ga / m
    al, ga, ka, nu, de, r, m = [q / g for q in (al, ga, ka, nu, de, r, m)]
    P = exp(lP); l = (1 + de) / ((nu + de) * P); De = ka - nu; n = nu * l; b = 1 + n; th = n / b; c0 = (ka - 1) / (De * l); zs = b / de
    E = lambda e: nu + de + (nu - 1) * e * de; G = lambda e: l * de * De * (m - e * de * De) / (m * b * E(e)); bf = lambda e: b * ((ka + de) / (de * De * l) + c0 * e)
    gg = lambda e: G(e) * (bf(e) if bf(e) >= 1 else (1 + th * bf(e)) / (1 + th))
    lo, hi = mpf(0), m / (de * De)
    for _ in range(260):
        mid = (lo + hi) / 2
        if gg(mid) > 1: lo = mid
        else: hi = mid
    eta = lo; be = bf(eta); q = max(1, be); d = 1 + be
    def S(x, a, y):
        z = zs + l + 1 - x - a - y; ze = z / zs; M = d - c0 * (y * m / al - 1 - eta * de * (z - zs))
        assert M > x / l > 0
        sK = H(ze) if ze >= 1 else mpf(3) / 2 * (ze * log(ze) - ze + 1) - ze * log(ze)**2 / 4
        return b * b / (de * De * l * q) * ((1 - th) * sK + th * H(ze)) + (1 + th * be) * de * De / (m * E(eta)) * d / c0 * H(M / d)
    x, a, y = l * exp(ls), exp(le) / r, al / m * exp(lv); z = zs + l + 1 - x - a - y
    if z <= 0: return None
    f = (1 - x * 1 + de * z - nu * x - 1 + 0 * x, x - r * a, al * a - ga * y)      # J := x (any J gives the same F)
    f = (de * z - nu * x - x, f[1], f[2]); h = mpf(10)**-28 / (1 + max(map(abs, f)))
    s = x / l; D = 1 - (de * z - nu * x)
    dS = (S(x + h * f[0], a + h * f[1], y + h * f[2]) - S(x - h * f[0], a - h * f[1], y - h * f[2])) / (2 * h)
    A = H(1 / s); B = (s - 1) / s * D; return (A + B - dS), abs(A) + abs(B) + abs(dS)
