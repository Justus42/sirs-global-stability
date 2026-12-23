"""Own check in exact rationals, starting from the model x' = AC-Ax-d(a+y)-J etc.; chain rule by hand, no computer algebra. Commit ab65384."""
from fractions import Fraction as F
import random
random.seed(11); r_ = lambda: F(random.randint(1, 60), random.randint(1, 30)); n1 = n2 = n3 = 0; ctrl = 0
while n1 < 3000:
    al, ga = r_(), r_(); r = (al + ga) / ga; ka = r - al; m = al + ga
    if ka <= ga: continue
    nu = ka * F(random.randint(0, 29), 30); de, l = r_(), r_(); De = ka - nu
    eq = n1 % 3 == 0                                   # equality case of (0)
    if eq:
        if nu >= ga: continue
        de = (ga - nu) * (r - nu) / De
    A = nu + de; as_, ys = 1 / r, al / m; assert as_ + ys == 1 and r * ga / m == 1 and as_ * al == ga * ys
    AC = 1 + de + A * l                                # from x' = 0 at (l, a*, y*), J* = 1
    x, a, y, J = r_(), r_(), r_(), r_()
    dx, da, dy = AC - A * x - de * (a + y) - J, J - r * a, al * a - ga * y
    z = AC / de - x - a - y; dz = -(dx + da + dy); assert dz == ka * a + ga * y + nu * x - de * z
    n = nu * l; b = 1 + n; zs = b / de; assert zs == AC / de - l - 1
    s, v = x / l, y / ys; Q = z - zs; D = n * (s - 1) - de * Q; assert dx + J == 1 - D
    lam = ka - 1; assert lam == (ka - ga) * ys and lam > 0 and ga < 1
    c0 = lam / (De * l); e1 = m / (de * De); eta = e1 if eq else e1 * F(random.randint(0, 29), 30)
    E = A + (nu - 1) * eta * de; assert De * (A + (nu - 1) * e1 * de) == de * De - (ga - nu) * (r - nu)
    be = b * ((ka + de) / (de * De * l) + c0 * eta); d = 1 + be; Z = v - 1 - eta * de * Q; M = d - c0 * Z; ze = z / zs; B = s - M + be * ze
    dze = dz / zs; dZ = dy / ys - eta * de * dz
    assert dze == -(de * De * l / b) * B
    assert (b * ze - n * s) / (De * l) - B == (ka * a + ga * y) / (De * l)
    if eq: assert E == 0 and dZ == -m * (1 - nu) / De * Z; n3 += 1
    elif E != 0:
        G = l * de * De * (m - eta * de * De) / (m * b * E)
        assert dZ == -(m * E / (de * De)) * (b * (G * B - ze + 1) - (nu - 1) * de / E * Z)
        ctrl += dZ == -(m * E / (de * De)) * (b * (G * B - ze + 1) + (nu - 1) * de / E * Z)
        th = n / b; g1 = (nu - 1) * de / (E * b * c0)
        assert th - (1 + th * be) * g1 == l * (nu + de) * De / (lam * b * E)
        if eta == 0: assert G * be == (ka + de) / (nu + de)
    n1 += 1
for _ in range(6000):                                   # split and Phi, everything free
    b, s, ze, M, th, g1 = r_(), r_(), r_(), r_(), F(random.randint(0, 29), 30), r_() - 1; q = max(F(1), b); d = 1 + b; B = s - M + b * ze; W = d / M - 1
    G = 1 / b if b >= 1 else (1 + th) / (1 + th * b)
    T = (1 + 1 / b) * s - M / b if b >= 1 else 2 * s - (1 - b) * ze - M
    assert (1 + th * b) * (G * B - (ze - 1) - g1 * (d - M)) == th * T + (1 - th) * (B / q - (ze - 1)) + (th - (1 + th * b) * g1) * (d - M)
    Ph = ze / s - ze + s - 1 + (1 - 1 / ze) / q * B + W * T
    if b >= 1: k = 1 / b; p = d * s / M; rh = M / (d * ze); assert Ph == 1 / (p * rh) + k * (d - p) * rh + (1 + k) * p - 3 - k
    else: p = s / M; rh = M / ze; assert Ph == (1 - p) * rh + (1 / p - 1 + b * b) / rh - 2 * d * (1 - p); assert 1 / p - 1 + b * b - d * d * (1 - p) == (1 - d * p) ** 2 / p
    yy, k = r_(), F(random.randint(0, 30), 30); assert 2 * yy + (1 + k) * (1 + k) / (yy * yy + k) - 3 - k == (yy - 1) ** 2 * (2 * yy + 1 - k) / (yy * yy + k)
    if s <= M: assert Ph >= 0; n2 += 1
print(f"model, (1),(3),(4), M>=s, rho: {n1} rational cities, {n3} of them with equality in (0); split of (7), Phi: 6000 cases, Phi>=0 exact in {n2} with s<=M; wrong sign accepted: {ctrl} (only nu=1 or Z=0)")
