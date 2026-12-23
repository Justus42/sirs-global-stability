"""Exact checks with fractions: identities of the proof at random rational points, translation of the rates, examples,
quadratic part of F at the equilibrium.  Derived from the model, not from the author's symbolic.py."""
import random
from fractions import Fraction as Fr

rnd = random.Random(153)
cnt = {}


def rat(k=30):
    return Fr(rnd.randint(1, k), rnd.randint(1, k))


def note(name, good, want=True):
    a, b = cnt.get(name, (0, 0))
    cnt[name] = (a + 1, b + (bool(good) == want))


def city(al, ka, ga, de, nu, P):
    G = (al + ka) * ga / (al + ga)
    al, ka, ga, de, nu = (q / G for q in (al, ka, ga, de, nu))
    X = 1                                       # susceptibles without infection, fixes mass; rescaled below
    A = nu + de
    xs = Fr(X) / (1 + P)
    M = A * (X - xs) / (1 + de)                 # equilibrium from x' = 0 with a + y = J
    return al, ka, ga, de, nu, A, xs / M, Fr(X) / M


def one():
    al, ga, de, P = rat(), rat(), rat(), rat()
    ka = ga * rnd.choice([0, 1, Fr(rnd.randint(0, 20), 20)])
    nu = rnd.choice([Fr(0), rat(), rat() / 50, (al + ka) * ga / (al + ga)])
    al, ka, ga, de, nu, A, l, X = city(al, ka, ga, de, nu, P)
    r, R, H = al + ka, 1 + P, A / (1 + de)
    a0, y0 = ga / (al + ga), al / (al + ga)
    n, b = nu * l, 1 + nu * l
    note("a*+y*=1, J*=r a*=1, l=1/(HP), X=R l", a0 + y0 == 1 and r * a0 == 1 and l == 1 / (H * P) and X == R * l)
    note("a* <= theta, kappa <= 1 <= gamma", a0 <= min(1, ga / r) and ka <= 1 <= ga)
    zs = A / de * X - l - 1
    note("delta z* = b", de * zs == b)
    # arbitrary state, equations of the model
    x, a, y, J = l * rat(), rat(), rat(), rat()
    z = A / de * X - x - a - y
    dx, da, dy = A * (X - x) - de * (a + y) - J, J - r * a, al * a - ga * y
    dz = -dx - da - dy
    note("z' = kappa a + gamma y + nu x - delta z", dz == ka * a + ga * y + nu * x - de * z)
    s = x / l
    u, Q, N = s - 1, z - zs, a + y
    D = n * u - de * Q
    e, v = a / a0, y / y0
    note("x' + J = 1 - D, N = 1 - l u - Q", dx + J == 1 - D and N == 1 - l * u - Q)
    note("z' in the second form", dz == -(1 - nu) * l * u - (1 + de) * Q + (ga - 1) * y0 * (v - e))
    # section 6 and 7 as polynomial identities: q arbitrary, z = zeta z*, any c
    q = Fr(rnd.randint(1, 99), 100)
    Z = 1 - q
    Q = -q * zs
    u = P * Fr(rnd.randint(-99, 99), 100)
    if u <= -1:
        u = -Fr(rnd.randint(1, 99), 100)
    s, w = 1 + u, -u
    N, D = 1 - l * u - Q, n * u - de * Q
    g1 = q / Z
    note("(4)", 1 / s - 1 + u / s * D - g1 * (1 - D) == Z / s - 1 + n * (q + u) ** 2 / (Z * s))
    note("c=1: M1, M2", Z * (1 + g1 * N) == 1 + q * (N - 1) and 1 + u * D - s * g1 * (1 - D) == Z + n * (u + q) ** 2 / Z)
    c = b / (l * R)
    k = (1 + P / (1 + de)) / R
    g0, K, be = (1 - nu) * k, c / de + 1 / R, c * q / Z
    note("1-c = (1-nu)k, K = (1+nu/delta)k", 1 - c == g0 and K == (1 + nu / de) * k)
    eta = w - q
    note("(6) without logarithms", (w / s - be) * (1 - D) == Z / s - 1 + g0 * q + n * eta * (w / s - c * q / Z)
         and Z * (1 + be * N) == 1 - g0 * q + b * K * q * q + b * q * eta / R)
    ep = q - w
    M1, M2 = Z * (1 + be * N), 1 + u * D - s * be * (1 - D)
    note("(ii) M1, M2", M1 == 1 - g0 * q + b * q * (K * q - ep / R)
         and M2 == Z * (1 + g0 * q) + g0 * (1 - n) * q * ep + n * ep ** 2 * (1 + c * q / Z))
    note("(ii b) bracket", g0 - 1 / R + n * P / R == ((1 - nu) * P / (1 + de) - nu + nu * (1 + de) / (nu + de)) / R)
    Xx = g0 * q * (1 - w)
    d = q - w * (1 / q - 1 + q) - (2 * q - w) * g0 * (1 - w)
    note("(ii a) q d", q * d == (q - w) * (1 - Xx) - q * (Z * (1 - w) + Xx))
    # section 8
    Q = Fr(rnd.randint(1, 99), 100)
    D = n * u - de * Q
    rho = de ** 2 * P / ((1 + de) * R)
    K1 = 1 - s * (1 - nu) * de / (R * A)
    note("(8)", u / s * D + rho * Q * ((1 - nu) * l * u + (1 + de) * Q) == n * u * u / s - de * u * Q * K1 / s + de ** 2 * P / R * Q * Q)
    note("K1(s=1) = bP/R, K1(s=R) >= 0", 1 - (1 - nu) * de / (R * A) == b * P / R and 1 - (1 - nu) * de / A >= 0)
    if nu > 0:
        t = 1 / (n * R)
        note("t(1+delta), t l", t * (1 + de) == (1 + de / nu) * P / R and t * l == 1 / (nu * R))
    note("CONTROL (4) with n(q-u)^2", u == 0 or n == 0 or 1 / s - 1 + u / s * (n * u + b * q) - g1 * (1 - n * u - b * q) == Z / s - 1 + n * (q - u) ** 2 / (Z * s), u == 0 or n == 0)


for _ in range(20000):
    one()

# translation of (d) from the rates with births kept apart to the units of the proof, with many zeros and equalities
bad = edge = zero = 0
for _ in range(200000):
    al, de = rat(12), rat(12)
    ga, mu, nu = (rnd.choice([Fr(0), rat(12)]) for _ in range(3))
    if ga + mu == 0:
        continue
    ka = rnd.choice([Fr(0), ga, rat(12)])
    G = (ga + mu) * (al + ka + mu) / (al + ga + mu)
    if rnd.random() < .3 and ka < ga:
        de = G * min(al + ka + mu, ga + mu) / (ga - ka)          # exactly on the boundary
        edge += 1
    if rnd.random() < .1 and G >= mu:
        nu = G - mu
    raw = ka <= ga and de * (ga - ka) <= G * min(al + ka + mu, ga + mu) and (nu + mu <= G or de <= G)
    k1, g1, n1, d1, a1 = (ka + mu) / G, (ga + mu) / G, (nu + mu) / G, de / G, al / G
    unit = k1 <= g1 and d1 * (g1 - 1) <= min(1, g1 / (a1 + k1)) and (n1 <= 1 or d1 <= 1)
    allnu = ka <= ga and de <= G and de * (ga - ka) <= G * (al + ka + mu)
    bad += raw != unit or (allnu and not raw)
    zero += 0 in (ga, mu, nu, ka)
print(f"(d) in raw rates = (d) in units, and the shortcut for every nu implies (d): mismatches {bad} of 200000 ({edge} on the boundary, {zero} with a zero rate)")

# the examples
for lat, inf in ((5, 7), (5, 1)):
    al, ga = Fr(1, lat), Fr(1, inf)
    G = al * ga / (al + ga)
    need = max(1 / G, ga / (G * al), ga / (G * min(al, ga)) if G else 0)
    print(f"example latency {lat} d, infectious {inf} d: 1/Gamma = {1 / G} d, (d) for every nu iff immunity lasts >= {need} d")
al, ga, de, nu = Fr(1, 5), Fr(1, 7), Fr(1, 365), Fr(1, 730)
print("  immunity 365 d: row (b) of [N] at nu = 1/730:", de <= 2 * nu and 50 * de <= al + ga and de <= al + ga,
      "; at nu = 1/731:", de <= Fr(2, 731), "; (d):", de * ga <= al * ga / (al + ga) * min(al, ga) and de <= al * ga / (al + ga))

# quadratic part of F at the equilibrium: positive definite?  Variables u, Q, T.
low = {}


def minors(al, ka, ga, de, nu, P, slope, sc=1):
    al, ka, ga, de, nu, A, l, X = city(al, ka, ga, de, nu, P)
    r, R, n = al + ka, 1 + P, nu * l
    y0, th = al / (al + ga), min(Fr(1), ga / r)
    if slope == "Q>0":
        g = de ** 2 * P / ((1 + de) * R) if nu <= 1 else de ** 2 / (n * R)
    else:
        g = (1 + n) / (l * R) / ((1 + n) / de) if nu <= 1 else de / (1 + n)
    g *= sc
    a11, a22, a33 = Fr(1, 2) + n, g * (1 + de), th * th / 2
    a12, a13, a23 = (-de + g * (1 - nu) * l) / 2, 0, g * (ga - 1) * y0 / 2
    m2 = a11 * a22 - a12 ** 2
    det = a11 * (a22 * a33 - a23 ** 2) - a12 * (a12 * a33 - a23 * a13) + a13 * (a12 * a23 - a22 * a13)
    return m2 > 0 and det > 0


res = {}
for _ in range(60000):
    big = lambda: Fr(rnd.randint(1, 60), rnd.randint(1, 60)) ** rnd.choice([1, 1, 2, 3])
    al, ga, P, nu, de = big(), big(), big(), big() * rnd.choice([1, 1, Fr(1, 100), 0]), big()
    ka = ga * rnd.choice([0, 1, Fr(rnd.randint(0, 50), 50)])
    G = (al + ka) * ga / (al + ga)
    top = G * min(al + ka, ga) / (ga - ka) if ka < ga else None
    if nu > G:
        top = min(top, G) if top is not None else G
    if top is not None and (de > top or rnd.random() < .5):
        de = top
    for sl in ("Q>0", "Q<0"):
        for name, sc in (("slope of the text", 1), ("CONTROL slope / 4", Fr(1, 4)), ("CONTROL slope * 4", 4)):
            t = res.setdefault((sl, name), [0, 0])
            t[0] += 1
            t[1] += not minors(al, ka, ga, de, nu, P, sl, sc)
for k, v in res.items():
    print(f"quadratic part of F, side {k[0]}, {k[1]:20s}: not positive definite in {v[1]} of {v[0]} cities under (d)")
for k, (a, b) in cnt.items():
    print(f"{k:45s} {'ok' if a == b else 'FAILED'}  ({b}/{a})")
