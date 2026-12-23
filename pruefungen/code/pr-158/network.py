"""Own check (floating point, no proof): V' of the whole network, differentiated numerically.

V is written with the closed forms of lean/SIRS/VaccinatedNetwork/Storage.lean (cutGoh, ramp) and
Lemma 1 of the plain-text proof; V' is a complex-step derivative along the field of the model in
its original units (births included). Compared with - sum c_i J_i* loss_i.
Cities: slow vaccination under (e), fast vaccination under (d); in some the second stage infects
nobody (weight 0), theta = 1 occurs.
"""
import sys
import numpy as np
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
np.seterr(all="ignore")
lu = lambda n, a, b: np.exp(rng.uniform(a, b, n))
hf = lambda x: x - 1 - np.log(x)
cmin = lambda z, m: np.where(z.real < m, z, m)


def city():
    """raw rates and xi = x*/x0 of one admissible city, by rejection"""
    while True:
        al, ga, mu = lu(1, -2, 2)[0], lu(1, -2, 2)[0], rng.choice([0, lu(1, -3, 0)[0]])
        ka = ga * rng.random() * (rng.random() < .7)
        r, g = al + ka + mu, ga + mu
        G = g * r / (al + g)
        de = G * lu(1, -3, 3)[0]
        fast = rng.random() < .5
        nu = G * (1 + lu(1, -3, 2)[0]) - mu if fast else G * min(1, lu(1, -4, 1)[0]) - mu
        if nu < 0:
            continue
        xi = rng.uniform(.03, .97)
        Lam = de * (ga - ka) / (G * min(r, g))
        A = nu + mu + de
        n = (nu + mu) * (G + de) * xi / (G * A * (1 - xi))
        if fast:
            ok = Lam <= 1 and de <= G
        else:
            Xi = Lam**2 * (1 - xi) / (1 + de / G)**2
            B = (1 + n) * (1 - xi)
            ok = Xi <= 2 - B and Lam * de * xi / A <= de / G * B + np.sqrt((1 + 2 * n) * (1 - Xi / 2))
        if ok:
            return al, ka, ga, de, mu, nu, xi, fast


def network(states, variant):
    K = int(rng.integers(1, 5))
    al, ka, ga, de, mu, nu, xi, fast = (np.array(c) for c in zip(*[city() for _ in range(K)]))
    fast = fast.astype(bool)
    r, g = al + ka + mu, ga + mu
    G, A, X = g * r / (al + g), nu + mu + de, (de + mu) / (nu + mu + de)
    xs = xi * X
    # 0 = de+mu - A x - de (a+y) - r a, y = al a/g
    As = A * (X - xs) / (r + de * (1 + al / g)); Ys = al * As / g; Js = r * As
    WA, WI = rng.random((K, K)), rng.random((K, K))
    WI[:, rng.random(K) < .3] = 0
    f = Js / (xs * (WA @ As + WI @ Ys)); WA *= f[:, None]; WI *= f[:, None]
    M = xs[:, None] * (WA * As + WI * Ys)
    ev, vec = np.linalg.eig((M / Js).T)          # sum_k c_k M_ki = c_i J_i
    c = np.real(vec[:, np.argmin(abs(ev - 1))]); c = c / c.sum()
    assert (c > 0).all() and np.allclose(c @ M, c * Js)
    # units
    S0 = As + Ys
    d, v0, P = de / G, (nu + mu) / G, 1 / xi - 1
    R = 1 + P; l = (1 + d) / ((v0 + d) * P); n = v0 * l
    c0 = np.where(fast, 1, ((v0 + d) * P / (1 + d) + v0) / R)
    rho = np.where(fast, d * d / (np.maximum(n, 1e-300) * R), d * d * P / ((1 + d) * R))
    zs = (1 + n) / d
    w1 = np.where(n > 0, (1 - c0) * (1 + n) / np.where(n > 0, n, 1), 0); m1 = np.where(n > 0, n / d, zs)
    if variant == "wrong":
        c0, w1 = c0 / zs, w1 / m1                 # the closed form as printed in BERICHT.md
    th = np.minimum(1, g / r); one = th > 1 - 1e-9

    def S(z):
        cg = lambda m: cmin(z, m) - m - m * np.log(cmin(z, m) / m)
        q = z - zs
        ramp = np.where(q.real <= 0, 0, np.where(q.real <= 1, q * q / 2, q - .5))
        return c0 * cg(zs) + w1 * cg(m1) + rho * ramp

    w2 = (c * xs) @ WI * Ys / (al * As)

    def V(x, a, y):
        z = (1 + mu / de - x - a - y) / S0
        e, v = a / As, y / Ys
        L = np.where(one, hf(v / e), (np.log((1 - th) * v + th * e) - (1 - th) * np.log(v) - th * np.log(e))
                     / np.where(one, 1, 1 - th)) / r
        s = np.zeros_like(z) if variant == "noS" else S(z)
        return (c * xs * hf(x / xs) + c * As * hf(e) + w2 * Ys * hf(v) + c * Js * (L + s / G)).sum(1)

    # states: all fractions positive, sum 1; x at most 1.3 x0-ish for fast cities
    x, a, y = (q * lu((states, K), -3, 2) for q in (xs, As, Ys))
    lim = X * (1 + np.where(fast, .9 * np.sqrt(P / R), 1e9))
    x = np.minimum(x, lim)
    t = np.maximum(1, (x + a + y) / (1 - 1e-9 - lu((states, K), -12, -1) * .5))
    x, a, y = x / t, a / t, y / t
    z = 1 - x - a - y
    J = x * (a @ WA.T + y @ WI.T)
    dx, da, dy = mu * (1 - x) + de * z - nu * x - J, J - r * a, al * a - g * y
    h = 1e-30j
    dV = V(x + h * dx, a + h * da, y + h * dy).imag / 1e-30
    s, e, v, q = x / xs, a / As, y / Ys, (z + mu / de) / S0 - zs
    D = n * (s - 1) - d * q
    qz = q + zs
    gz = c0 * np.minimum(0, 1 - zs / qz) + w1 * np.minimum(0, 1 - m1 / qz) + rho * np.clip(q, 0, 1)
    a0, y0 = g / (al + g), al / (al + g)
    dz = (ka + mu) / G * a0 * e + g / G * y0 * v - 1 + D
    terms = [hf(1 / s), (s - 1) / s * D, -gz * dz, hf(1 + th * (e / v - 1))]
    loss, size = sum(terms), sum(abs(t) for t in terms)
    tol = 1e-8 * (1 + (c * Js * size).sum(1))
    return np.array([states, (dV > -(c * Js * loss).sum(1) + tol).sum(), (loss < -1e-9 * (1 + size)).any(1).sum(),
                     (dV > tol).sum(), K > 1, one.any(), (w2 == 0).any(), fast.any() and not fast.all()])


names = "states, V'>-sum cJ*loss, loss<0, V'>0 | networks with several cities, theta=1, idle 2nd stage, slow and fast mixed"
print(names)
for var in ("smooth", "noS", "wrong"):
    print(f"{var:7}", sum(network(3000, var) for _ in range(1500 if var == "smooth" else 300)))
