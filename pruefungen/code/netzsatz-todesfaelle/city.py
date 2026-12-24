"""Inequality (1) for one city of type (B), evaluated from the model in the ORIGINAL rates.
Own implementation. States are parametrised by the scaled point (s, ze, A, T), so every critical point A of the
supremum in Phi is covered, not only the maximum. Usage: city.py SEED [half|noL|badB]   (last three: controls)"""
import sys
import numpy as np
np.seterr(all="ignore")
seed = int(sys.argv[1]); ctl = sys.argv[2] if len(sys.argv) > 2 else ""
rng = np.random.default_rng(seed)
M = 250000


def h(q): return q - 1 - np.log(q)


def slope(ze, l, n):
    b = 1 + n; p = 1 / (1 + l); m = b * (ze - 1); r = 1 - ze
    f = np.where((l <= .5) | (m <= 1), m / (1 + m), 1 - 1 / (2 * np.where(m > 0, m, 1)))
    a = np.maximum(b * r * p, np.where(n > 0, (b * r - 1) / np.where(n > 0, n, 1), -1))
    g = np.where(ze > 1, p * f, -a / ze)
    g = np.where(n >= l, 1 - 1 / ze, g)
    return np.where(ze == 1, 0, g)


def city(L):
    e = lambda c=L: np.exp(rng.uniform(-c, c, M))
    on = lambda q: rng.random(M) < q
    al, ga, de = e(), e(), e()
    mu = e() * np.exp(-rng.uniform(0, 8, M) * on(.7))
    ka = np.where(on(.5), ga * rng.random(M), e()) * on(.85)
    da, dy = e() * on(.6), e() * on(.8)
    im = on(.5)
    nu = np.where(im, e(L + 2), 0) * on(.9); eta = np.where(im, 0, e(L + 2)) * on(.7)
    # sometimes exactly on the boundary of (B): choose d_a so that equality holds
    eq = on(.25) & (ka > 0)
    dab = (ka * (ga + dy) + al * ga) / np.where(ka > 0, ka, 1) - al - ka
    da = np.where(eq & (dab > 0), dab * (1 - 1e-12), da)
    lhs = ka * (al + ka + da); rhs = ka * (ga + dy) + al * ga
    okB = (lhs <= rhs) if ctl != "badB" else (lhs > 30 * rhs)
    ok = okB & (da + dy + eta > 0)
    rh = de / (de + eta); py = rh * ga / (ga + dy); ph = (rh * ka + al * py) / (al + ka + da)
    r0, ry, ez = al + ka + mu + da, ga + mu + dy, de + mu + eta
    # equilibrium with J* = 1 and prescribed x*
    a, y = 1 / r0, al / r0 / ry
    un = ph * a + py * y
    l = np.where(on(.3), np.exp(rng.uniform(-1, 1, M)), np.exp(rng.uniform(-6, 9, M)))
    x = l * un / ph
    z = (ka * a + ga * y + nu * x) / ez
    Lam = 1 + (mu + nu) * x - de * z
    ok &= (Lam > 1e-9 * (1 + (mu + nu) * x))
    # exact 1 - phi without cancellation
    psi = (al * (1 - rh) + ka * (1 - rh) + da + al * rh * dy / (ga + dy)) / (al + ka + da)
    G = ry * r0 / (al * py / ph + ry)           # Gamma in the scaled chain
    d = dict(al=al, ga=ga, de=de, mu=mu, ka=ka, da=da, dy=dy, nu=nu, eta=eta, rh=rh, py=py, ph=ph, r0=r0, ry=ry, ez=ez, a=a, y=y,
             un=un, l=l, x=x, z=z, Lam=Lam, psi=psi, G=G)
    return {k: v[ok] for k, v in d.items()}


tot = viol = 0; worst = np.inf; arg = None
for L in (2, 5, 8) * 6:
    c = city(L); n_ = len(c["l"]); l = c["l"]; psi, ph = c["psi"], c["ph"]
    n = c["nu"] * c["x"] * c["rh"] / c["un"] / c["G"]
    zs = c["rh"] * c["z"] / c["un"]; b = 1 + n; r = c["r0"] / c["G"]; gm = c["ry"] / c["G"]
    Ss = 1 + l + zs
    k1 = np.maximum(c["dy"] * 0 + 1 - (c["rh"] * c["ka"] / ph + c["mu"]) / c["G"], 0)
    sg = lambda: np.where(rng.random(n_) < .5, -1., 1.)
    sm = lambda lo=-10, hi=1.5: np.exp(rng.uniform(lo, hi, n_))
    s = np.select([rng.random(n_) < .3, rng.random(n_) < .5], [1 + sm(-3, .2) / l, 1 + sg() * np.minimum(sm(), .9999)], np.exp(sg() * sm()))
    m = np.select([rng.random(n_) < .5], [sm(-3, 3)], sm(-9, 6))
    ze = np.where(rng.random(n_) < .5, 1 + m / b, 1 - np.minimum(m / b, 1 - sm(-12, 0)))
    ze = np.where(rng.random(n_) < .2, s, ze)
    g = slope(ze, l, n) * (0.5 if ctl == "half" else 1)
    N = Ss + psi * zs * ze * g - l * s - zs * ze
    # A free only through (7): (A S) fixed; A itself free
    A = np.select([rng.random(n_) < .2, rng.random(n_) < .5], [np.ones(n_), np.sqrt(s) * np.exp(.3 * rng.normal(size=n_))], np.exp(sg() * sm(-10, 1)))
    T = np.select([rng.random(n_) < .2, rng.random(n_) < .5], [np.zeros(n_), -1 + sm(-12, 0)], np.expm1(sg() * sm(-8, 1.8)))
    # critical T for the loss: a*|T| gamma = |g| N-ish
    Tc = np.where(g > 0, -np.minimum(np.sqrt(np.maximum(k1, 0)) * g * N / (1 + g * N) / (gm / r), .999999), abs(g) * N * r)
    T = np.where(rng.random(n_) < .5, Tc * np.exp(.3 * rng.normal(size=n_)), T); T = np.maximum(T, -1 + 1e-9)
    ok = (N > 0) & (s > 0) & (ze > 0) & np.isfinite(g + N + A + T)
    # original state
    v = N / A / (1 + T / r)
    e = v * (1 + T)
    X, a, y, Z = c["x"] * s / A, c["a"] * e, c["y"] * v, c["z"] * ze / A
    th = gm / r
    eps = 1 / (2 + (1 + l) * (1 + k1 * gm / (gm - th)**2))
    t = th * T
    w = np.where(t >= -1 + eps, t / (1 + t), -(1 - eps) / eps) * (0 if ctl == "noL" else 1)
    j = e / (1 - ph * w) * np.where(rng.random(n_) < .7, 1, np.exp(rng.normal(size=n_)))
    J = j
    dx = c["Lam"] - (c["mu"] + c["nu"]) * X + c["de"] * Z - J
    da = J - c["r0"] * a; dy = c["al"] * a - c["ry"] * y
    dz = c["ka"] * a + c["ga"] * y + c["nu"] * X - c["ez"] * Z
    G = c["G"]
    dS = (ph * (dx + da) + c["py"] * dy + c["rh"] * dz) / c["un"]
    dzr = c["rh"] * dz / c["un"]
    p1, p2, p3 = (1 - A) * dS / psi / G, A * g * dzr / G, w / r * (da / a - dy / y) / G
    D = 1 - (dx + J)
    rhs = [h(1 / s * A), (1 - A / s) * D, h(j / e)]
    ex = sum(rhs) - ph * (p1 + p2 + p3)
    # rounding scale: sizes of all summands inside
    inner = (abs(1 - A) / psi * (ph * (c["Lam"] + (c["mu"] + c["nu"]) * X + c["de"] * Z + 2 * J + c["r0"] * a) + c["py"] * (c["al"] * a + c["ry"] * y)
             + c["rh"] * (c["ka"] * a + c["ga"] * y + c["nu"] * X + c["ez"] * Z)) + A * abs(g) * c["rh"] * (c["ka"] * a + c["ga"] * y + c["nu"] * X + c["ez"] * Z)) / c["un"] / G
    round_ = 1e-13 * (ph * inner + abs(1 - A / s) * (c["Lam"] + (c["mu"] + c["nu"]) * X + c["de"] * Z) + sum(abs(q) for q in rhs) + ph * abs(p3) + 1e-3)
    size = np.minimum(1, (s / A - 1)**2) + np.minimum(1, (ze / A - 1)**2) + np.minimum(1, T**2) + np.minimum(1, (N / A - 1)**2)
    q = np.where(ok & (round_ < 1e-3 * size * ph), (ex + round_) / size / ph, np.inf)
    tot += np.isfinite(q).sum(); viol += (q < 0).sum()
    i = np.argmin(q)
    if q[i] < worst: worst, arg = q[i], {k: float(v_[i]) for k, v_ in dict(s=s, ze=ze, A=A, T=T, l=l, n=n, zs=zs, psi=psi, mu=c["mu"] / G, k1=k1, N=N).items()}
print(f"city seed {seed} {ctl or 'theorem'}: {tot} states, violated {viol}, smallest excess/size {worst:.2e}")
print("   at", {k: f"{v:.3g}" for k, v in arg.items()})
