"""Prüfung von Pull Request 48: V' mit eigenem Code, unabhängig von Lean.

Gleichgewicht vorgeben (a* > 0 frei, y*, z* daraus), WA und WI zufällig und je Zeile so skaliert, dass
die Gleichung für a gilt. Dann:
 1. V' als Gradient mal rechte Seite gegen Differenzenquotient von V (50 Stellen, mpmath),
 2. Suche nach V' >= 0 in vielen Zuständen, auch sehr nahe am Rand und am Gleichgewicht (numpy),
 3. Kontrollen: ohne Logarithmusglied und mit kappa > gamma muss die Suche Verstösse finden.
Hinweis, kein Beleg. Aufruf: python3 pr048_v_numerik.py
"""
import numpy as np
import mpmath as mp

rng = np.random.default_rng(48)


def model(n, kind):
    r = lambda lo, hi: 10 ** rng.uniform(lo, hi, n)
    al, ga, de = r(-2, 2), r(-2, 2), r(-3, 1)
    mu = r(-3, 1) * (rng.random(n) < .6)
    ka = ga * rng.random(n)
    eq = rng.random(n) < .5
    ka[eq] = ga[eq]
    ka[rng.random(n) < .15] = 0
    if kind == "kappa_gross":
        ka = ga * 10 ** rng.uniform(.5, 2, n)
    ry = al / (ga + mu)
    rz = (ka + ga * ry) / (de + mu)
    S = rng.uniform(.02, .98, n)                 # a*+y*+z*
    A = S / (1 + ry + rz)
    Y, Z = ry * A, rz * A
    X = 1 - S
    WA = 10 ** rng.uniform(-2, 1, (n, n)) * (rng.random((n, n)) < .7)
    WI = 10 ** rng.uniform(-2, 1, (n, n)) * (rng.random((n, n)) < .7)
    WI[:, rng.random(n) < .4] = 0                # zweites Stadium steckt niemanden an
    for i in range(n):                           # Ring, damit WA+WI irreduzibel ist
        if WA[i, (i + 1) % n] + WI[i, (i + 1) % n] == 0:
            WA[i, (i + 1) % n] = 1
    k = (al + ka + mu) * A / (X * (WA @ A + WI @ Y))
    WA, WI = WA * k[:, None], WI * k[:, None]
    B = X[:, None] * (WA * A + WI * Y)
    # c mit c_i * Zeilensumme_i = sum_j c_j B_ji
    M = np.diag(B.sum(1)) - B.T
    c = np.abs(np.linalg.svd(M)[2][-1])
    c /= c.max()
    return dict(n=n, al=al, ka=ka, ga=ga, de=de, mu=mu, X=X, A=A, Y=Y, Z=Z, WA=WA, WI=WI, c=c)


def konst(m):
    al, ka, ga, mu = m["al"], m["ka"], m["ga"], m["mu"]
    th = al * (ga - ka) * (ga + mu) / ((al + ga + mu) * (ka * (ga + mu) + ga * al))
    eta = np.where((ka == ga) & (m["WI"].sum(0) == 0), m["A"] * (m["A"] + m["Y"]) / 64, 0)
    q = ((m["c"] * m["X"])[:, None] * m["WI"]).sum(0) * m["Y"]
    wy = (q + m["c"] * m["de"] * m["Z"] * (th * (m["A"] + m["Y"]) + eta)) / (al * m["A"])
    return th, wy


def rhs(m, a, y, z):
    x = 1 - a - y - z
    J = x * (a @ m["WA"].T + y @ m["WI"].T)
    da = J - (m["al"] + m["ka"] + m["mu"]) * a
    dy = m["al"] * a - (m["ga"] + m["mu"]) * y
    dz = m["ka"] * a + m["ga"] * y - (m["de"] + m["mu"]) * z
    return x, m["mu"] * (1 - x) + m["de"] * z - J, da, dy, dz


def Vp(m, a, y, z, logterm=True):
    """V' je Zustand und Summe der Beträge (für die Rundung)."""
    th, wy = konst(m)
    x, dx, da, dy, dz = rhs(m, a, y, z)
    X, A, Y, Z, c = (m[k] for k in "XAYZc")
    mix = (1 - th) * y / Y + th * a / A
    t = [c * (1 - X / x) * dx, c * (1 - A / a) * da, wy * (1 - Y / y) * dy,
         c * m["de"] * (A + Y) / (m["de"] + m["mu"]) * (1 - Z / z) * dz]
    if logterm:
        f = c * A / (1 - th)
        t += [f * ((1 - th) * dy / Y + th * da / A) / mix, -f * (1 - th) * dy / y, -f * th * da / a]
    return sum(t).sum(1), sum(np.abs(u) for u in t).sum(1)


def zustaende(m, N):
    n = m["n"]
    e = np.stack([m["X"], m["A"], m["Y"], m["Z"]], -1)
    s1 = 10 ** rng.uniform(-9, 0, (N, n, 4))                       # auch am Rand
    s2 = e * np.exp(rng.normal(0, 1, (N, n, 4)) * 10 ** rng.uniform(-3, 1, (N, 1, 1)))
    s = np.concatenate([s1, s2, rng.dirichlet(np.ones(4), (N, n))])
    s /= s.sum(-1, keepdims=True)
    return s[..., 1], s[..., 2], s[..., 3]


def suche(kind, logterm, modelle, N=1500):
    viol = tot = 0
    worst = -np.inf
    for _ in range(modelle):
        m = model(rng.integers(1, 5), kind)
        a, y, z = zustaende(m, N)
        ok = (1 - a - y - z > 1e-12).all(1)
        v, g = Vp(m, a[ok], y[ok], z[ok], logterm)
        rel = v / g
        viol += (rel > 1e-9).sum()                                 # klar über der Rundung
        worst = max(worst, rel.max())
        tot += ok.sum()
    return tot, viol, worst


def V_mp(m, th, wy, s):
    G = lambda q, r: q - r - r * mp.log(q / r)
    v = mp.mpf(0)
    for i in range(m["n"]):
        a, y, z = s[i]
        x = 1 - a - y - z
        c, X, A, Y, Z = (m[k][i] for k in ("c", "X", "A", "Y", "Z"))
        t = th[i]
        v += c * (G(x, X) + G(a, A)) + wy[i] * G(y, Y)
        v += c * m["de"][i] * (A + Y) / (m["de"][i] + m["mu"][i]) * G(z, Z)
        v += c * A / (1 - t) * (mp.log((1 - t) * y / Y + t * a / A) - (1 - t) * mp.log(y / Y) - t * mp.log(a / A))
    return v


def ableitung():
    """Gradient mal rechte Seite gegen zentralen Differenzenquotienten."""
    mp.mp.dps = 50
    worst = 0
    for _ in range(300):
        m = model(rng.integers(1, 4), "")
        th, wy = konst(m)
        a, y, z = (u[0] for u in zustaende(m, 1))
        x, dx, da, dy, dz = rhs(m, a, y, z)
        mm = {k: (v if k == "n" else [mp.mpf(float(u)) for u in v]) for k, v in m.items() if k not in ("WA", "WI")}
        tm, wm = [mp.mpf(float(u)) for u in th], [mp.mpf(float(u)) for u in wy]
        h = mp.mpf(10) ** -20
        st = lambda e: [[mp.mpf(float(p[i])) + e * mp.mpf(float(d[i])) for p, d in ((a, da), (y, dy), (z, dz))]
                        for i in range(m["n"])]
        num = (V_mp(mm, tm, wm, st(h)) - V_mp(mm, tm, wm, st(-h))) / (2 * h)
        v, g = Vp(m, a[None], y[None], z[None])
        worst = max(worst, abs(float(num) - v[0]) / g[0])
    return worst


if __name__ == "__main__":
    print("groesste relative Abweichung der Ableitung:", ableitung())
    print("Satz:            Zustaende, V'>0, groesstes V'/Summe der Betraege:", suche("", True, 4000))
    print("ohne Log-Glied:  ", suche("", False, 1000))
    print("kappa > gamma:   ", suche("kappa_gross", True, 1000))
