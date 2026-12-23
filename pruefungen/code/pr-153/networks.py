"""V' in the original model (shares of the population, births kept apart, every city with its own time scale), term by term:
  V' = - sum_i c_i J_i* { F_i + dropped terms }     (transition from the city to the network)
and V' <= 0.  Cities of kind D use (d) and U = L + S; kinds K (kappa = gamma) and O (nu <= kappa < gamma) use the functions of
impfung/SATZ.md, steps 2, 3 and infektionsverlauf/SATZ.md, step 3.  All with 40 digits.  Usage: networks.py SEED SECONDS [extended]
extended: cities with (e) of section 8a that violate (d)"""
import sys
import time

import mpmath as mp
import numpy as np

mp.mp.dps = 40
rng = np.random.default_rng(int(sys.argv[1]))
EXT = "extended" in sys.argv
f = lambda t: mp.mpf(float(t))
h = lambda q: q - 1 - mp.log(q)
ln = mp.log


def rates(kind):
    scale = np.exp(rng.uniform(-5, 5))
    al, ga = np.exp(rng.uniform(-3, 3, 2))
    mu = rng.choice([0, rng.random() * .1, rng.random() * 2])
    if kind == "K":
        ka = ga
    else:
        ka = ga * rng.choice([0, 1, rng.random()]) if kind == "D" else ga * rng.random()
    G = (ga + mu) * (al + ka + mu) / (al + ga + mu)
    if kind == "O":
        nu, de = ka * rng.choice([0, rng.random()]), np.exp(rng.uniform(-3, 3))
    else:
        nu = max(0, G * rng.choice([0, 1e-3, rng.random(), 1 + rng.exponential(2)]) - mu)
        de = np.exp(rng.uniform(-3, 3))
        if kind == "K" and abs(nu - ga) < 1e-9:
            nu *= 1.5
        if kind == "D":
            top = 30 * G if ga == ka else min(30 * G, G * min(al + ka + mu, ga + mu) / (ga - ka))
            if nu + mu > G:
                top = min(top, G)
            de = top * rng.choice([1, 1, rng.random(), .01]) * (1 - 1e-12)
    p = rng.choice([0, rng.random()])                                # vaccinated newborns
    return [f(q * scale) for q in (al, ka, ga, de, nu, mu)] + [f(p)]


def rates_e():
    """city with (e) of section 8a that violates (d); returns the rates and P = X/x* - 1"""
    while True:
        q = rates("D")
        al, ka, ga, de, nu, mu = (float(t) for t in q[:6])
        r, g = al + ka + mu, ga + mu
        G = r * g / (al + g)
        nu = max(0, G * rng.choice([0, 1e-3, rng.random(), 1]) * (1 - 1e-12) - mu)
        d, m, P = np.exp(rng.uniform(-3, 5)), (nu + mu) / G, np.exp(rng.uniform(-4, 4))
        La, R, A = d * (ga - ka) / min(r, g), 1 + P, m + d
        if m > 1 or La <= 1:
            continue
        n = m * (1 + d) / (A * P)
        B, X = (1 + n) * P / R, La ** 2 * P / ((1 + d) ** 2 * R)
        if X <= 2 - B and La * d / (A * R) <= d * B + np.sqrt((1 + 2 * n) * (1 - X / 2)):
            q[3], q[4] = f(d * G), f(nu)
            return q, f(P)


def run(weak=None, only=None):
    n = int(rng.integers(1, 5))
    kinds = [only or rng.choice(["D", "D", "K", "O"]) for _ in range(n)]
    if not only and "D" not in kinds:
        kinds[0] = "D"
    if EXT:
        kinds = [k if i and (rng.random() < .4 and not only) else "E" for i, k in enumerate(kinds)]
    C = []
    for k in kinds:
        (al, ka, ga, de, nu, mu, p), P = rates_e() if k == "E" else (rates(k), None)
        A = mu + nu + de
        X = (mu * (1 - p) + de) / A
        xs = X / (1 + (P or f(np.exp(rng.uniform(-4, 4)))))
        r, g = al + ka + mu, ga + mu
        G = r * g / (al + g)
        Js = A * (X - xs) / (1 + de / G)                             # from x' = 0 and a* + y* = J*/Gamma
        C.append(dict(kind=k, al=al, ka=ka, ga=ga, de=de, nu=nu, mu=mu, p=p, A=A, X=X, xs=xs, r=r, g=g, G=G, Js=Js, a=Js / r, y=al * Js / (r * g)))
    # contact matrices with the wanted equilibrium
    wa = rng.exponential(1, (n, n)) * (rng.random((n, n)) < .6) + np.roll(np.eye(n), 1, 1)
    wi = rng.exponential(1, (n, n)) * (rng.random((n, n)) < .6) + np.roll(np.eye(n), 1, 1)
    m = rng.integers(0, 3)
    wa, wi = wa * (m != 0), wi * (m != 1)                            # only the second stage, only the first stage, or both infect
    WA, WI = mp.matrix(n, n), mp.matrix(n, n)
    for i in range(n):
        J = sum(f(wa[i, j]) * C[j]["a"] / C[j]["Js"] + f(wi[i, j]) * C[j]["y"] / C[j]["Js"] for j in range(n)) * C[i]["xs"]
        for j in range(n):
            WA[i, j], WI[i, j] = (f(w[i, j]) * C[i]["Js"] / J / C[j]["Js"] for w in (wa, wi))
    # weights c: stationary vector, sum_i c_i x_i*(WA_ij a_j* + WI_ij y_j*) = c_j J_j*
    B = mp.matrix(n + 1, n)
    for i in range(n):
        for j in range(n):
            B[j, i] = C[i]["xs"] * (WA[i, j] * C[j]["a"] + WI[i, j] * C[j]["y"]) - (C[j]["Js"] if i == j else 0)
        B[n, i] = C[i]["Js"]
    c = mp.lu_solve(B, mp.matrix([0] * n + [1]))
    # states
    S = []
    for q in C:
        zb = q["A"] / q["de"] * q["X"]
        while True:
            t = rng.random()
            s = np.exp(rng.normal() * rng.choice([1e-3, .1, 1, 4]))
            x = min(q["X"], q["xs"] * f(s)) if t < .9 else q["X"]
            M = q["a"] + q["y"]
            N = M * f(np.exp(rng.normal() * rng.choice([1e-3, .1, 1, 4])))
            lim = min(zb, 1 if q["kind"] != "O" else q["X"])
            if x + N < lim:
                break
        e = f(np.exp(rng.normal() * rng.choice([1e-3, .3, 2, 5])))
        a = N * q["a"] * e / (q["a"] * e + q["y"])
        S.append((x, a, N - a))
    V = tot = size = mp.mpf(0)
    city_max = mp.mpf(-10)
    for i, (q, (x, a, y)) in enumerate(zip(C, S)):
        J = x * sum(WA[i, j] * S[j][1] + WI[i, j] * S[j][2] for j in range(n))
        z0 = 1 - x - a - y
        al, ka, ga, de, nu, mu = (q[k] for k in ("al", "ka", "ga", "de", "nu", "mu"))
        dx = mu * (1 - q["p"] - x) - nu * x + de * z0 - J
        da, dy = J - (al + ka + mu) * a, al * a - (ga + mu) * y
        s, e, v, j = x / q["xs"], a / q["a"], y / q["y"], J / q["Js"]
        BJ, r, g, G, A = c[i] * q["Js"], q["r"], q["g"], q["G"], q["A"]
        Qy = sum(c[k] * C[k]["xs"] * WI[k, i] for k in range(n)) * q["y"]
        inf = c[i] * (1 - 1 / s) * dx + BJ / (r * q["a"]) * (1 - 1 / e) * da + Qy / (g * q["y"]) * (1 - 1 / v) * dy
        phi = j / s
        bA = [c[i] * q["xs"] * WA[i, k] * C[k]["a"] for k in range(n)]
        bI = [c[i] * q["xs"] * WI[i, k] * C[k]["y"] for k in range(n)]
        conc = BJ * ln(phi) - sum(bA[k] * ln(S[k][1] / C[k]["a"]) + bI[k] * ln(S[k][2] / C[k]["y"]) for k in range(n))
        drop = Qy * h(e / v) + conc                                   # terms >= 0 the text leaves out
        th = min(mp.mpf(1), g / r)
        T = e / v - 1
        M = q["a"] + q["y"]
        if q["kind"] in "DE":
            mix = (1 - th) * v + th * e
            dL = th * (e - v) / (r * mix) * (da / (q["a"] * e) - dy / (q["y"] * v)) if th < 1 else (v / e - 1) / r * (dy / y - da / a)
            ze, zes = A / de * q["X"] - x - a - y, A / de * q["X"] - q["xs"] - M
            dz = -(dx + da + dy)
            d1, n1, l, P = de / G, (nu + mu) / G, q["xs"] / M, q["X"] / q["xs"] - 1
            R, Q = 1 + P, (ze - zes) / M
            if Q >= 1:
                gs = 0
            elif Q >= 0:
                gs = Q * (d1 ** 2 * P / ((1 + d1) * R) if n1 <= 1 else d1 ** 2 / (n1 * l * R))
            else:
                gs = Q / (ze / M) * ((1 + n1 * l) / (l * R) if n1 <= 1 and Q > -1 / d1 else 1)
            if weak == "no S":
                gs = 0
            if weak == "no L":
                dL = 0
            # S lives in the units time 1/Gamma, mass M:  dS/dt = g(z) z'/M, and U = S/Gamma
            U = BJ * (dL + gs * dz / M / G)
            D = (n1 * (x - q["xs"]) - d1 * (ze - zes)) / M
            FF = h(1 / s) + (1 - 1 / s) * D - gs * dz / M / G + h(1 + th * T)
            slack = h(j / e) - dL - h(1 + th * T)                     # lemma 1
            U_exact = -BJ * (FF + slack) - drop
        else:
            xx, NN = x / q["X"], (a + y) / q["X"]
            dxx, dN = dx / q["X"], (da + dy) / q["X"]
            xs, Ns = q["xs"] / q["X"], M / q["X"]
            cc = c[i] * q["X"]
            if q["kind"] == "K" and nu > ga:
                d = de + ga + mu
                z, zs, w = A / d - xx - NN, A / d - xs - Ns, cc
                U = w * (1 - zs / z) * -(dxx + dN) if z > 0 else None
            elif q["kind"] == "K":
                z, zs = 1 - xx - NN, 1 - xs - Ns
                U = cc * de * Ns / A * (1 - zs / z) * -(dxx + dN) if z > 0 else None
            else:
                z, zs = 1 - xx - NN, 1 - xs - Ns
                k1, g1 = ka - nu, ga - nu
                DD, pp = cc * de * zs, k1 * q["a"] / (k1 * q["a"] + g1 * q["y"])
                t0 = q["a"] / M - pp
                mix = (1 - t0) * v + t0 * e
                dL = t0 * (e - v) / (r * mix) * (da / a - dy / y)
                U = (t0 * Ns * DD / (g * q["y"] / q["X"]) * (1 - 1 / v) * dy / q["X"] + DD * Ns / (A * zs) * (1 - zs / z) * -(dxx + dN) + BJ * dL) if z > 0 else None
            if U is None:
                return None                                           # outside the region where the old functions are defined
            U_exact = None
        V += inf + U
        size += abs(c[i] * (1 - 1 / s) * dx) + abs(BJ * (1 - 1 / e) * da / (r * q["a"])) + abs(U)
        if U_exact is not None:
            # inf + B(phi - j) ... the cities exchange B phi - Q_a e - Q_y v and Q ln e, which cancel in the sum
            ex = BJ * phi - (BJ - Qy) * e - Qy * v + (BJ - Qy) * ln(e) + Qy * ln(v) - sum(bA[k] * ln(S[k][1] / C[k]["a"]) + bI[k] * ln(S[k][2] / C[k]["y"]) for k in range(n))
            tot = max(tot, abs(inf + U - (U_exact + ex)) / (abs(inf) + abs(U) + abs(ex) + BJ * mp.mpf(10) ** -20))
            city_max = max(city_max, -FF, -slack, -drop / BJ)
    return V / size, tot, city_max, "".join(kinds)


def batch(name, sec, **kw):
    end, res, skip = time.time() + sec, [], 0
    while time.time() < end:
        q = run(**kw)
        if q is None:
            skip += 1
        else:
            res.append(q)
    V = [q[0] for q in res]
    mixed = sum(len(set(q[3])) > 1 for q in res)
    print(f"{name:36s} networks {len(res):6d} ({mixed} mixed, {skip} skipped)  V' > 0: {sum(v > 1e-25 for v in V):5d}  largest V'/size {mp.nstr(max(V), 3):>10s}"
          f"  identity off by {mp.nstr(max(q[1] for q in res), 2)}  largest -F, -slack, -dropped {mp.nstr(max(q[2] for q in res), 3)}", flush=True)


sec = float(sys.argv[2])
batch("cities with (e), not (d)" if EXT else "cities with (d) only", sec * .4, only="D")
batch("(e) mixed with (d) and the old rows" if EXT else "(d) mixed with the old rows", sec * .4)
batch("CONTROL without S", sec * .1, only="D", weak="no S")
batch("CONTROL without L", sec * .1, only="D", weak="no L")
