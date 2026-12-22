"""Search for a state where the claimed Lyapunov functions of SATZ.md (pull request 57, head f71851d) increase.

attack_lyapunov.py one MODE   one city of theorem 1, hill climbing on the city term E, rates over many decades
                              MODE: ok | half (Phi halved) | no_cap (no linear continuation) | no_max (k without max(1,1/n))
attack_lyapunov.py two MODE   city term Y of theorem 2; MODE: ok | no_square | outside (d up to 100 b)
attack_lyapunov.py net        V' of theorem 1 in whole networks with 60 digits, y down to 1e-15, also cities with epsilon = 0
Derivatives are complex steps through V itself, so none of the author's formulas for V' is used.
MODE other than ok is a positive control: it must report failures.
"""
import sys
import numpy as np

np.seterr(all="ignore")
H = 1e-30
h = lambda r: r - 1 - np.log(r)


def Phi(u, n, eps, phi, mode):
    s = phi / eps
    lu, k = np.log(u), u * np.log(u) - u + 1
    cap = (lu.real > s) & (mode != "no_cap")
    f = np.where(cap, s * u - np.exp(np.minimum(s, 700)) + 1, k)
    up = (n - 1 - np.log(n - eps * f)) / eps
    low = (n - 1 - np.log(n)) / eps + k * (1 if mode == "no_max" else np.where(n.real < 1, 1 / n, 1))
    out = np.where(u.real >= 1, up, low) * (.5 if mode == "half" else 1)
    return np.where((u.real >= 1) & ((n - eps * f).real <= 0), 1j * np.inf, out)       # V undefined: counts as a failure


def city_one(q, mode):
    """q = log10 of (gamma, delta, mu1, a, s, g, u, p, v); a = gamma+d, i = delta+eta, a i = gamma delta (1+s)."""
    ga, de, m1, a, s, g, u, p, v = 10.0 ** q
    i = ga * de * (1 + s) / a
    good = (m1 + a - ga > 0) & (m1 + i - de > 0)
    e = m1 + i
    T = g + a + e
    th, phi, eps = g / T, a / T, ga * de * s / T**2
    n = th * p + phi * u + e / T * v
    du, dn = -((1 - th) * u + th * p - n), -(m1 / T * (n - 1) + eps * (u - 1))
    dPhi = Phi(u + 1j * H * du, n + 1j * H * dn, eps, phi, mode).imag / H
    size = (1 + np.abs(np.log(p)) + u + u / p + np.abs(dn) * (1 + 1 / np.maximum(n, 1e-300)) / eps
            + np.abs(np.log(u) * du) * np.maximum(1, 1 / n))
    E = np.log(p) - u + u / p - dPhi
    w = np.log(p)**2 + np.log(u)**2 + np.log(n)**2
    return np.where(good, E, np.nan), w, size


def city_two(q, mode):
    """q: log10(b), log10(d/b), log10(delta), logits of (y*, z*/(1-y*)), logits of (y, z/(1-y))."""
    b, de = 10.0 ** q[0], 10.0 ** q[2]
    ratio = 10.0 ** q[1]
    good = ratio <= (100 if mode == "outside" else 1)
    d = b * ratio
    sig = lambda t: 1 / (1 + np.exp(-t))
    ys, y = sig(q[3]), sig(q[5])
    zs, z = sig(q[4]) * (1 - ys), sig(q[6]) * (1 - y)
    xs, x = (1 - ys) * sig(-q[4]), (1 - y) * sig(-q[6])
    e = de + b
    good &= e - d * ys > 0
    ga = (e - d * ys) * zs / ys
    J = (ga + d + b - d * ys) * ys
    p, v, u = x / xs, y / ys, z / zs
    fx = b * (1 - x) + de * z - J * p + d * x * y                    # force at its equilibrium value, F = 1
    fy = J * p - (ga + d + b) * y + d * y * y
    fz = ga * y - e * z + d * y * z
    lam = 0 if mode == "no_square" else d * ys / e
    dV = (1 - 1 / p) * fx + (1 - 1 / v) * fy + de * ys / e * (1 - 1 / u) * fz + lam * (u - 1) * fz
    Y = J * (1 - v - p / v + 1 + np.log(p)) - dV
    size = (np.abs(1 - 1 / p) * (b + de * z + J * p + d * x * y) + np.abs(1 - 1 / v) * (J * p + (ga + d + b) * y)
            + (de * ys / e * np.abs(1 - 1 / u) + np.abs(u - 1)) * (ga * y + e * z) + J * (2 + v + p / v + np.abs(np.log(p))))
    w = (np.log(p)**2 + np.log(u)**2) * (b + de * zs)
    return np.where(good, Y, np.nan), w, size


def exact_one(q):
    """City term E of theorem 1 at one point with 60 digits, derivative of Phi by a complex step."""
    import mpmath as mp
    mp.mp.dps = 60
    ga, de, m1, a, s, g, u, p, v = (mp.mpf(10)**mp.mpf(float(t)) for t in q)
    e = m1 + ga * de * (1 + s) / a
    T = g + a + e
    th, phi, eps = g / T, a / T, ga * de * s / T**2
    n = th * p + phi * u + e / T * v
    du, dn, hh = -((1 - th) * u + th * p - n), -(m1 / T * (n - 1) + eps * (u - 1)), mp.mpf(10)**-45
    U, N = u + 1j * hh * du, n + 1j * hh * dn
    k, sig = U * mp.log(U) - U + 1, phi / eps
    if u >= 1:
        f = k if mp.log(u) <= sig else sig * U - mp.exp(sig) + 1
        F = (N - 1 - mp.log(N - eps * f)) / eps
    else:
        F = (N - 1 - mp.log(N)) / eps + k * (1 / N if n < 1 else 1)
    return mp.log(p) - u + u / p - mp.im(F) / hh


def exact_two(q):
    """City term Y of theorem 2 at one point with 60 digits."""
    import mpmath as mp
    mp.mp.dps = 60
    q = [mp.mpf(float(t)) for t in q]
    b, d, de = 10**q[0], 10**(q[0] + q[1]), 10**q[2]
    sig = lambda t: 1 / (1 + mp.exp(-t))
    ys, y = sig(q[3]), sig(q[5])
    zs, z = sig(q[4]) * (1 - ys), sig(q[6]) * (1 - y)
    xs, x = 1 - ys - zs, 1 - y - z
    e = de + b
    ga = (e - d * ys) * zs / ys
    J, lam = (ga + d + b - d * ys) * ys, d * ys / e
    p, v, u = x / xs, y / ys, z / zs
    fx = b * (1 - x) + de * z - J * p + d * x * y
    fy = J * p - (ga + d + b) * y + d * y * y
    fz = ga * y - e * z + d * y * z
    return J * (2 - v - p / v + mp.log(p)) - ((1 - 1 / p) * fx + (1 - 1 / v) * fy + (de * ys / e * (1 - 1 / u) + lam * (u - 1)) * fz)


def climb(fun, mode, lo, hi, pop=60000, rounds=150, seed=0):
    rng = np.random.default_rng(seed)
    lo, hi = np.array(lo, float)[:, None], np.array(hi, float)[:, None]
    q = lo + (hi - lo) * rng.random((len(lo), pop))
    near = rng.random(pop) < .4                                       # start part of the population close to the equilibrium
    if len(lo) == 9:
        q[6:, near] *= .05
    best = np.full(pop, np.inf)
    neg, evals = None, 0
    for t in range(rounds):
        step = (hi - lo) * 10.0 ** rng.uniform(-5, -.5, pop) * rng.normal(size=q.shape) * (rng.random(q.shape) < .4)
        c = np.clip(q + (step if t else 0), lo, hi)
        E, w, size = fun(c, mode)
        ok = np.isfinite(E) | (E == -np.inf)
        evals += ok.sum()
        obj = np.where(ok, E / np.minimum(w, 1), np.inf)
        obj = np.where(w < 1e-7, np.inf, obj)                          # too close to the equilibrium for doubles
        fail = ok & (E < -1e-10 * size) & (w > 1e-7)
        if fail.any():
            j = np.argmin(np.where(fail, E / size, np.inf))
            if neg is None or (E / size)[j] < neg[0]:
                neg = ((E / size)[j], c[:, j].round(4))
        better = obj < best
        q, best = np.where(better, c, q), np.where(better, obj, best)
    return evals, neg, q[:, np.argsort(best)[:1500]]


def net():
    import mpmath as mp
    mp.mp.dps = 60
    rng = np.random.default_rng(7)
    L, worst, count, bad, eps0 = mp.log, mp.mpf(-10)**9, 0, 0, 0
    hh = mp.mpf(10)**-45

    def G(q, s):
        return q - s - s * L(q / s)

    for net_ in range(150):
        n = int(rng.integers(1, 5))
        r10 = lambda a: mp.mpf(10)**mp.mpf(rng.uniform(-a, a))
        c = []
        for i in range(n):
            while True:
                ga, de, m1 = r10(3), r10(3), r10(3)
                zero_eps = rng.random() < .25
                a, k = (ga, de) if zero_eps else (r10(3), None)
                if k is None:
                    k = ga * de * (1 + r10(4)) / a
                if m1 + a - ga > 0 and m1 + k - de > 0:
                    break
            m2, m3 = m1 + a - ga, m1 + k - de
            x, y = r10(3), r10(3)
            z = ga * y / (de + m3)
            r, e = ga + m2, de + m3
            T = ga * x / z + a + e
            c.append(dict(ga=ga, de=de, m1=m1, r=r, e=e, x=x, y=y, z=z, J=r * y, L=m1 * x + r * y - de * z, T=T, th=ga * x / z / T,
                          phi=a / T, eps=mp.mpf(0) if zero_eps else (a * k - ga * de) / T**2, q=ga * de / (r * e), w=a / ga))
            eps0 += zero_eps
        ring = [[j == (i + 1) % n or rng.random() < .4 for j in range(n)] for i in range(n)]
        share = [[r10(2) if ring[i][j] else mp.mpf(0) for j in range(n)] for i in range(n)]
        beta = [[c[i]["J"] * share[i][j] / sum(share[i]) for j in range(n)] for i in range(n)]      # x_i* W_ij y_j*
        W = [[beta[i][j] / c[i]["x"] / c[j]["y"] for j in range(n)] for i in range(n)]
        if n == 1:
            cc = [mp.mpf(1)]
        else:                                                          # sum_i cc_i beta_ij = cc_j J_j, cc_0 = 1
            M = mp.matrix(n - 1, n - 1)
            rhs = mp.matrix(n - 1, 1)
            for j in range(1, n):
                for i in range(1, n):
                    M[j - 1, i - 1] = beta[i][j] - (c[j]["J"] if i == j else 0)
                rhs[j - 1] = -beta[0][j]
            s = mp.lu_solve(M, rhs)
            cc = [mp.mpf(1)] + [s[i] for i in range(n - 1)]
        assert min(cc) > 0

        def V(X, Y, Z):
            t = 0
            for i, P in enumerate(c):
                u, N = Z[i] / P["z"], (X[i] + Y[i] + P["w"] * Z[i]) / (P["x"] + P["y"] + P["w"] * P["z"])
                k, eps = u * L(u) - u + 1, P["eps"]
                if eps == 0:
                    F = (u - 1 - L(u)) / N
                elif mp.re(u) >= 1:
                    s = P["phi"] / eps
                    f = k if mp.re(L(u)) <= s else s * u - mp.exp(s) + 1
                    F = (N - 1 - L(N - eps * f)) / eps
                    assert mp.re(N - eps * f) > 0
                else:
                    F = (N - 1 - L(N)) / eps + k * (1 / N if mp.re(N) < 1 else 1)
                t += cc[i] * (G(X[i], P["x"]) + G(Y[i], P["y"]) + P["J"] * P["q"] / P["T"] * F)
            return t

        for _ in range(40):
            sp = rng.choice([.05, .5, 2, 5])
            X, Y, Z = ([P[k] * mp.mpf(10)**mp.mpf(rng.normal(0, sp)) for P in c] for k in "xyz")
            if rng.random() < .4:                                     # close to extinction, in one city or in all
                for i in (range(n) if rng.random() < .5 else [int(rng.integers(n))]):
                    Y[i] = c[i]["y"] * mp.mpf(10)**mp.mpf(rng.uniform(-15, -3))
            skip = False
            for i, P in enumerate(c):                                 # eps = 0: only the invariant set n = 1 carries the claim V' <= 0
                if P["eps"] == 0:
                    X[i] = P["x"] + P["y"] + P["w"] * P["z"] - Y[i] - P["w"] * Z[i]
                    if X[i] <= 0:
                        t = P["x"] + P["y"] + P["w"] * P["z"]
                        a, b, g = (mp.mpf(v) for v in rng.dirichlet([.3, .3, .3]) + 1e-12)
                        X[i], Y[i], Z[i] = t * a / (a + b + g), t * b / (a + b + g), t * g / (a + b + g) / P["w"]
            f = [sum(W[i][j] * Y[j] for j in range(n)) for i in range(n)]
            dX = [P["L"] - P["m1"] * X[i] + P["de"] * Z[i] - X[i] * f[i] for i, P in enumerate(c)]
            dY = [X[i] * f[i] - P["r"] * Y[i] for i, P in enumerate(c)]
            dZ = [P["ga"] * Y[i] - P["e"] * Z[i] for i, P in enumerate(c)]
            dV = mp.im(V(*([a + 1j * hh * b for a, b in zip(A, B)] for A, B in ((X, dX), (Y, dY), (Z, dZ))))) / hh
            size = sum(cc[i] * c[i]["J"] for i in range(n)) + sum(cc[i] * abs(dY[i]) + cc[i] * abs(dX[i]) for i in range(n))
            count += 1
            bad += dV > 0
            worst = max(worst, dV / size)
    print(f"net: 150 networks ({eps0} cities with epsilon = 0), {count} states, V' > 0 in {bad}, largest V'/size {mp.nstr(worst, 3)}")


if __name__ == "__main__":
    if sys.argv[1] == "net":
        net()
    else:
        which, mode = sys.argv[1:3]
        if which == "one":
            lo, hi, fun = [-4, -4, -4, -4, -6, -4, -6, -6, -8], [4, 4, 4, 4, 6, 4, 6, 6, 6], city_one
            exact = exact_one
        else:
            exact = exact_two
            lo, hi, fun = [-3, -4, -3, -12, -12, -16, -16], [3, 2 if mode == "outside" else 0, 3, 12, 12, 12, 12], city_two
        ev, neg, low = climb(fun, mode, lo, hi, seed=len(mode))
        print(f"{which} {mode}: {ev} evaluations, " + ("no negative value" if neg is None else f"NEGATIVE, relative size {neg[0]:.2e} at {neg[1].tolist()}")
              + (f"; the 1500 lowest points again with 60 digits: {sum(exact(t) <= 0 for t in low.T)} not positive" if mode == "ok" else ""))
