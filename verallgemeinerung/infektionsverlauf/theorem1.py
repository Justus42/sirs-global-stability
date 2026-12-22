"""Theorem 1 (two infectious stages, kappa <= gamma): V' computed directly from the model.

(a) exact formula (F1) and the final bound (F2) at 40 digits, (b) search for V' > 0 in floating point,
(c) controls: old function without the new term, kappa > gamma, wrong weight.
"""
import sys
import numpy as np
import mpmath as mp

h = lambda r, L=np.log: r - 1 - L(r)


def network(rng, n, order="le"):
    """random rates and equilibrium; the equilibrium is prescribed, W is scaled to match."""
    e = lambda s: np.exp(rng.normal(size=n) * s)
    al, ga, de = e(1.5), e(1.5), e(2.0)
    mu = e(1.5) * rng.choice([0, 0, .1, 1])
    ka = ga * (rng.random(n) if order == "le" else 1 + e(1.0)) * (1 if rng.random() < .8 or order != "le" else 0)
    WA, WI = [np.exp(rng.normal(size=(n, n)) * 1.5) * (rng.random((n, n)) < .7) for _ in range(2)]
    if rng.random() < .5:
        WI = WI * 1e-3
    for i in range(n):                                   # ring keeps W^A + W^I irreducible
        WA[i, (i + 1) % n] += .3
        WI[(i + 1) % n, i] += 1e-3
    xs = 1 / (1 + np.exp(rng.normal(size=n) * 2))
    g, d, r = ga + mu, de + mu, al + ka + mu
    a1 = 1 / (1 + al / g + (ka + ga * al / g) / d)       # a* / (1 - x*)
    a = (1 - xs) * a1
    y = al * a / g
    z = (ka * a + ga * y) / d
    f = WA @ a + WI @ y
    s = r * a / xs / f
    return dict(al=al, ga=ga, de=de, mu=mu, ka=ka, WA=WA * s[:, None], WI=WI * s[:, None], x=xs, a=a, y=y, z=z)


def constants(P):
    x, a, y, z = P["x"], P["a"], P["y"], P["z"]
    bA0, bI0 = x[:, None] * P["WA"] * a, x[:, None] * P["WI"] * y
    M0 = bA0 + bI0
    A = M0.T - np.diag(M0.sum(1))                        # sum_i c_i M_ij = c_j sum_l M_jl
    c = np.abs(np.linalg.svd(A)[2][-1])
    C = dict(c=c, bA=c[:, None] * bA0, bI=c[:, None] * bI0)
    C["B"] = (C["bA"] + C["bI"]).sum(1)
    C["q"] = C["bI"].sum(0) / C["B"]
    C["D"], C["M"] = c * P["de"] * z, a + y
    C["p"] = P["ka"] * a / (P["ka"] * a + P["ga"] * y)
    C["k"] = a - C["p"] * C["M"]
    C["th"] = C["k"] / C["M"]
    C["g"], C["d"], C["r"] = P["ga"] + P["mu"], P["de"] + P["mu"], P["al"] + P["ka"] + P["mu"]
    return C


def vdot(P, C, X, new=1.0, wrong=1.0, dot=np.dot, L=np.log):
    """V' = gradient of V times the right hand side.  X = (a, y, z), arrays (n, states)."""
    a, y, z = X
    col = lambda v: v[:, None]
    x = 1 - a - y - z
    J = x * (dot(P["WA"], a) + dot(P["WI"], y))
    mu = col(P["mu"])
    dx = mu * (1 - x) + col(P["de"]) * z - J
    da = J - col(C["r"]) * a
    dy = col(P["al"]) * a - col(C["g"]) * y
    dz = col(P["ka"]) * a + col(P["ga"]) * y - col(C["d"]) * z
    c = col(C["c"])
    out = c * ((1 - col(P["x"]) / x) * dx + (1 - col(P["a"]) / a) * da)
    out = out + col((C["q"] * C["B"] + C["D"] * C["k"]) / (C["g"] * P["y"])) * (1 - col(P["y"]) / y) * dy
    out = out + wrong * col(C["D"] * C["M"] / (C["d"] * P["z"])) * (1 - col(P["z"]) / z) * dz
    th = col(C["th"])
    eps, v = a / col(P["a"]), y / col(P["y"])
    rho = eps / v
    # new term: B/((1-th) r) * [ ln((1-th) v + th eps) - (1-th) ln v - th ln eps ]
    out = out + new * col(C["B"] / C["r"]) * th * (rho - 1) / (1 + th * (rho - 1)) * (da / a - dy / y)
    return out.sum(0), x


def formula(P, C, X, L):
    a, y, z = X
    x = 1 - a - y - z
    n = len(a)
    f1 = f2 = L(1) * 0
    s = [x[i] / P["x"][i] for i in range(n)]
    e = [a[i] / P["a"][i] for i in range(n)]
    v = [y[i] / P["y"][i] for i in range(n)]
    u = [z[i] / P["z"][i] for i in range(n)]
    H = lambda r: r - 1 - L(r)
    for i in range(n):
        B, D, q, k, th = C["B"][i], C["D"][i], C["q"][i], C["k"][i], C["th"][i]
        j = s[i] * sum(C["bA"][i, l] * e[l] + C["bI"][i, l] * v[l] for l in range(n)) / B
        rho, tau = e[i] / v[i], v[i] / u[i]
        T = rho - 1
        dem = C["c"][i] * P["mu"][i] * (H(1 / s[i]) + P["x"][i] * H(s[i]))
        base = (1 - x[i]) * (H(u[i] / s[i]) + H(1 / u[i])) + x[i] * H(1 / s[i])
        coup = sum(C["bA"][i, l] * H(s[i] * e[l] / e[i]) + C["bI"][i, l] * H(s[i] * v[l] / e[i]) for l in range(n))
        f1 += -coup - dem - B * q * H(rho) - D * (base - k * T * (tau - 1)) \
            + B * th * T / (1 + th * T) * ((j / e[i] - 1) - C["g"][i] / C["r"][i] * T)
        f2 += -dem - B * q * H(rho) - D * (H(1 + th * T) + base - k * T * (tau - 1))
    return f1, f2


def states(rng, P, m):
    n = len(P["x"])
    kind = rng.choice([.05, .5, 2, 6], size=m)
    base = np.array([P["x"], P["a"], P["y"], P["z"]])[:, :, None]
    S = np.where(rng.random((1, 1, m)) < .7, base, 1.0) * np.exp(rng.normal(size=(4, n, m)) * kind)
    S /= S.sum(0)
    return S[1:]


def search(seed, nets, order="le", per=3000, **kw):
    rng = np.random.default_rng(seed)
    hit = tot = 0
    worst = -np.inf
    for _ in range(nets):
        P = network(rng, rng.integers(1, 6), order)
        C = constants(P)
        X = states(rng, P, per)
        with np.errstate(all="ignore"):
            V, x = vdot(P, C, X, **kw)
        X = np.maximum(X, 1e-300)
        scale = C["B"].max() * (1 + (1 / np.maximum(np.minimum(X.min(0), x).min(0), 1e-300)))
        ok = (x > 1e-9).all(0) & (X > 1e-9).all((0, 1)) & np.isfinite(V)
        t = V[ok] / scale[ok]
        tot += ok.sum()
        hit += (t > 1e-10).any()
        worst = max(worst, t.max())
    return hit, tot, worst


if __name__ == "__main__":
    mp.mp.dps = 40
    rng = np.random.default_rng(0)
    err, viol = mp.mpf(0), 0
    for _ in range(150):
        P0 = network(rng, rng.integers(1, 4))
        mpa = lambda v: np.array([mp.mpf(float(t)) for t in np.ravel(v)], dtype=object).reshape(np.shape(v))
        P = {k: mpa(v) for k, v in P0.items()}
        # recompute the equilibrium at 40 digits
        g, d, r = P["ga"] + P["mu"], P["de"] + P["mu"], P["al"] + P["ka"] + P["mu"]
        a1 = 1 / (1 + P["al"] / g + (P["ka"] + P["ga"] * P["al"] / g) / d)
        P["a"] = (1 - P["x"]) * a1
        P["y"] = P["al"] * P["a"] / g
        P["z"] = (P["ka"] * P["a"] + P["ga"] * P["y"]) / d
        t = r * P["a"] / P["x"] / (P["WA"].dot(P["a"]) + P["WI"].dot(P["y"]))
        P["WA"], P["WI"] = P["WA"] * t[:, None], P["WI"] * t[:, None]
        n = len(P["x"])
        M0 = P["x"][:, None] * (P["WA"] * P["a"] + P["WI"] * P["y"])
        c = mpa(np.ones(n))
        if n > 1:                                        # c_n = 1, solve the balance equations 1..n-1
            A = mp.matrix(n - 1, n - 1)
            b = mp.matrix(n - 1, 1)
            for j in range(n - 1):
                for i in range(n - 1):
                    A[j, i] = M0[i, j] - (sum(M0[j]) if i == j else 0)
                b[j] = -M0[n - 1, j]
            c[: n - 1] = list(mp.lu_solve(A, b))
        C = dict(c=c, bA=c[:, None] * P["x"][:, None] * P["WA"] * P["a"], bI=c[:, None] * P["x"][:, None] * P["WI"] * P["y"])
        C["B"] = (C["bA"] + C["bI"]).sum(1)
        C["q"], C["D"], C["M"] = C["bI"].sum(0) / C["B"], c * P["de"] * P["z"], P["a"] + P["y"]
        C["p"] = P["ka"] * P["a"] / (P["ka"] * P["a"] + P["ga"] * P["y"])
        C["k"] = P["a"] - C["p"] * C["M"]
        C["th"], C["g"], C["d"], C["r"] = C["k"] / C["M"], g, d, r
        for st in np.moveaxis(states(rng, P0, 4), 2, 0):
            X = mpa(st)
            V, _ = vdot(P, C, X[:, :, None])
            f1, f2 = formula(P, C, X, mp.log)
            err = max(err, abs(V[0] - f1) / (1 + abs(f1)))
            viol += (V[0] > f2 + mp.mpf(10) ** -25 * (1 + abs(f2))) or f2 > 0
    print(f"(a) 600 states, 40 digits: relative error of (F1) {mp.nstr(err, 3)}, violations of V' <= (F2) <= 0: {viol}")
    s = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    print("(b) V' > 0, networks hit / states / largest scaled value:", *search(s, 1500))
    print("(c) controls, each should hit:")
    print("    without the new term        ", *search(s, 1500, new=0.0))
    print("    G(z) weight times 0.5       ", *search(s, 1500, wrong=0.5))
    print("    kappa > gamma, same formulas", *search(s, 1500, order="gt"))
