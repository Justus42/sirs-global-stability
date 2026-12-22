"""Dependence on x: force x -> f(x).  Criterion (X) of SATZ.md, section 6:  R(x,u) >= 0 for all 0<x<1, u>0, where
  w = f(x*)/f(x),  R = -ln w + u (w-1) + kappa (1-1/u) [ (1-x*)(u-1) + x - x* ].
Prints for each f the range of kappa that works on a grid (hint, not a proof); 'none' = no kappa works."""
import numpy as np
U = np.concatenate([10 ** np.linspace(-6, 6, 241), 1 + np.array([-.1, -.03, -.01, .01, .03, .1])])
xg = np.concatenate([np.linspace(0, 1, 4001)[1:-1], 10 ** np.linspace(-9, -3, 200), 1 - 10 ** np.linspace(-9, -3, 100)])


def interval(f, X):
    w = f(X) / f(xg); lo, hi = 0., np.inf
    for u in U:
        E = -np.log(w) + u * (w - 1); t = ((1 - X) * (u - 1) + xg - X) * (1 - 1 / u); p, n = t > 1e-10, t < -1e-10
        if p.any(): lo = max(lo, np.max(-E[p] / t[p]))
        if n.any(): hi = min(hi, np.min(-E[n] / t[n]))
    return lo, hi


fam = [(f"x^{a}", lambda x, a=a: x ** a) for a in (.1, .3, .5, 1, 2, 3, 5)] + \
      [(f"x/(1+{c}x)", lambda x, c=c: x / (1 + c * x)) for c in (1, 3, 10, 100)] + \
      [(f"1-exp(-{c}x)", lambda x, c=c: -np.expm1(-c * x)) for c in (1, 3, 10)]
Xs = (.02, .1, .3, .5, .7, .9, .98)
print("f(x)          kappa range for x* =", *Xs)
for name, f in fam:
    out = []
    for X in Xs:
        lo, hi = interval(f, X); out.append(f"[{lo:.3f},{hi:.3f}]" if lo <= hi + 1e-6 else "none")
    print(name.ljust(13), *(o.rjust(15) for o in out))

# V' directly from the model, SIRS networks with force f_i(x_i) * sum_j W_ij g_j(y_j), g_j(y) = y/(1+c y), kappa from the grid
rng = np.random.default_rng(1); h = lambda r: r - 1 - np.log(r)
for control in (False, True):
    bad = nets = 0; worst = -np.inf
    while nets < 300:
        n = int(rng.integers(1, 5)); ga, de = 10 ** rng.uniform(-1.5, 1.5, (2, n)); mu = rng.choice([0, 1]) * 10 ** rng.uniform(-1.5, 1, n)
        T = 1 + ga / (de + mu); Y = rng.uniform(.02, .98, n) / T; X = 1 - T * Y; Z = 1 - X - Y; cg = 10 ** rng.uniform(-1, 2, n)
        ex = rng.uniform(.4, 4, n); kap = []
        for i in range(n):
            lo, hi = interval(lambda x: x ** ex[i], X[i]); kap.append((lo + hi) / 2 * (.3 if control else 1))
        kap = np.array(kap); W = rng.random((n, n)) * (rng.random((n, n)) < .6); W[np.arange(n), (np.arange(n) + 1) % n] += .1
        g = lambda y: y / (1 + cg * y); f = lambda x: x ** ex
        J = (ga + mu) * Y; W *= (J / (f(X) * (W @ g(Y))))[:, None]
        sh = W * g(Y) * f(X)[:, None]; A = sh.T - np.diag(sh.sum(1)); A[-1] = 1; c = np.linalg.solve(A, np.r_[np.zeros(n - 1), 1])
        m = 10 ** rng.uniform(-4, 0, (3000, 1, 1)); P = rng.dirichlet([.4] * 3, (3000, n)); P = np.where(rng.random((3000, 1, 1)) < .5, P, (1 - m) * np.stack([X, Y, Z], -1) + m * P)
        P = np.maximum(P, 1e-8); P /= P.sum(-1, keepdims=True); x, y, z = P[..., 0], P[..., 1], P[..., 2]
        inc = f(x) * (g(y) @ W.T); dx = mu * (1 - x) + de * z - inc; dy = inc - (ga + mu) * y; dz = ga * y - (de + mu) * z
        t = c * ((1 - f(X) / f(x)) * dx + (1 - Y / y) * dy + kap * de * Y / (de + mu) * (1 - Z / z) * dz)
        dV = t.sum(1); r = (dV / (np.abs(t).sum(1) + (c * J).max())).max(); nets += 1; bad += r > 1e-9; worst = max(worst, r)
    print("control, kappa * 0.3:" if control else "V' with f = x^a, a in [.4, 4]:", f"V' > 0 in {bad} of {nets} networks, largest V'/size {worst:.1e}")
