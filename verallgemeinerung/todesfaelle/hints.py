"""Hints only (floating point), model C (constant inflow, infection by shares y_j/N_j), where the global statement is open.
hints.py gain      largest gain of one city, relative force -> relative share of infected, on the imaginary axis (models C and B)
hints.py sim VAR   60 random networks per variant (C, or B outside d <= b): distance to the equilibrium after a long time.
hints.py sim D     control: births proportional to N, infection by numbers, two cities (must be flagged)
hints.py rates     model I with three death rates outside condition (A): the same linear programme
hints.py storage   linear programme for a Lyapunov function V = sum c [G(x) + G(y) + Psi(z, x + y + (1+d/ga) z)]
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from model import random_network, rhs


def gain():
    rng = np.random.default_rng(0)
    N = 2_000_000
    ln = lambda: np.exp(rng.normal(0, 2.5, N))
    mu, d, ga, de, w = ln(), ln(), ln(), ln(), ln() ** 1.5
    lam, r, e = 1j * w, ga + d + mu, de + mu
    x, y = ln(), ln()
    F, Ns = r * y / x, x + y * (1 + ga / e)
    q0 = ga * de / (r * e)
    g = np.abs((lam + mu + d * y / Ns) / ((1 + lam / r) * (lam + mu + F) - F * q0 * e / (lam + e)))
    print("C: largest gain", g.max())
    ys = rng.random(N) ** 2
    e2 = de + mu - d * ys
    z = ga * ys / e2
    ok = (e2 > 0) & (ys + z < 1)
    rho, xs = ga + d + mu - d * ys, 1 - ys - z
    g = rho / np.abs(lam + rho - d * ys + rho * ys / xs + rho * z / xs * (de + mu) / (lam + e2))
    print("B: largest gain", g[ok].max(), "of", ok.sum())


def sim(var):
    rng, worst, slow = np.random.default_rng(3), 0, 0
    nets = 60
    for _ in range(nets):
        if var == "D":
            P, eq = None, (np.array([10., 10]), np.array([4., 4]), np.array([2., 2]))
            f = lambda x, y, z: (2 * (x + y + z) - x + z - .6 * x * y[::-1], .6 * x * y[::-1] - 6 * y, y - 2 * z)
        else:
            P, eq = random_network(rng, var, 1.)
            if var == "B":
                while True:                      # small births: d/b between 2 and 40
                    b, y = P["d"] / rng.uniform(2, 40, len(P["d"])), rng.random(len(P["d"])) ** 2
                    E = P["de"] + b - P["d"] * y
                    z = P["ga"] * y / E
                    if (E > 0).all() and (y + z < 1).all():
                        break
                x = 1 - y - z
                P = dict(P, b=b, W=P["W"] * ((P["ga"] + P["d"] + b - P["d"] * y) * y / x / (P["W"] @ y))[:, None])
                eq = (x, y, z)

            def f(x, y, z):                      # B in homogeneous form, so that x + y + z is conserved exactly
                N = x + y + z if var == "B" else 1.
                return [N * t for t in rhs(var, P, x / N, y / N, z / N)]
        e = np.concatenate(eq)
        n = len(eq[0])
        A = np.zeros((3 * n, 3 * n))
        fl = lambda q: np.concatenate(f(*np.split(np.exp(q), 3))) * np.exp(-q)
        q0 = np.log(e)
        for j in range(3 * n):
            h = np.zeros(3 * n)
            h[j] = 1e-6
            A[:, j] = (fl(q0 + h) - fl(q0 - h)) / 2e-6
        ev = np.linalg.eigvals(A).real
        rate = np.min(np.abs(ev[np.abs(ev) > 1e-7]))
        s = e * np.exp(rng.normal(0, 1, 3 * n) * (0.05 if var == "D" else 1.5))
        s[n:2 * n] *= 1 if var == "D" else 10. ** -rng.integers(0, 6)
        if var == "B":
            s = (s.reshape(3, n) / s.reshape(3, n).sum(0)).ravel()
        T = 60 if var == "D" else 40 / rate
        stop = lambda t, q: np.abs(q).max() - 40
        stop.terminal = True
        S = solve_ivp(lambda t, q: fl(q), (0, T), np.log(s), method="LSODA", rtol=1e-8, atol=1e-9,
                      events=stop if var == "D" else None)
        dist = np.abs(S.y[:, -1] - q0).max()
        worst, slow = max(worst, dist), slow + (dist > 1e-3)
    print(f"{var}: {nets} networks, largest final |ln(state/equilibrium)| = {worst:.1e}, not at the equilibrium: {slow}", flush=True)


def basis(u, knots):
    from scipy.interpolate import BSpline
    t = np.r_[[knots[0]] * 3, knots, [knots[-1]] * 3]
    B = [BSpline(t, row, 3) for row in np.eye(len(t) - 4)]
    return np.stack([b(u) for b in B], 1), np.stack([b.derivative()(u) for b in B], 1)


def storage(arg, N=12000, Lo=-3., Lu=1.5, Ln=1.2, nu=14, nn=12):
    """min s with  dissipation >= -s * weight  on sampled states; s < 0 means that a function of this form exists on the sample."""
    from scipy.optimize import linprog
    (ga, de, mu, d, g), corr = arg
    r, e = ga + d + mu, de + mu
    T = ga + d + e + g
    th, ph, m1, ep, ev, q0, nu_ = g / T, (ga + d) / T, mu / T, d * de / T ** 2, e / T, ga * de / (r * e), mu * g / (r * e)
    rng = np.random.default_rng(0)
    lu, ln = rng.uniform(Lo, Lu, N), rng.uniform(Lo, Ln, N)
    near = rng.random(N) < .4
    lu[near], ln[near] = np.clip(rng.normal(0, .3, (2, near.sum())), Lo, Ln)
    u, n = np.exp(lu), np.exp(ln)
    pm = (n - ph * u) / th
    lu, ln, u, n, pm = (a[pm > 1e-6] for a in (lu, ln, u, n, pm))
    k = len(u)
    p = np.where(rng.random(k) < .2, pm, pm * rng.random(k) ** rng.choice([1, 2, 4], k))
    p = np.maximum(np.where((rng.random(k) < .5) & (pm > .5), np.minimum(pm, np.exp(rng.normal(0, .4, k))), p), 1e-6)
    v, q = np.maximum((n - ph * u - th * p) / ev, 0), 1 / p
    m = (u + e / ga * v + g / ga * p) / (1 + (e + g) / ga)              # m = N/N*
    H = q - 1 + np.log(p) + nu_ * (1 - q) ** 2 / q + q0 * (u - 1) * (q - 1) - corr * (v * (1 / m - 1) + np.log(m))
    du, dn = -((1 - th) * u + th * p - n), -m1 * (n - 1) - ep * (u - 1)
    (Bu, Du), (Bn, Dn) = basis(lu, np.linspace(Lo, Lu, nu)), basis(ln, np.linspace(Lo, Ln, nn))
    A = (np.einsum("ki,kj->kij", Du * (du / u)[:, None], Bn) + np.einsum("ki,kj->kij", Bu, Dn * (dn / n)[:, None])).reshape(k, -1)
    w = sum((a - 1) ** 2 / (1 + (a - 1) ** 2) for a in (u, q, v))
    sc = 1 / (1 + np.abs(H) + .2 * np.abs(A).max(1))
    R = linprog(np.r_[np.zeros(A.shape[1]), 1], A_ub=np.c_[A, -w] * sc[:, None], b_ub=H * sc,
                bounds=[(-1e4, 1e4)] * A.shape[1] + [(-.5, None)], method="highs-ipm")
    return arg, R.x[-1] if R.status == 0 else R.message


def rates(arg, N=12000, Lo=-3., Lu=1.5, Lm=1.2, nu=14, nn=12):
    """Model I with three free death rates: the same programme for Psi(z, x + y), in units z* = 1."""
    from scipy.optimize import linprog
    (ga, de, m1, m2, m3, X), factor = arg
    r, e = ga + m2, de + m3
    Y = e / ga
    q0, J, M0 = ga * de / (r * e), r * Y, X + Y
    rng = np.random.default_rng(0)
    lu, lm = rng.uniform(Lo, Lu, N), rng.uniform(Lo, Lm, N)
    near = rng.random(N) < .4
    lu[near], lm[near] = np.clip(rng.normal(0, .3, (2, near.sum())), Lo, Lm)
    u, M = np.exp(lu), M0 * np.exp(lm)
    kind = rng.integers(0, 4, N)
    x = M * np.select([kind == 0, kind == 1, kind == 2], [rng.random(N), np.exp(-6 * rng.random(N)), 1 - 1e-6],
                      np.minimum(.9999, X * np.exp(rng.normal(0, .4, N)) / M))
    p, v = x / X, (M - x) / Y
    q = 1 / p
    H = q - 1 + np.log(p) + m1 * X / J * (1 - q) ** 2 / q + factor * q0 * (u - 1) * (q - 1)
    dM, du = m1 * X + J - de - m1 * x + de * u - r * Y * v, e * (v - u)
    (Bu, Du), (Bm, Dm) = basis(lu, np.linspace(Lo, Lu, nu)), basis(lm, np.linspace(Lo, Lm, nn))
    A = (np.einsum("ki,kj->kij", Du * (du / u)[:, None], Bm) + np.einsum("ki,kj->kij", Bu, Dm * (dM / M)[:, None])).reshape(N, -1)
    w = sum((a - 1) ** 2 / (1 + (a - 1) ** 2) for a in (u, q, v))
    sc = 1 / (1 + np.abs(H) + .2 * np.abs(A).max(1))
    R = linprog(np.r_[np.zeros(A.shape[1]), 1], A_ub=np.c_[A, -w] * sc[:, None], b_ub=H * sc,
                bounds=[(-1e4, 1e4)] * A.shape[1] + [(-.5, None)], method="highs-ipm")
    return arg, R.x[-1] if R.status == 0 else R.message


def rate_cases(k):
    """Random rates that violate condition (A), scaled so that the inflow is positive."""
    rng, out = np.random.default_rng(3), []
    while len(out) < k:
        ga, de, m1, m2, m3, X = c = np.exp(rng.normal(0, 1.2, 6)).round(3)
        a, i = ga + m2 - m1, de + m3 - m1
        if m1 * X + (ga + m2) * (de + m3) / ga - de > 0 and (min(a, i) <= 0 or a * i < ga * de):
            out.append(tuple(map(float, c)))
    return out


if __name__ == "__main__":
    if sys.argv[1] == "gain":
        gain()
    elif sys.argv[1] == "sim":
        sim(sys.argv[2])
    elif sys.argv[1] == "rates":
        from multiprocessing import Pool
        cases = [(c, 1.) for c in rate_cases(14)]
        cases += [((1., 20., 1.5, .5, .5, 20.), 1.), ((1., 20., 1.5, .5, .5, 20.), 4.)]
        with Pool(4) as pool:
            for (c, factor), s in pool.imap(rates, cases):
                print("(ga,de,mu1,mu2,mu3,x*/z*) =", c, "" if factor == 1 else f"CONTROL, return term times {factor}:", "s =", s, flush=True)
    else:
        from multiprocessing import Pool
        rng = np.random.default_rng(5)
        cases = [(tuple(np.exp(rng.normal(0, 1.2, 5)).round(3)), 1.) for _ in range(10)] + [((1, .1, .1, 10, 10), 1.)]
        cases += [((1, .1, .1, 10, 10), 5.), ((1, 1, .1, .3, 1), 20.)]
        with Pool(4) as pool:
            for (c, corr), s in pool.imap(storage, cases):
                print("(ga,de,mu,d,ga x*/z*) =", tuple(map(float, c)), "" if corr == 1 else f"CONTROL, supply term times {corr}:", "s =", s, flush=True)
