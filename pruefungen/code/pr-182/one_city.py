"""Independent check of PR 182, one city.  Own equations and code, nothing imported from the checked folder.

State (x, ln y, z, v):  x' = de z + dv v - nu x - be x y,  y' = be x y - ga y,  z' = ga y - de z,  v' = nu x - dv v.
Peaks and troughs are located where x crosses ga/be (bisection), not on a time grid.
"""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
Y = 365.25
rng = np.random.default_rng(182)


def model(R0, days, imm, nu=0., immv=None):
    ga, de = 1 / days, 1 / imm
    dv = de if immv is None else 1 / immv
    be = R0 * ga
    x = 1 / R0
    y = (1 - x - nu * x / dv) / (1 + ga / de)
    eq = np.array([x, y, ga * y / de, nu * x / dv])
    J = np.array([[-nu - be * y, -be * x, de, dv], [be * y, 0, 0, 0], [0, ga, -de, 0], [nu, 0, 0, -dv]])
    e = np.linalg.eigvals(J)
    e = np.delete(e, np.argmin(abs(e)))           # x+y+z+v = 1 gives one zero eigenvalue
    return (ga, de, dv, be, nu), eq, e


def run(par, u0, T, rtol=1e-10):
    ga, de, dv, be, nu = par

    def f(t, u):
        x, l, z, v = u
        y = np.exp(l)
        return [de * z + dv * v - nu * x - be * x * y, be * x - ga, ga * y - de * z, nu * x - dv * v]
    s = solve_ivp(f, (0, T), u0, "LSODA", rtol=rtol, atol=1e-13, dense_output=True)
    g = be * s.y[0] - ga
    out = {}
    for k in np.where(g[:-1] * g[1:] < 0)[0]:
        t0, t1 = s.t[k], s.t[k + 1]
        for _ in range(60):
            m = (t0 + t1) / 2
            t0, t1 = (m, t1) if (be * s.sol(m)[0] - ga) * g[k] > 0 else (t0, m)
        out.setdefault(g[k] > 0, []).append((t0, np.exp(s.sol(t0)[1])))
    h = lambda q: tuple(np.array(out.get(q, [])).reshape(-1, 2).T)
    return s, h(True), h(False)           # peaks (x falls through ga/be), troughs


def outbreak(i0=1e-6):
    return [1 - i0, np.log(i0), 0., 0.]


def rest(s, ystar, T, tol=.2):
    t = np.linspace(0, T, 400001)
    bad = np.where(abs(np.exp(s.sol(t)[1]) / ystar - 1) > tol)[0]
    return t[bad[-1]] / Y


if __name__ == "__main__":
    print("== identities (sympy)")
    x, y, z, de, ga, nu, be, l = sp.symbols("x y z delta gamma nu beta lambda", positive=True)
    xs = ga / be
    R0 = be / ga
    f = ga * (de * (R0 - 1) - nu) / (ga + de)
    ys = f / be
    X, Yd = de * (1 - x - y) - nu * x - be * x * y, be * x * y - ga * y
    print("equilibrium residuals", sp.simplify(X.subs({x: xs, y: ys})), sp.simplify(Yd.subs({x: xs, y: ys})))
    J = sp.Matrix([X, Yd]).jacobian([x, y]).subs({x: xs, y: ys})
    print("char. poly minus claimed", sp.simplify((l * sp.eye(2) - J).det() - (l ** 2 + (de + nu + f) * l + f * (ga + de))))
    W = (x - xs) ** 2 / 2 + (de + ga) / be * ys * (y / ys - 1 - sp.log(y / ys))
    print("W' + (de+nu+be y) u^2 =", sp.simplify(W.diff(x) * X + W.diff(y) * Yd + (de + nu + be * y) * (x - xs) ** 2))
    a, n, r = sp.symbols("a n r", positive=True)       # Nill: a = c = de/ga, b = a + n
    print("Nill (4.4) minus (1):", sp.simplify((r * a + a * (a + n)) / (1 + a) - (a + n + (a * (r - 1) - n) / (1 + a))))

    print("\n== table of section 5")
    print("%-14s %4s %6s %6s %6s %3s %5s %7s  %-26s %s" % ("case", "q", "doses", "half", "per", "n", "rest", "equil%", "peaks %", "lowest per million"))
    for nm, R, d, im in (("9 months", 8.2, 7, .75 * Y), ("3.2 years", 8.2, 7, 3.2 * Y), ("R0=3, 1 y", 3, 7, Y), ("flu-like", 1.28, 4.8, 7 * Y)):
        for q in (0, .5, .9):
            v = q * (R - 1) / im
            par, eq, e = model(R, d, im, v)
            o = e[abs(e.imag) > 0]
            T = 140 * Y if d < 5 else 40 * Y
            s, P, L = run(par, outbreak(), T)
            print("%-14s %4.1f %6.1f %6.1f %6.0f %3d %5.2f %7.3f  %-26s %.2g" % (nm, q, 100 * v * eq[0] * Y, -np.log(2) / o.real.max(), 2 * np.pi / abs(o.imag).max(),
                  (P[1][1:] > 1.2 * eq[1]).sum(), rest(s, eq[1], T), 100 * eq[1], " ".join("%.3g" % (100 * p) for p in P[1][:3]), 1e6 * L[1].min()))

    print("\n== vaccine protection of other duration, R0=8.2, 3.2 years: ALL modes.  half-lives in days, start 1 infected per million, vaccination from day 0")
    for fac in (.5, 1, 2, 5):
        for q in (.25, .5, .75):
            im = 3.2 * Y
            par, eq, e = model(8.2, 7, im, q * 7.2 / (im * fac), im * fac)
            o = e[abs(e.imag) > 0]
            re = e[(e.imag == 0) & (abs(e.real) < 5e-2)]
            T = 150 * Y
            s, P, L = run(par, outbreak(), T)
            print("vaccine x%.1f q=%.2f swinging mode %5.0f, real mode %5.0f; rest(20%%) %5.2f y, rest(5%%) %5.2f y; low %.1g per million; y/y* at 10 years %.3f"
                  % (fac, q, -np.log(2) / o.real.max(), -np.log(2) / re.real.max(), rest(s, eq[1], T), rest(s, eq[1], T, .05), 1e6 * L[1].min(), np.exp(s.sol(10 * Y)[1]) / eq[1]))

    print("\n== theorem 1, random starts far from the equilibrium (vaccine protection equal), events, successive peaks and troughs")
    np_, nt, bad = 0, 0, 0
    for _ in range(700):
        R, d, im = rng.uniform(1.05, 15), rng.uniform(2, 20), 10 ** rng.uniform(1.5, 3.7)
        par, eq, e = model(R, d, im, rng.choice([0, 1]) * rng.uniform(0, .97) * (R - 1) / im)
        i0 = 10 ** rng.uniform(-8, -.05)
        x0 = (1 - i0) * rng.choice([rng.random(), 1, 1e-3])
        w = rng.random()
        s, P, L = run(par, [x0, np.log(i0), (1 - i0 - x0) * w, (1 - i0 - x0) * (1 - w)], 15 * im + 1000)
        p, t = P[1][P[1] > eq[1] * (1 + 1e-5)], L[1][L[1] < eq[1] * (1 - 1e-5)]
        bad += (np.diff(p) >= 0).sum() + (np.diff(t) <= 0).sum() + (P[1] < eq[1] * (1 - 1e-6)).sum() + (L[1] > eq[1] * (1 + 1e-6)).sum()
        np_ += max(len(p) - 1, 0)
        nt += max(len(t) - 1, 0)
    print("peak pairs %d, trough pairs %d, violations %d" % (np_, nt, bad))

    print("\n== does vaccination lower the waves?  same random start with and without (equal protection): highest later peak, k-th peak")
    hi = hi2 = tot = 0
    ex = None
    for _ in range(700):
        R, d, im = rng.uniform(1.3, 9), rng.uniform(3, 14), 10 ** rng.uniform(1.8, 3.4)
        nu = rng.uniform(.05, .9) * (R - 1) / im
        i0 = 10 ** rng.uniform(-6, -1)
        x0 = (1 - i0) * rng.random()
        u = [x0, np.log(i0), 1 - i0 - x0, 0.]
        P = [run(model(R, d, im, k)[0], u, 6 * im + 2000)[1][1] for k in (0, nu)]
        if min(map(len, P)) < 2:
            continue
        tot += 1
        if P[1][0] > P[0][0] * 1.001:
            hi += 1
            if ex is None or P[1][0] / P[0][0] > ex[0]:
                ex = (P[1][0] / P[0][0], R, d, im, nu * im / (R - 1), x0, i0, 100 * P[0][0], 100 * P[1][0])
        hi2 += P[1][1] > P[0][1] * 1.001
    print("starts %d: first peak higher with vaccination %d, second peak higher %d; worst (ratio,R0,days,imm,q,x0,i0,peak0,peak1)" % (tot, hi, hi2), ex and np.round(ex, 5))
