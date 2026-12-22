"""Check of PR 52, Theorem 5 (b): own code, written from the statement.

  python3 satz5_check.py E       inequality E >= 0 in the original variables (rates, x, y, z), float search with local
                                 minimisation, sign decided with 50 digits
  python3 satz5_check.py V       V' of networks from the vector field: (T) or (T') in every city, and with both violated in
                                 every city, there separately for the function of case (T) and for that of case (T')
  python3 satz5_check.py S       trajectories, (T) and (T') violated everywhere, extreme rates
  python3 satz5_check.py X       explicit rational one-city states with V' > 0 where (T) and (T') are violated
"""
import sys
import mpmath as mp
import numpy as np

mp.mp.dps = 50


def geom(a, p, q, g, dl, J):
    r, d = a + p + g, a + q + dl
    y = J / r
    z = g * y / d
    x = (a - J + dl * z) / a
    return x, y, z


def rates(rng, m, w=2.):
    a, g, dl, p, q = 10 ** rng.uniform(-w, w, (5, m))
    p, q = p * (rng.random(m) < .85), q * (rng.random(m) < .85)
    return a, p, q, g, dl


def lamT(a, p, q, g, dl):
    return (q + dl * p / (g + p)) / a


def make_T(rng, par):
    """shrink p and q until (T) holds, mostly with equality"""
    a, p, q, g, dl = par
    k = lamT(*par)
    q = q / np.maximum(1, k)
    rest = np.maximum((np.where(k > 1, 1., k) * a - q) / dl, 0)   # = p/(g+p) wanted
    rest = np.minimum(rest, .9999)
    p = np.where(k > 1, g * rest / (1 - rest), p)
    return a, p, q, g, dl


def wprime(kind, par, eq, x, y, z, lib=np):
    a, p, q, g, dl = par
    xs, ys, zs = eq
    c = 1 + p / g
    eps = c * (q + dl) - dl
    N = xs + ys + c * zs
    n = x + y + c * z
    dz = g * y - (a + q + dl) * z
    dn = a * (1 - n) - eps * z
    u = z / zs
    if kind == "T":
        phi = np.where(u <= 1, 1 - 1 / u, u - 1) if lib is np else (1 - 1 / u if u <= 1 else u - 1)
        return dl * zs / (g * N) * phi * dz + (dl / eps * lib.log(n / N) * dn)
    return dl / (g * xs) * (z - zs) * dz + dl / (eps * xs) * (n - N) * dn


def need(kind, par, eq, x, y, z, lib=np, full=True):
    """D[ln s - u + u/s] + a[h(1/s) + x* h(s)] - W'  (full), without the a part otherwise"""
    a, dl = par[0], par[4]
    s, u = x / eq[0], z / eq[2]
    t = dl * eq[2] * (lib.log(s) - u + u / s) - wprime(kind, par, eq, x, y, z, lib)
    if full:
        t = t + a * (1 / s - 1 + lib.log(s) + eq[0] * (s - 1 - lib.log(s)))
    return t


def exact_sign(kind, par, J, st, full):
    par = [mp.mpf(float(t)) for t in par]
    eq = geom(*par, mp.mpf(float(J)))
    return float(need(kind, par, eq, *[mp.mpf(float(t)) for t in st], lib=mp, full=full) / (par[4] * eq[2]))


def start(rng, m, mode):
    par = rates(rng, m)
    if mode == "T":
        par = make_T(rng, par)
    a, p, q, g, dl = par
    J = rng.random(m) ** rng.choice([.05, 1, 3], m) * a / (1 - dl * g / ((a + p + g) * (a + q + dl)))
    J *= .9999
    eq = np.array(geom(*par, J))
    sc = 10 ** rng.uniform(-3, 1, m)
    st = eq * np.exp(sc * rng.normal(size=(3, m)))
    n = st[0] + st[1] + (1 + p / g) * st[2]
    st = st / np.maximum(1, n)                       # n <= 1 on every limit set
    return np.array(par), J, st


def E():
    rng = np.random.default_rng(1)
    m = 200000
    for mode in ("T", "any"):
        for full in (False, True):
            par, J, st = start(rng, m, mode)
            if mode == "any":                        # control: (T) clearly violated
                k = lamT(*par) > 3
                par, J, st = par[:, k], J[k], st[:, k]
            ok = ((1 + par[1] / par[3]) * (par[2] + par[4]) - par[4]) > 1e-9 * par[4]
            par, J, st = par[:, ok], J[ok], st[:, ok]

            def val(par, J, st):
                eq = np.array(geom(*par, J))
                x, y, z = st
                s, u = x / eq[0], z / eq[2]
                scale = par[4] * eq[2] * (np.abs(np.log(s)) + u + u / s) + np.abs(wprime("T", par, eq, x, y, z))
                return need("T", par, eq, x, y, z, full=full) / scale
            f = val(par, J, st)
            sig = np.full(len(J), .5)
            for _ in range(250):                     # minimise over the state, rates stay fixed
                st2 = st * np.exp(sig * rng.normal(size=st.shape))
                n = st2[0] + st2[1] + (1 + par[1] / par[3]) * st2[2]
                st2 = st2 / np.maximum(1, n)
                f2 = val(par, J, st2)
                b = f2 < f
                st[:, b], f[b] = st2[:, b], f2[b]
                sig = np.where(b, sig * 1.3, np.maximum(sig * .93, 1e-4)).clip(None, 2)
            worst = np.argsort(f)[:300]
            neg = sum(exact_sign("T", par[:, i], J[i], st[:, i], full) < 0 for i in worst)
            print(f"case {mode:3s} {'with' if full else 'without'} the a part: {len(J)} cities x 250 steps, smallest value/scale "
                  f"{f.min():.2e}, float < -1e-9: {(f < -1e-9).sum()}, of the 300 lowest negative with 50 digits: {neg}", flush=True)


def V():
    rng = np.random.default_rng(2)
    sat = [lambda t, c: t / (1 + c * t), lambda t, c: np.minimum(t, 1 / (1 + c)), lambda t, c: -np.expm1(-c * t),
           lambda t, c: t]
    for label in ("(T) in every city, function of case (T)", "violated, function of case (T)", "violated, function of case (T')",
                  "(T') in every city, (T) in none, function of case (T')"):
        used = bad = 0
        worst = -np.inf
        while used < 3000:
            n = int(rng.integers(1, 4))
            par = rates(rng, n)
            viol = label.startswith("viol")
            only = label.startswith("(T')")
            if not viol and not only:
                par = make_T(rng, par)
            a, p, q, g, dl = par
            eps = (1 + p / g) * (q + dl) - dl
            if (eps < 1e-9 * dl).any():
                continue
            J = rng.random(n) * a / (1 - dl * g / ((a + p + g) * (a + q + dl)))
            eq = geom(*par, J)
            T = lamT(*par) <= 1 + 1e-12
            T1 = a * eq[0] >= dl * eq[2]
            if viol and (T | T1).any():
                continue
            if only and (T | ~T1).any():
                continue
            if not viol and not only:
                assert T.all()
            used += 1
            sh = rng.random((n, n)) ** 2 + .01
            sh /= sh.sum(1, keepdims=True)
            w, vv = np.linalg.eig(sh.T)
            B = np.abs(np.real(vv[:, np.argmax(w.real)]))
            kinds, cc = rng.integers(0, 4, (n, n)), 10 ** rng.uniform(-1, 3, (n, n))

            def vd(st):
                x, y, z = st[:, 0], st[:, 1], st[:, 2]
                F = np.zeros_like(x)
                for i in range(n):
                    for j in range(n):
                        G = sat[kinds[i, j]]
                        F[:, i] += sh[i, j] * G(y[:, j], cc[i, j]) / G(eq[1][j], cc[i, j])
                inc = J * x / eq[0] * F
                dx, dy = a * (1 - x) - inc + dl * z, inc - (a + p + g) * y
                kind = "T'" if label.endswith("(T')") else "T"
                parts = [(1 - eq[0] / x) * dx, (1 - eq[1] / y) * dy, wprime(kind, par, eq, x, y, z)]
                return (B / J * sum(parts)).sum(1) / (B / J * sum(np.abs(t) for t in parts)).sum(1)

            def clip(st):
                return st / np.maximum(1, st[:, 0] + st[:, 1] + (1 + p / g) * st[:, 2])[:, None]
            e = np.array(eq)
            st = clip(e * np.exp(10 ** rng.uniform(-2, 1, (200, 1, 1)) * rng.normal(size=(200, 3, n))))
            f = vd(st)
            for k in range(25):                      # climb
                top = np.argsort(-f)[:40]
                new = clip(np.repeat(st[top], 5, 0) * np.exp(10 ** rng.uniform(-2, .3, (200, 1, 1)) * rng.normal(size=(200, 3, n))))
                fn = vd(new)
                st, f = np.concatenate([st[top], new]), np.concatenate([f[top], fn])
            worst = max(worst, f.max())
            bad += f.max() > 1e-9
        print(f"{label}: V' > 0 in {bad} of {used} networks, largest V'/scale {worst:.2e}", flush=True)


def S():
    from scipy.integrate import solve_ivp
    rng = np.random.default_rng(3)
    used = ok = far = 0
    while used < 400:
        n = int(rng.integers(1, 4))
        a, p, q, g, dl = rates(rng, n, 1.5)
        a = a / 30
        par = (a, p, q, g, dl)
        J = rng.uniform(.02, .98, n) * a / (1 - dl * g / ((a + p + g) * (a + q + dl)))
        eq = geom(*par, J)
        if (lamT(*par) <= 1).any() or (a * eq[0] >= dl * eq[2]).any():
            continue
        used += 1
        sh = rng.random((n, n)) ** 2 + .01
        sh /= sh.sum(1, keepdims=True)
        c = 10 ** rng.uniform(-1, 1.5, (n, n)) * (rng.random((n, n)) < .5)

        def rhs(t, L):                               # logarithmic variables, otherwise tiny x go negative numerically
            x, y, z = np.exp(L).reshape(3, n)
            F = (sh * (y / (1 + c * y)) / (eq[1] / (1 + c * eq[1]))).sum(1)
            inc = J * x / eq[0] * F
            return np.concatenate([(a * (1 - x) - inc + dl * z) / x, inc / y - (a + p + g), g * y / z - (a + q + dl)])
        s0 = np.log(rng.dirichlet([1, .2, 1], n).T.ravel())
        sol = solve_ivp(rhs, (0, 80 / a.min()), s0, method="LSODA", rtol=1e-8, atol=1e-10)
        d = np.abs(np.exp(sol.y[:, -1]) / np.concatenate(eq) - 1).max()
        ok += bool(sol.success and d < 1e-6)
        far = max(far, d)
    print(f"both violated in every city: {ok} of {used} runs end at the equilibrium (relative distance < 1e-6), "
          f"largest distance {far:.1e}")


def X():
    """explicit one-city states with V' > 0 where (T) and (T') are violated (found by random search), g(y) = y/(1+cy).
    For the function of case (T') V' is rational and computed exactly, for that of case (T) with 50 digits."""
    from fractions import Fraction as Q
    f = lambda s: mp.mpf(s.numerator) / s.denominator
    for kind, par, J, c, mult in (
            ("T", (Q(1, 50), Q(2), Q(0), Q(9), Q(900)), Q(2454759549, 22727755000), Q(0), (Q(217, 1000), Q(195, 2), Q(4734, 1000))),
            ("T'", (Q(1, 1000), Q(1, 10), Q(0), Q(2), Q(20)), None, Q(1000), (Q(147, 10), Q(27, 10), Q(1, 10)))):
        a, p, q, g, dl = par
        T = (1 - dl * g / ((a + p + g) * (a + q + dl))) / a
        J = J or Q(99, 100) / T
        eq = geom(*par, J)
        x, y, z = st = [e * m for e, m in zip(eq, mult)]
        assert lamT(*par) > 1 and a * eq[0] < dl * eq[2] and x + y + (1 + p / g) * z < 1 and eq[0] == 1 - T * J
        inc = J * mult[0] * mult[1] * (1 + c * eq[1]) / (1 + c * y)
        v = (1 - 1 / mult[0]) * (a * (1 - x) - inc + dl * z) + (1 - 1 / mult[1]) * (inc - (a + p + g) * y)
        if kind == "T'":
            v += wprime("T'", par, eq, x, y, z)
            v0 = f(v)
        else:
            v0 = f(v) + wprime("T", [f(s) for s in par], [f(s) for s in eq], f(x), f(y), f(z), mp)
        print(f"function of case ({kind}): V'/J* = {mp.nstr(v0 / f(J), 12)} ({'exact fraction' if kind != 'T' else '50 digits'}),",
              "a, p, q, gamma, delta =", *par, " c =", c, " J* =", J)
        print("   x*, y*, z* =", *eq, "  (x, y, z)/(x*, y*, z*) =", *mult, "  n =", float(x + y + (1 + p / g) * z))


{"E": E, "V": V, "S": S, "X": X}[sys.argv[1]]()
