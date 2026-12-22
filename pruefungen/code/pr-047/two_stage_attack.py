"""Two stages: search for violations of the hand proof.  Own code, nothing imported from the pull request.

Usage: two_stage_attack.py ineq | cases | network | spectrum   [seed]
"""
import sys

import mpmath as mp
import numpy as np
from scipy.optimize import minimize

mp.mp.dps = 60


def F_exact(eq, st):
    """F from the raw flow: (phi - ln phi) - (v - ln v) - U' at the worst phi = v/c, 60 digits."""
    e = [mp.exp(mp.mpf(float(a))) for a in eq]
    q = [mp.exp(mp.mpf(float(a))) for a in st]
    e, q = [a / sum(e) for a in e], [a / sum(q) for a in q]
    X, Y, Z1, Z2 = e
    s, v, u1, u = [a / b for a, b in zip(q, e)]
    M = Z1 + Z2
    th = Y / (1 - X)
    phi = v / (1 + (s - 1) * (1 - th * v))
    dU = [M / (Y + M) * (1 - 1 / s) * (u - s * phi), (1 - 1 / v) * (s * phi - v),
          Y * Z1 / M * (1 - 1 / u1) * (v - u1), Z1 * (1 - 1 / u) * (u1 - u)]
    val = phi - mp.log(phi) - v + mp.log(v) - sum(dU)
    size = sum(abs(a) for a in dU) + abs(phi - 1 - mp.log(phi)) + abs(v - 1 - mp.log(v))
    return val, size


def F_fast(eq, st, weight=1.0):
    """Vectorised F and scale; eq, st: logarithms, last axis x, y, z1, z2."""
    e = np.exp(eq - eq.max(-1, keepdims=True)); e = e / e.sum(-1, keepdims=True)
    q = np.exp(st - st.max(-1, keepdims=True)); q = q / q.sum(-1, keepdims=True)
    X, Y, Z1, Z2 = np.moveaxis(e, -1, 0)
    s, v, u1, u = np.moveaxis(q / e, -1, 0)
    M = Z1 + Z2
    N = Y + M
    lam = M / N
    a = np.log1p((s - 1) * (1 - Y / N * v))
    b = lam * (1 - 1 / s) * u
    c = weight * Z1 * (1 - 1 / u) * (u - u1)
    d = weight * Y * Z1 / M * (1 - 1 / u1) * (u1 - v)
    return a - b + c + d, abs(a) + abs(b) + abs(c) + abs(d)


def ineq(rng):
    worst, suspicious = np.inf, 0
    confirmed = 0
    for width in (0.5, 2, 5, 10):
        for near in (0.01, 0.3, 2, 6, 12):
            eq = rng.normal(0, width, (400_000, 4))
            st = eq + rng.normal(0, near, eq.shape)
            val, size = F_fast(eq, st)
            r = val / size
            i = np.flatnonzero(r < 1e-9)
            for j in i[np.argsort(r[i])][:40]:
                suspicious += 1
                ve, _ = F_exact(eq[j], st[j])
                confirmed += ve <= 0
            worst = min(worst, r[r >= 1e-9].min())
    print(f"random: 8.0 million (equilibrium, state) pairs, log widths up to 10/12; {suspicious} small values "
          f"re-evaluated with 60 digits, violations {confirmed}")
    bad, low, largest = 0, [], 0
    for k in range(400):
        width = rng.choice([1, 3, 6])
        x0 = np.r_[rng.normal(0, width, 4), rng.normal(0, width, 4)]

        def obj(x):
            val, size = F_fast(x[:4], x[4:])
            if not np.isfinite(val) or size < 1e-9:
                return 1.0
            return val / size
        r = minimize(obj, x0, method="Nelder-Mead", options=dict(maxiter=1500, xatol=1e-6, fatol=1e-14, adaptive=True))
        extent = np.ptp(np.r_[r.x[:4] - r.x[0], r.x[4:] - r.x[4]])   # the search may run off to shares like e^-1000
        with mp.workdps(60 + int(3 * extent)):
            ve, se = F_exact(r.x[:4], r.x[4:])
            low.append(ve / se)
        bad += ve <= 0
        largest = max(largest, extent)
    print(f"descent: 400 starts minimising F/scale, log shares down to -{largest:.0f}, smallest value "
          f"{mp.nstr(min(low), 3)} (precision adapted), violations {bad}")
    eq, st = rng.normal(0, 2, (400_000, 4)), rng.normal(0, 2, (400_000, 4))
    for w in (0.25, 0.5, 0.8):
        val, size = F_fast(eq, st, w)
        print(f"positive control, stage weights times {w}: {np.sum(val < -1e-9 * size)} of 400000 violated")


def cases(rng):
    """Every branch of section 3.4 with the bound used there, and that all branches are actually hit."""
    n = 3_000_000
    ln = lambda w: np.exp(rng.normal(0, w, n))
    mix = lambda: np.exp(rng.normal(0, rng.choice([0.05, 0.5, 2, 5], n)))
    y, p = mix(), mix()
    t = np.where(rng.random(n) < 0.6, rng.random(n), mix())
    q = np.where(rng.random(n) < 0.5, rng.random(n), -mix())
    ok = q * t < 1
    y, p, t, q = y[ok], p[ok], t[ok], q[ok]
    ell = np.where(abs(q) < 1e-6, 1 - t + q * (1 - t * t) / 2, (np.log1p(-q * t) - np.log1p(-q)) / q)
    root = np.sqrt(t + p * p / y)
    B = y - 1 - t - 2 * p + 2 * root
    psi, sig, k = t + p, t + y - 1, 1 - t
    eps = ell - k

    def report(name, sel, val, size):
        r = (val / size)[sel]
        print(f"  {name}: {sel.sum()} points, minimum {r.min():.1e}, below -1e-12: {np.sum(r < -1e-12)}")
    one = 1 + y + p + t
    a = (q * (1 - t - y) >= 0) & (q != 0)
    D0 = 1 - (1 - q) * (t + y)
    report("(a) zeta=0: D(L-y)", a, D0 * (ell - y), abs(D0) * (abs(ell) + y))
    Bk = y + t - 3 + 2 * np.sqrt(t + k * k / y)
    lem1 = (t < 1) & (((sig > 0) & (p <= k)) | ((sig < 0) & (p >= k)))
    far = abs(sig) > 1e-4
    report("lemma 1", lem1 & far, B / abs(y - p) - Bk / abs(sig), one / abs(sig))
    report("lemma 2", t < 1, Bk + q * (ell - y), 1 + y + abs(q) * (abs(ell) + y))
    b = q * (1 - psi) > 0
    g = B + ((1 - psi) + q * psi) * (ell - y)
    size = one + abs((1 - psi) + q * psi) * (abs(ell) + y)
    report("(b) t<1, q(eps-sigma)>=0", b & (t < 1) & (q * (eps - sig) >= 0), g, size)
    report("(b) t<1, q(eps-sigma)<0, q>0", b & (t < 1) & (q * (eps - sig) < 0) & (q > 0), g, size)
    report("(b) t<1, q(eps-sigma)<0, q<0", b & (t < 1) & (q * (eps - sig) < 0) & (q < 0), g, size)
    report("(b) t>=1, psi<=2", b & (t >= 1) & (psi <= 2), g - (psi * (sig - 2) + 2 * root), size)
    report("(b) t>=1, psi>2", b & (t >= 1) & (psi > 2), g - (psi * y - 2 * p - 2 + 2 * root), size)
    report("(b) t>=1, psi>2, last bound", b & (t >= 1) & (psi > 2), y - 2 + 2 / np.sqrt(1 + y), one)


def equilibrium(W, g, d):
    """60-digit fixed point: Newton from above on f = W y(f)."""
    n = len(g)
    k = [1 + g[i] * sum(1 / a for a in d[i]) for i in range(n)]
    f = [sum(W[i, j] for j in range(n)) for i in range(n)]
    for _ in range(400):
        J, r = mp.matrix(n, n), mp.matrix(n, 1)
        yy = [f[j] / (g[j] + k[j] * f[j]) for j in range(n)]
        for i in range(n):
            r[i] = f[i] - sum(W[i, j] * yy[j] for j in range(n))
            for j in range(n):
                J[i, j] = int(i == j) - W[i, j] * g[j] / (g[j] + k[j] * f[j]) ** 2
        step = mp.lu_solve(J, r)
        f = [f[i] - step[i] for i in range(n)]
        if max(abs(step[i] / f[i]) for i in range(n)) < mp.mpf(10) ** -45:
            break
    y = [f[j] / (g[j] + k[j] * f[j]) for j in range(n)]
    return f, y


def network(rng):
    """V' straight from the differential equations with 60 digits, very different rates."""
    count = bad = 0
    worst, spread = mp.inf, 0
    for trial in range(120):
        n = int(rng.integers(1, 5))
        width = [1.5, 4, 7][trial % 3]
        W = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                if rng.random() < 0.6 or j == (i + 1) % n:
                    W[i, j] = mp.exp(mp.mpf(rng.normal(0, width)))
        g = [mp.exp(mp.mpf(rng.normal(0, width))) for _ in range(n)]
        d = [[mp.exp(mp.mpf(rng.normal(0, width))) for _ in range(2)] for _ in range(n)]
        A = np.array([[float(W[i, j] / g[i]) for j in range(n)] for i in range(n)])
        r0 = max(abs(np.linalg.eigvals(A)))
        W = W * mp.mpf((1 + 10 ** rng.uniform(-3, 3)) / r0)
        fs, ys = equilibrium(W, g, d)
        xs = [g[i] * ys[i] / fs[i] for i in range(n)]
        zs = [[g[i] * ys[i] / a for a in d[i]] for i in range(n)]
        assert all(abs(xs[i] + ys[i] + sum(zs[i]) - 1) < mp.mpf(10) ** -35 and min(xs[i], ys[i]) > 0 for i in range(n))
        rates = g + [a for r in d for a in r]
        spread = max(spread, max(rates) / min(rates))
        # weights: c_i x_i* W_ij y_j* has equal row and column sums; null vector by elimination
        K = mp.matrix(n + 1, n)
        rhs = mp.matrix(n + 1, 1)
        for j in range(n):
            for i in range(n):
                K[j, i] = W[i, j] * ys[j] / fs[i] - int(i == j)
            K[n, j] = 1
        rhs[n] = 1
        mu = mp.lu_solve(K, rhs)                                 # mu_i = c_i gamma_i y_i*
        assert all(m > 0 for m in mu)
        c = [mu[i] / (g[i] * ys[i]) for i in range(n)]
        for _ in range(60):
            far = rng.choice([0.05, 1, 4, 9])
            st = []
            for i in range(n):
                e = [xs[i], ys[i]] + zs[i]
                a = [e[k] * mp.exp(mp.mpf(rng.normal(0, far))) for k in range(4)]
                st.append([b / sum(a) for b in a])
            tot = size = mp.mpf(0)
            for i in range(n):
                x, y, z1, z2 = st[i]
                force = sum(W[i, j] * st[j][1] for j in range(n))
                dx, dy = d[i][1] * z2 - x * force, x * force - g[i] * y
                dz1, dz2 = g[i] * y - d[i][0] * z1, d[i][0] * z1 - d[i][1] * z2
                M = sum(zs[i])
                parts = [M / (ys[i] + M) * (1 - xs[i] / x) * dx, (1 - ys[i] / y) * dy,
                         ys[i] * zs[i][0] / M * (1 - zs[i][0] / z1) * dz1, zs[i][0] * (1 - zs[i][1] / z2) * dz2]
                tot += c[i] * sum(parts)
                size += c[i] * sum(abs(a) for a in parts)
            count += 1
            bad += tot >= 0
            worst = min(worst, -tot / size)
    print(f"V' in {count} states of 120 networks (1-4 cities), rates spread up to {float(spread):.0e}: "
          f"V' >= 0 in {bad}, smallest -V'/scale {float(worst):.1e}")


def spectrum(rng):
    """Maximise Re(lambda)/|lambda| over all rates and couplings; m = 2 must stay < 0, m = 3 is the control."""
    def value(par, n, m):
        par = np.clip(par, -12, 12)
        W = np.exp(par[:n * n]).reshape(n, n)
        g, d = np.exp(par[n * n:n * n + n]), np.exp(par[n * n + n:]).reshape(n, m)
        r0 = max(abs(np.linalg.eigvals(W / g[:, None])))
        W = W * max(1, 1.002 / r0)
        k = 1 + g * (1 / d).sum(1)
        f = W.sum(1)
        for _ in range(200):
            y = f / (g + k * f)
            new = f - np.linalg.solve(np.eye(n) - W * (g / (g + k * f) ** 2), f - W @ y)
            stop = np.max(abs(new / f - 1)) < 1e-12
            f = new
            if stop:
                break
        y = f / (g + k * f)
        x = g * y / f
        N = n * (m + 1)
        J = np.zeros((N, N))
        for i in range(n):
            r = i * (m + 1)
            J[r, ::m + 1] = x[i] * W[i]
            J[r, r] -= g[i]
            J[r, r:r + m + 1] -= f[i]
            for a in range(m):
                J[r + 1 + a, r + a] = g[i] if a == 0 else d[i, a - 1]
                J[r + 1 + a, r + 1 + a] = -d[i, a]
        e = np.linalg.eigvals(J)
        e = e[abs(e) > 1e-8 * abs(e).max()]
        osc = e[abs(e.imag) > 1e-6 * abs(e)]
        return -(osc.real / abs(osc)).max() if len(osc) else 1.0
    for n, m in ((1, 2), (2, 2), (3, 2), (1, 3), (2, 3)):
        best = -np.inf
        for _ in range(12):
            x0 = np.r_[rng.normal(2, 2, n * n), rng.normal(2, 2, n), rng.normal(-1, 1, n * m)]
            r = minimize(value, x0, args=(n, m), method="Nelder-Mead", options=dict(maxiter=900, adaptive=True))
            best = max(best, -r.fun)
        print(f"{n} cities, {m} stages: largest Re/|lambda| of an oscillating mode {best:.2e}")


if __name__ == "__main__":
    np.seterr(all="ignore")
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 4747)
    {"ineq": ineq, "cases": cases, "network": network, "spectrum": spectrum}[sys.argv[1]](rng)
