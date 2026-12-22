"""Check of PR 52, remaining statements.  Hints in floating point; hits are confirmed with 40 digits where it matters.
  python3 weitere.py typII     Theorem 1: V' for networks of type II with 2 or 3 severities, g and G_i saturating
  python3 weitere.py paths     Theorem 1: trajectories incl. infinite slope y^p, plateaus, R0 > 1 and R0 <= 1
  python3 weitere.py eigen     Theorems 3, 4 (b), 5 (a): hill climbing on the largest real part inside the hypotheses
  python3 weitere.py city      Theorem 2 (a): one city under (C), g also falling
  python3 weitere.py X         criterion (X): own evaluation, interval of kappa for each f and x*
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp


def typII(control=False):
    rng = np.random.default_rng(11)
    bad = nets = 0
    worst = -np.inf
    lu = lambda lo=-1.5, hi=1.5: 10 ** rng.uniform(lo, hi)
    while nets < 1500:
        n = int(rng.integers(1, 4))
        C = []
        while len(C) < n:
            K = int(rng.integers(2, 4))
            r = np.sort(10 ** rng.uniform(-1.5, 1.5, K))
            m = rng.dirichlet(np.ones(K))
            de, mu = lu(), rng.choice([0, 1]) * lu()
            if (np.diff(r) < 1e-3 * r[1:]).any():
                continue
            P_ok = de <= r[0] or (de < r[1] and (m * r / (de - r)).sum() > 0)
            if P_ok == control:
                continue
            # f(P) = 1 - de sum m/(P - r) = 0
            pol = np.poly(r)
            for k in range(K):
                pol = np.polysub(pol, de * m[k] * np.poly(np.delete(r, k)))
            P = np.sort(np.roots(pol).real)
            C.append(dict(K=K, r=r, m=m, de=de, mu=mu, P=P, two=rng.random(K) < .5, tr=10 ** rng.uniform(-1, 1, K)))
        # stages: each severity has one stage, or two in a chain (transfer rate tr)
        idx = [(i, k, s) for i, c in enumerate(C) for k in range(c["K"]) for s in range(1 + c["two"][k])]
        M = len(idx)
        T = np.zeros((M, M)); R = np.zeros(M); b = np.zeros(M); own = np.array([i for i, _, _ in idx]); sev = np.array([k for _, k, _ in idx])
        for a, (i, k, s) in enumerate(idx):
            c = C[i]
            R[a] = c["r"][k] + c["mu"]
            if s == 0:
                b[a] = c["m"][k]
                if c["two"][k]:
                    R[a] += c["tr"][k]; T[a, a + 1] = c["tr"][k]
        kk = np.linalg.solve(np.diag(R) - T.T, b)
        de, mu = np.array([c["de"] for c in C]), np.array([c["mu"] for c in C])
        rho = np.array([C[i]["r"][k] for i, k, _ in idx])
        zk = np.array([(rho * kk)[own == i].sum() for i in range(n)]) / (de + mu)
        TT = np.array([kk[own == i].sum() for i in range(n)]) + zk
        J = rng.uniform(.02, .98, n) / TT
        X, I, Z = 1 - J * TT, kk * J[own], zk * J
        sh = rng.random((n, M)) ** 2 * (rng.random((n, M)) < .6)
        for i in range(n):
            sh[i, np.flatnonzero(own == (i + 1) % n)[0]] += .1
        sh /= sh.sum(1, keepdims=True)
        A = np.array([[sh[i, own == j].sum() for j in range(n)] for i in range(n)])
        L = A.T - np.eye(n); L[-1] = 1
        B = np.linalg.solve(L, np.r_[np.zeros(n - 1), 1])
        Qa = B @ sh
        Fl = R * I
        v = np.linalg.solve(np.eye(M) - (T * I[:, None] / Fl[None, :]), Qa)        # pi_{q<-p} = t_pq I_p/F_q
        cg, co = 10 ** rng.uniform(-1, 3, (n, M)) * (rng.random((n, M)) < .7), 10 ** rng.uniform(-1, 1, n) * (rng.random(n) < .4)
        S = 400
        def states():
            out = []
            for i in range(n):
                e = np.r_[X[i], I[own == i], Z[i]]
                w = np.exp(10 ** rng.uniform(-2, 1, (S, 1)) * rng.normal(size=(S, len(e)))) * e
                out.append(w / w.sum(1, keepdims=True))
            return out
        st = states()
        Is = np.concatenate([w[:, 1:-1] for w in st], 1); x = np.stack([w[:, 0] for w in st], 1); z = np.stack([w[:, -1] for w in st], 1)
        e = Is / I
        r_ = e * (1 + cg[:, None, :] * I) / (1 + cg[:, None, :] * Is[None])         # n x S x M
        ph = np.einsum("im,ism->si", sh, r_); ph = ph * (1 + co) / (1 + co * ph)
        inc = J * x / X * ph
        dx = mu * (1 - x) + de * z - inc
        dI = b * inc[:, own] + Is @ T - R * Is
        dz = np.stack([(rho * Is)[:, own == i].sum(1) for i in range(n)], 1) - (de + mu) * z
        parts = [(B / J * (1 - X / x) * dx), (v / Fl * (1 - I / Is) * dI)]
        good = np.ones(S, bool)
        for i, c in enumerate(C):
            D = B[i] / J[i] * de[i] * Z[i]
            Ak = np.stack([Is[:, (own == i) & (sev == k)].sum(1) for k in range(c["K"])], 1)
            dA = np.stack([dI[:, (own == i) & (sev == k)].sum(1) for k in range(c["K"])], 1)
            Ae = np.array([I[(own == i) & (sev == k)].sum() for k in range(c["K"])])
            lam_sum = 0
            for P in c["P"]:
                f = 1 - de[i] / (P - c["r"])
                fac = P / (P - de[i])
                l, dl, ls = fac * (Ak @ f + z[:, i]), fac * (dA @ f + dz[:, i]), fac * (Ae @ f + Z[i])
                Sl = (c["m"] / (P - c["r"]) ** 2).sum()
                lam = (P - de[i]) / (de[i] ** 2 * Sl * P) * ls / Z[i]
                lam_sum += lam
                nl = l / ls
                good &= nl > 0
                parts.append((D * lam * (1 - X[i]) / (P + mu[i]) * (1 - 1 / nl) * dl / ls)[:, None])
            assert abs(lam_sum - 1) < 1e-5
        if not good.any():
            continue
        tot = sum(p.sum(1) for p in parts) / sum(np.abs(p).sum(1) for p in parts)
        q = tot[good].max(); nets += 1; bad += q > 1e-8; worst = max(worst, q)
    print(f"type II, 2-3 severities, (P) {'violated (control)' if control else 'holds'}: V' > 0 in {bad} of {nets} networks, largest V'/scale {worst:.1e}", flush=True)


def paths():
    rng = np.random.default_rng(12)
    res = {}
    for t in range(900):
        n = int(rng.integers(1, 5))
        ga, de = 10 ** rng.uniform(-1, 1, (2, n)); mu = rng.choice([0, 1]) * 10 ** rng.uniform(-1.5, 0, n)
        W = 10 ** rng.uniform(-1, 1, (n, n)) * (rng.random((n, n)) < .5)
        W[np.arange(n), (np.arange(n) + 1) % n] += .2
        kind = ["power", "plateau", "low"][t % 3]
        if kind == "power":
            p = rng.uniform(.2, .95, n); g = lambda y: y ** p
        else:
            c = 10 ** rng.uniform(-2, 0, n); g = lambda y: np.minimum(y, c)
        r0 = np.abs(np.linalg.eigvals(W / (ga + mu))).max() if kind != "power" else np.inf
        if kind == "plateau": W *= rng.uniform(1.2, 8) / r0
        if kind == "low": W *= rng.uniform(.3, .97) / r0
        def F(t, L):
            y, z = np.exp(L[:n]), L[n:]; x = 1 - y - z
            inc = x * (W @ g(y))
            return np.r_[inc / y - ga - mu, ga * y - (de + mu) * z]
        ends = []
        gone = lambda t, L: L[:n].max() + 16        # every y below 1e-7
        gone.terminal = kind == "low"
        for _ in range(2):
            s = rng.dirichlet([1, .1, 1], n)
            y0 = np.maximum(s[:, 1], 1e-9 if kind != "low" else 1e-3)
            sol = solve_ivp(F, (0, 1500 if kind != "low" else 40000), np.r_[np.log(y0), np.minimum(s[:, 2], 1 - y0)], method="LSODA", rtol=1e-8, atol=1e-10, events=gone)
            ends.append(np.r_[np.exp(sol.y[:n, -1]), sol.y[n:, -1]])
            y, z = ends[-1][:n], ends[-1][n:]
        inc = (1 - y - z) * (W @ g(y))
        resid = np.abs(inc / y - ga - mu).max()
        ok = (max(np.abs(ends[0] / ends[1] - 1).max(), resid) < 1e-4) if kind != "low" else max(e[:n].max() for e in ends) < 1e-6
        a, b = res.get(kind, (0, 0)); res[kind] = (a + ok, b + 1)
    print("trajectories: two random starts end in the same positive equilibrium (power, plateau with R0 > 1), or infection dies out (R0 < 1):", res)


def confirm(u, n):
    """largest real part for mode 4b/5a with 60 digits"""
    import mpmath as mp
    mp.mp.dps = 60
    U = [mp.mpf(float(t)) for t in u]
    a, m2, m3, g, dl = [[mp.exp(U[k * n + i]) for i in range(n)] for k in range(5)]
    A = mp.zeros(3 * n)
    for i in range(n):
        r, d = m2[i] + g[i], m3[i] + dl[i]
        q = 1 - dl[i] * g[i] / (d * r)
        J = a[i] / (1 + mp.exp(-U[5 * n + i])) / q
        x = 1 - J * q / a[i]
        ef = mp.exp(U[6 * n + 2 * n * n + i])
        sh = [mp.exp(U[6 * n + i * n + j]) for j in range(n)]
        A[i, i] = -a[i] - J * ef / x; A[n + i, i] = J * ef / x; A[i, 2 * n + i] = dl[i]
        A[2 * n + i, n + i] = g[i]; A[2 * n + i, 2 * n + i] = -d; A[n + i, n + i] = -r
        for j in range(n):
            rj = m2[j] + g[j]
            yj = a[j] / (1 + mp.exp(-U[5 * n + j])) / (1 - dl[j] * g[j] / ((m3[j] + dl[j]) * rj)) / rj
            t = J * sh[j] / sum(sh) * abs(mp.tanh(U[6 * n + n * n + i * n + j])) / yj
            A[i, n + j] -= t; A[n + i, n + j] += t
    return max(mp.re(t) for t in mp.eig(A, left=False, right=False))


def eigen():
    rng = np.random.default_rng(13)

    def mats(u, n, mode):
        a, m2, m3, g, dl = np.exp(u[:5 * n]).reshape(5, n)
        if mode == "3":
            m2 = m3 = a
        r, d = m2 + g, m3 + dl
        k = 5 * n
        J = 1 / (1 + np.exp(-u[k:k + n])) * a / (1 - dl * g / (d * r)); k += n
        y = J / r; z = g * y / d; x = np.maximum(1 - J * (1 - dl * g / (d * r)) / a, 1e-300)
        sh = np.exp(u[k:k + n * n]).reshape(n, n); sh = sh / sh.sum(1, keepdims=True); k += n * n
        e = np.tanh(u[k:k + n * n]).reshape(n, n); k += n * n
        if mode == "3":
            e = e / (1 - y); ef = np.ones(n)
        else:
            e = np.abs(e); ef = np.exp(u[k:k + n])
        if mode == "control":
            e = 1.5 * e
        Jx, Jy = np.diag(J * ef / x), J[:, None] * sh * e / y
        O = np.zeros((n, n))
        A = np.block([[-np.diag(a) - Jx, -Jy, np.diag(dl)], [Jx, Jy - np.diag(r), O], [O, np.diag(g), -np.diag(d)]])
        return A
    for mode in ("3", "4b/5a", "control"):
        best = -np.inf; pos = 0; runs = 40
        for _ in range(runs):
            n = int(rng.integers(1, 4)); dim = 5 * n + n + 2 * n * n + n
            f = lambda u: (lambda A: np.linalg.eigvals(A).real.max() / np.abs(np.diag(A)).min())(mats(u, n, mode))
            u = rng.normal(size=dim) * 1.5; cur = f(u); s = .5
            for _ in range(2500):
                w = np.clip(u + s * rng.normal(size=dim) * (rng.random(dim) < .3), -7, 7); q = f(w)
                if q > cur: u, cur, s = w, q, min(1, s * 1.3)
                else: s = max(.01, s * .97)
            hit = cur > 1e-7
            if hit and mode == "4b/5a":              # rounding: entries differ by up to 16 orders of magnitude
                exact = float(confirm(u, n))
                print(f"   float gave {cur:.1e}, with 60 digits the largest real part is {exact:.2e}")
                hit, cur = exact > 0, min(cur, exact)
            best = max(best, cur); pos += hit
        print(f"local stability, theorem {mode}: positive real part in {pos} of {runs} climbs, largest real part/smallest diagonal {best:.1e}", flush=True)


def city():
    rng = np.random.default_rng(14)
    ok = runs = fall = 0
    ygrid = np.linspace(1e-3, .999, 999)
    while runs < 700:
        # (1-y) g/y = q(y) decreasing: q = exp(-int positive); steep steps make g fall, flat parts give the limit e = 1/(1-y)
        c, s, A = rng.uniform(.05, .9, 3), 10 ** rng.uniform(-2, -.5, 3), 10 ** rng.uniform(-1, .8, 3) * (rng.random(3) < .7)
        q = lambda y: np.exp(-(A / (1 + np.exp(-(y - c) / s))).sum())
        g = lambda y: q(y) * y / (1 - y)
        gv = np.array([g(y) for y in ygrid]); fall += bool((np.diff(gv) < 0).any())
        ga, de = 10 ** rng.uniform(-1.5, 1.5, 2); mu = rng.choice([0, 1]) * 10 ** rng.uniform(-2, .5)
        T = 1 + ga / (de + mu); ys = rng.uniform(.02, .98) / T; W = (ga + mu) * ys / ((1 - T * ys) * g(ys))
        s0 = rng.dirichlet([1, .3, 1])
        def F(t, L):
            y, z = np.exp(L[0]), L[1]
            return [(1 - y - z) * W * g(y) / y - ga - mu, ga * y - (de + mu) * z]
        gp = (g(ys + 1e-6) - g(ys - 1e-6)) / 2e-6; r = ga + mu; e = ys * gp / g(ys); f0 = r * ys / (1 - T * ys)
        rate = -np.linalg.eigvals([[-(de + mu) - f0, -de - r * e], [f0, r * (e - 1)]]).real.max()
        assert rate > 0
        sol = solve_ivp(F, (0, 3000 + 60 / rate), [np.log(s0[1]), s0[2]], method="LSODA", rtol=1e-9, atol=1e-11)
        runs += 1; ok += abs(np.exp(sol.y[0, -1]) / ys - 1) < 1e-4
    print(f"one city under (C): {ok} of {runs} runs reach the equilibrium; g not monotone in {fall} of them")


def X():
    fam = {f"x^{a}": (lambda x, a=a: x ** a) for a in (.1, .3, .5, 1, 2, 5)}
    fam |= {f"x/(1+{c}x)": (lambda x, c=c: x / (1 + c * x)) for c in (1, 3, 5, 10)}
    fam |= {f"1-exp(-{c}x)": (lambda x, c=c: -np.expm1(-c * x)) for c in (1, 2, 3)}
    x = np.concatenate([np.linspace(0, 1, 6001)[1:], 10 ** np.linspace(-10, -3, 300)])
    grid = np.concatenate([10 ** np.linspace(-7, 7, 700), 1 + np.linspace(-.05, .05, 60)])
    Xs = (.02, .1, .3, .5, .7, .9, .98, .998)
    print("f".ljust(12), *(str(t).rjust(15) for t in Xs))
    for name, f in fam.items():
        out = []
        for s in Xs:
            w = f(s) / f(x); lo, hi = 0, np.inf
            for u in grid:
                a = -np.log(w) + u * (w - 1); b = (1 - 1 / u) * ((1 - s) * (u - 1) + x - s)
                i, j = b > 1e-9, b < -1e-9
                if i.any(): lo = max(lo, (-a[i] / b[i]).max())
                if j.any(): hi = min(hi, (a[j] / -b[j]).min())
            out.append(f"[{lo:.3f},{hi:.3f}]" if lo <= hi * (1 + 1e-6) else "none")
        print(name.ljust(12), *(o.rjust(15) for o in out), flush=True)


if sys.argv[1] == "typII":
    typII(); typII(True)
else:
    globals()[sys.argv[1]]()
