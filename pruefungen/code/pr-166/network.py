"""Whole networks in the original rates, births included.  V is coded in closed form from SATZ.md, section 4, 6, 8;
its derivative along the model is taken numerically (central difference, 50 digits), so no formula of the proof is used.
Cities are drawn with kappa <= gamma or delta = 0 (any kappa), both kinds mixed, with the edge cases kappa = gamma,
kappa = 0, nu = 0, mu = 0, a stage that infects nobody.
Usage: network.py lyapunov SEED | network.py simulate SEED"""
import sys
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def draw(rng, n, L):
    """original rates alpha, kappa, gamma, delta, nu, mu, p (newborn vaccination) and contacts, with R0 > 1"""
    ex = lambda k=n: np.exp(rng.uniform(-L, L, k))
    al, ga, de, nu, mu = ex(), ex(), ex(), ex(), ex()
    ka = ga * rng.choice([0, 1, -1], n)
    ka = np.where(ka < 0, ga * rng.random(n), ka)
    nu *= rng.random(n) < 0.7
    mu *= rng.random(n) < 0.5
    p = rng.random(n) * (rng.random(n) < 0.3)
    life = rng.random(n) < 0.4
    de = np.where(life, 0, de)
    ka = np.where(life, ga * np.exp(rng.uniform(-L, L, n)), ka)
    mu = np.where(life & (mu == 0), np.exp(rng.uniform(-L, L, n)), mu)
    W = np.exp(rng.uniform(-3, 3, (n, 2 * n)))
    if n > 1:                                      # sparse but irreducible: keep a directed ring
        ring = np.eye(n)[:, np.r_[n - 1, np.arange(n - 1)]] > 0
        keep = rng.random((n, 2 * n)) < 0.5
        stage = rng.random(n) < 0.5                # which stage carries the ring
        keep[:, :n] |= ring & stage
        keep[:, n:] |= ring & ~stage
        W *= keep
    else:
        W *= [[1, 0], [0, 1], [1, 1]][rng.integers(3)]
    A = mu + nu + de
    X = (mu * (1 - p) + de) / A
    # next generation matrix
    r, g = al + ka + mu, ga + mu
    K = X[:, None] * (W[:, :n] / r + W[:, n:] * al / (r * g))
    W *= (1 + np.exp(rng.uniform(-3, 3))) / np.abs(np.linalg.eigvals(K)).max()
    return dict(n=n, al=al, ka=ka, ga=ga, de=de, nu=nu, mu=mu, p=p, W=W, X=X, A=A, r=r, g=g)


def equilibrium(c):
    """fixed point in the scaled amounts, monotone iteration then Newton in 50 digits"""
    n, M = c["n"], c["W"] * np.tile(c["X"], 2)
    y_a = c["al"] / c["g"]
    K = (M[:, :n] + M[:, n:] * y_a) / c["r"]
    Ti = (1 + c["de"] * (1 + y_a) / c["r"]) / c["A"]
    J = 1 / Ti
    for _ in range(20000):
        J2 = K @ J / (1 + Ti * (K @ J))
        if np.abs(J2 / J - 1).max() < 1e-15:
            break
        J = J2
    return J


def field(c, x, a, y, M):
    f = [mp.fsum(M[i][j] * a[j] + M[i][j + c["n"]] * y[j] for j in range(c["n"])) for i in range(c["n"])]
    J = [x[i] * f[i] for i in range(c["n"])]
    q = c["q"]
    return ([q["A"][i] * (1 - x[i]) - q["de"][i] * (a[i] + y[i]) - J[i] for i in range(c["n"])],
            [J[i] - q["r"][i] * a[i] for i in range(c["n"])],
            [q["al"][i] * a[i] - q["g"][i] * y[i] for i in range(c["n"])])


def prepare(c):
    n = c["n"]
    q = {k: [mp.mpf(float(v)) for v in c[k]] for k in ("al", "ka", "ga", "de", "nu", "mu", "p")}
    q["A"] = [q["mu"][i] + q["nu"][i] + q["de"][i] for i in range(n)]
    q["X"] = [(q["mu"][i] * (1 - q["p"][i]) + q["de"][i]) / q["A"][i] for i in range(n)]
    q["r"] = [q["al"][i] + q["ka"][i] + q["mu"][i] for i in range(n)]
    q["g"] = [q["ga"][i] + q["mu"][i] for i in range(n)]
    c["q"] = q
    M = [[mp.mpf(float(c["W"][i, j])) * q["X"][j % n] for j in range(2 * n)] for i in range(n)]
    Ti = [(1 + q["de"][i] * (1 + q["al"][i] / q["g"][i]) / q["r"][i]) / q["A"][i] for i in range(n)]
    Kk = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            Kk[i, j] = (M[i][j] + M[i][j + n] * q["al"][j] / q["g"][j]) / q["r"][j]
    J = mp.matrix([mp.mpf(float(v)) for v in equilibrium(c)])
    for _ in range(8):                             # Newton on J_i - (1 - T_i J_i)(K J)_i
        KJ = Kk * J
        res = mp.matrix([J[i] - (1 - Ti[i] * J[i]) * KJ[i] for i in range(n)])
        jac = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                jac[i, j] = (i == j) * (1 + Ti[i] * KJ[i]) - (1 - Ti[i] * J[i]) * Kk[i, j]
        J = J - mp.lu_solve(jac, res)
    if min(J) <= 0 or mp.norm(res) > mp.mpf(10) ** -35:
        return None
    a = [J[i] / q["r"][i] for i in range(n)]
    y = [q["al"][i] * a[i] / q["g"][i] for i in range(n)]
    x = [1 - Ti[i] * J[i] for i in range(n)]
    # c_i J_i* = B: left null vector of beta - diag(row sums)
    be = [[x[i] * (M[i][j] * a[j] + M[i][j + n] * y[j]) for j in range(n)] for i in range(n)]
    S = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            S[j, i] = be[i][j] - (i == j) * J[i]
    rhs = mp.matrix(n, 1)
    for i in range(n):
        S[n - 1, i] = 1
    rhs[n - 1] = 1
    ci = mp.lu_solve(S, rhs)
    vy = [mp.fsum(ci[i] * x[i] * M[i][j + n] * y[j] for i in range(n)) for j in range(n)]
    c.update(M=M, xs=x, as_=a, ys=y, J=list(J), ci=list(ci), vy=vy)
    return c


def V(c, x, a, y, change=None):
    q, tot = c["q"], mp.mpf(0)
    G0 = lambda v, w: v - w - w * mp.log(v / w)
    for i in range(c["n"]):
        xs, as_, ys, J, ci = c["xs"][i], c["as_"][i], c["ys"][i], c["J"][i], c["ci"][i]
        r, g, de, A, al = q["r"][i], q["g"][i], q["de"][i], q["A"][i], q["al"][i]
        tot += ci * G0(x[i], xs) + ci * G0(a[i], as_) + c["vy"][i] / (g * ys) * G0(y[i], ys)
        Gam, I = r * g / (al + g), as_ + ys
        P = 1 / xs - 1
        d, n1 = de / Gam, (A - de) / Gam
        H = (n1 + d) / (1 + d)
        l = 1 / (H * P)
        b = 1 + n1 * l
        zs = b / d if de > 0 else None
        # L
        if change != "without L":
            th, rho = g / r, (a[i] / as_) / (y[i] / ys)
            eps = 1 / (2 + l + zs) if de > 0 else mp.mpf(1) / 2
            prim = (lambda R: -th / (1 - th) * mp.log(R) + mp.log(1 - th + th * R) / (1 - th)) if abs(th - 1) > 1e-20 else (lambda R: mp.log(R) + 1 / R - 1)
            r0 = 1 - (1 - eps) / th
            if rho >= r0:
                L = prim(rho)
            else:
                k = (1 - eps) / eps
                L = prim(r0) - k * (mp.log(rho) - mp.log(r0))
            tot += ci * J * L / r
        # S
        if de > 0 and change != "without S":
            z = (A / de - x[i] - a[i] - y[i]) / I
            Q = z - zs
            qz = Q - zs * mp.log(z / zs)               # integral of Q/z
            if Q > 0:
                S = H * P / (1 + P) / d * (d * Q - mp.log(1 + d * Q)) if n1 <= 1 else qz
            elif n1 > 1:
                S = qz
            else:
                cc = b / (l * (1 + P))
                if d * Q > -1:
                    S = cc * qz
                else:
                    Q0 = -1 / d
                    q0 = Q0 - zs * mp.log((zs + Q0) / zs)
                    S = cc * q0 + (qz - q0)
            tot += ci * J * S / Gam
    return tot


def reserve(c, x, a, y):
    """sum over the cities of c_i J_i* F_i, F from (4) of SATZ.md; the proof claims V' <= -(this)"""
    q, tot = c["q"], mp.mpf(0)
    h = lambda t: t - 1 - mp.log(t)
    for i in range(c["n"]):
        r, g, de, A, al, ka = q["r"][i], q["g"][i], q["de"][i], q["A"][i], q["al"][i], q["ka"][i] + q["mu"][i]
        G, I = r * g / (al + g), c["as_"][i] + c["ys"][i]
        P, d, n1 = 1 / c["xs"][i] - 1, de / G, (A - de) / G
        l = (1 + d) / ((n1 + d) * P)
        s, T = x[i] / c["xs"][i], (a[i] / c["as_"][i]) / (y[i] / c["ys"][i]) - 1
        n, u, t, eps, F = n1 * l, s - 1, g / r * T, mp.mpf(1) / 2, h(1 / s)
        if de > 0:
            z, zs, N = (A / de - x[i] - a[i] - y[i]) / I, (1 + n) / d, (a[i] + y[i]) / I
            Q = z - zs
            if Q > 0 and n1 <= 1:
                g_ = (n1 + d) / (1 + d) * P / (1 + P) * d * Q / (1 + d * Q)
            else:
                g_ = ((1 + n) / (l * (1 + P)) if n1 <= 1 and d * Q > -1 else 1) * Q / z
            D, eps = n * u - d * Q, 1 / (2 + l + zs)
            F += u / s * D - g_ * (ka / G * a[i] / I + g / G * y[i] / I - 1 + D)
        else:
            F += n * u * u / s
        F += h(1 + t) if t >= -1 + eps else h(eps) - (1 - eps) / eps * (t + 1 - eps)
        tot += c["ci"][i] * c["J"][i] * F
    return tot


def lyapunov(seed):
    rng = np.random.default_rng(seed)
    for change in (None, "without S", "without L"):
        nets = states = hit = short = 0
        worst, vmin = mp.mpf(-1), mp.mpf(1)
        while nets < (150 if change is None else 60):
            c = prepare(draw(rng, int(rng.integers(1, 5)), rng.choice([1, 3, 5])))
            if c is None:
                continue
            nets += 1
            bad = False
            for _ in range(25):
                sc = rng.choice([0.01, 0.3, 1.5, 5])
                n = c["n"]
                x = [min(c["xs"][i] * mp.exp(mp.mpf(sc * rng.normal())), mp.mpf(1)) for i in range(n)]
                a = [c["as_"][i] * mp.exp(mp.mpf(sc * rng.normal())) for i in range(n)]
                y = [c["ys"][i] * mp.exp(mp.mpf(sc * rng.normal())) for i in range(n)]
                if any(c["de"][i] > 0 and c["q"]["A"][i] / c["q"]["de"][i] <= x[i] + a[i] + y[i] for i in range(n)):
                    continue
                dx, da, dy = field(c, x, a, y, c["M"])
                rate = max(max(abs(p / v) for p, v in zip(D, w)) for D, w in ((dx, x), (da, a), (dy, y)))
                if any(c["de"][i] > 0 for i in range(n)):
                    rate += max(abs(dx[i] + da[i] + dy[i]) / (c["q"]["A"][i] / c["q"]["de"][i] - x[i] - a[i] - y[i]) for i in range(n) if c["de"][i] > 0)
                h = mp.mpf(10) ** -14 / rate
                mv = lambda t: [[p + t * k for p, k in zip(w, D)] for w, D in ((x, dx), (a, da), (y, dy))]
                v0 = V(c, x, a, y, change)
                vd = (V(c, *mv(h), change) - V(c, *mv(-h), change)) / (2 * h)
                rel = vd / (rate * v0) if v0 != 0 else mp.mpf(0)
                if change is None:
                    Fs = reserve(c, x, a, y)
                    short += vd + Fs > mp.mpf(10) ** -12 * (abs(vd) + Fs) or Fs < 0
                states += 1
                worst, vmin = max(worst, rel), min(vmin, v0)
                bad |= rel > mp.mpf(10) ** -12
            hit += bad
        print(f"{change or 'V as in SATZ.md':26s} networks {nets} states {states}  networks with V' > 0: {hit}  largest V'/(rate V) {mp.nstr(worst, 3)}  smallest V {mp.nstr(vmin, 3)}"
              + (f"  states with V' > -sum c J* F or F < 0: {short}" if change is None else ""), flush=True)


def simulate(seed):
    from scipy.integrate import solve_ivp
    rng = np.random.default_rng(seed)
    far = total = slow = 0
    kinds = {}
    while total < 150:
        n = int(rng.integers(1, 5))
        c = draw(rng, n, rng.choice([1, 2.5]))
        J = equilibrium(c)
        M = c["W"] * np.tile(c["X"], 2)
        a, y = J / c["r"], c["al"] * J / (c["r"] * c["g"])
        x = 1 - (J + c["de"] * (a + y)) / c["A"]
        eq = np.r_[x, a, y]
        # starts: random, one city with a trace of infection, or nobody susceptible at all (original amounts, then / X)
        k = rng.integers(3)
        if k == 0:
            S = rng.dirichlet(np.ones(4), n).T[:3]
        elif k == 1:
            S = np.zeros((3, n)); S[0] = 1; j = rng.integers(n)
            src = 1 if c["W"][:, j].any() or c["W"][:, n + j].any() else 2
            S[0, j], S[src, j] = 1 - 1e-6, 1e-6
        else:
            S = np.zeros((3, n)); S[1] = 1
        X0 = (S / c["X"]).ravel()

        def f(t, Z):
            x, a, y = Z.reshape(3, n)
            J = x * (M @ np.r_[a, y])
            return np.r_[c["A"] * (1 - x) - c["de"] * (a + y) - J, J - c["r"] * a, c["al"] * a - c["g"] * y]
        t1 = 400 / min(c["A"].min(), c["r"].min(), c["g"].min())
        Z = X0
        for _ in range(4):
            sol = solve_ivp(f, (0, t1), Z, method="LSODA", rtol=1e-9, atol=1e-13)
            Z, d = sol.y[:, -1], np.abs(sol.y[:, -1] / eq - 1).max()
            if d < 1e-5:
                break
            slow += 1
            t1 *= 5
        total += 1
        kinds[int(k)] = kinds.get(int(k), 0) + 1
        far += d > 1e-5
    print(f"simulation: {total} networks (start types {kinds}), not at the equilibrium: {far}, needed a longer run: {slow}")
    # control: the same criterion on a model known to oscillate (SIRS with 20 immune stages, slow loss)
    k, be, de = 20, 3.0, 0.05
    def f(t, Z):
        s, i, R = Z[0], Z[1], Z[2:]
        out = k * de * R
        return np.r_[out[-1] - be * s * i, be * s * i - i, np.r_[i, out[:-1]] - out]
    i = (1 - 1 / be) / (1 + 1 / de)
    eq = np.r_[1 / be, i, np.full(k, i / (k * de))]
    sol = solve_ivp(f, (0, 40000), np.r_[0.9, 0.1, np.zeros(k)], method="LSODA", rtol=1e-9, atol=1e-13)
    print(f"control, 20 immune stages: distance from the equilibrium at the end {np.abs(sol.y[:, -1] / eq - 1).max():.2f} (not settled expected)")


if __name__ == "__main__":
    {"lyapunov": lyapunov, "simulate": simulate}[sys.argv[1]](int(sys.argv[2]))
