"""Floating point hints and one symbolic identity.  Usage: check.py identity | frequency | derivative | runs | waves"""
import sys
import numpy as np

rng = np.random.default_rng(5)


def identity():
    """Formula (3) of SATZ.md: U' for one group with al = 0, any force f, N not yet at its limit."""
    import sympy as sp
    s, rho, d, xi, g, nu, f, ss, is_ = sp.symbols("s rho d xi g nu f s0 i0", positive=True)
    rs = 1 - ss - is_
    i = 1 - s - rho
    xi_ = sp.solve(sp.Eq(g * is_, (d + xi) * rs), xi)[0]                  # rho equation at equilibrium
    fs = (g + d) * is_ / ss                                                # i equation at equilibrium
    ds = nu * (1 - s) + xi_ * rho - s * f
    di = s * f - (g + nu) * i
    dr = g * i - (xi_ + nu) * rho
    dU = (1 - ss / s) * ds + (1 - is_ / i) * di + xi_ * rs / g * (1 - rs / rho) * dr
    J, sg, w, k, F, M = (g + d) * is_, s / ss, i / is_, rho / rs, f / fs, nu - d
    h = lambda t: t - 1                                                    # logarithms cancel, checked separately
    D = (d * h(1 / sg) + xi_ * rs * (h(1 / sg) + (1 - s) * (k - 1) * (1 / sg - 1 / k)) + d * ss * h(sg)
         + M * (1 / sg - 1 - (1 - xi_ * rs / g) * (rho - rs)))
    print("rational part:", sp.simplify(sp.together(dU - (J * (F - w) - J * h(sg * F / w) - D))) == 0)
    # coefficients of ln(sigma): +J from h(sigma F/w), and d + xi rho* - d s* from D
    print("ln sigma:", sp.simplify(J - (d + xi_ * rs - d * ss)) == 0, "| ln F and ln w cancel by inspection")
    print("control, d replaced by 2d in D:", sp.simplify(sp.together(
        dU - (J * (F - w) - J * h(sg * F / w) - D - d * h(1 / sg)))) == 0)


def frequency():
    """Lemma in section 5: Re G(i omega) <= 1 if R_j >= a/c.  Control: R_j below a/c."""
    for lab, lo, hi in (("R_j >= a/c", 0, 4), ("control, R_j < a/c", -2, 0)):
        k = 2_000_000
        d, r_x, a, q_x = 10 ** rng.uniform(-3, 3, k), 10 ** rng.uniform(-3, 3, k), 10 ** rng.uniform(-3, 4, k), 10 ** rng.uniform(-3, 4, k)
        e = d * (1 + r_x)
        g = q_x * e
        al = a * d
        r, c = g + d + al, 1 + a + q_x
        th = a / c * 10 ** (rng.uniform(lo, hi, k) * rng.integers(0, 2, k) * 1.0)
        if hi == 0:
            th = a / c * 10 ** rng.uniform(lo, -1e-3, k)
        phi, om = 10 ** rng.uniform(-4, 0, k), d * 10 ** rng.uniform(-3, 6, k)
        L = 1j * om
        A, B = al / (L + d), g / (L + e)
        K = r * phi
        Z = L + K * th * (1 + A + B)
        G = r * (1 + phi * A) / (Z + r)
        m = (K * A - Z) * np.conj(Z + r)
        print(f"{lab}: largest Re G - 1 = {(G.real - 1).max():.2e}, share of positive values above rounding "
              f"{(m.real > 1e-11 * (abs(K * A) + abs(Z)) * abs(Z + r)).mean():.4f}")


def network(n, al_max):
    d, g, xi, b, tau, A = (10 ** rng.uniform(-1.5, 1.5, n) for _ in range(6))
    De = rng.uniform(0, 1, n) * rng.integers(0, 2, n) * 0.95
    al = al_max * d * rng.uniform(0, 1, n)
    return dict(A=A, d=d, g=g, xi=xi, al=al, b=b, tau=tau, De=De)


def contact(p, N):
    v = (1 - p["De"]) * p["b"] * N
    return np.diag(p["De"]) + np.outer(1 - p["De"], v / v.sum())


def r0(p):
    W = (p["b"] * p["tau"])[:, None] * contact(p, p["A"] / p["d"])
    return abs(np.linalg.eigvals(W / (p["g"] + p["d"] + p["al"]))).max()


def field(p, S, I, R):
    N = S + I + R
    inc = p["b"] * p["tau"] * S * (contact(p, N) @ (I / N))
    return p["A"] - inc - p["d"] * S + p["xi"] * R, inc - (p["g"] + p["d"] + p["al"]) * I, p["g"] * I - (p["d"] + p["xi"]) * R


def endemic(p):
    """Fixed point of i for frozen N, then N."""
    N = p["A"] / p["d"]
    r, k = p["g"] + p["d"] + p["al"], 1 + p["g"] / (p["d"] + p["xi"])
    i = np.full(len(N), 0.5)
    for _ in range(200000):
        f = p["b"] * p["tau"] * (contact(p, N) @ i)
        new = f / (r + k * f)
        N2 = p["A"] / (p["d"] + p["al"] * new)
        if abs(new - i).max() < 1e-15 and abs(N2 / N - 1).max() < 1e-15:
            break
        i, N = new, N2
    return N, i


def derivative():
    """al = 0: V' computed from the model against formula (4); size of the remainder caused by N."""
    worst, bad0, tot = 0, 0, 0
    for _ in range(300):
        n = rng.integers(1, 6)
        p = network(n, 0)
        p["tau"] *= rng.uniform(1.05, 6) / r0(p)
        Ns, i0 = endemic(p)
        r0_ = p["g"] / (p["d"] + p["xi"]) * i0
        s0 = 1 - i0 - r0_
        W0 = (p["b"] * p["tau"])[:, None] * contact(p, Ns)
        B = s0[:, None] * W0 * i0
        L = np.diag(B.sum(1)) - B.T
        c = np.linalg.svd(L)[2][-1]
        c = c / c.sum()
        for t in range(200):
            w = rng.dirichlet(10 ** rng.uniform(-3, 0.5, 3), n) * (1 - 3e-9) + 1e-9
            s, i, rho = w.T
            eps = 0 if t % 2 else rng.uniform(-0.2, 0.2, n)
            N = Ns * (1 + eps)
            dS, dI, dR = field(p, s * N, i * N, rho * N)
            dN = dS + dI + dR
            ds, di, dr = dS / N - s * dN / N, dI / N - i * dN / N, dR / N - rho * dN / N
            terms = np.array([(1 - s0 / s) * ds, (1 - i0 / i) * di, p["xi"] * r0_ / p["g"] * (1 - r0_ / rho) * dr]) * c
            direct = terms.sum()
            h = lambda z: z - 1 - np.log(z)
            sg, wi, k, M = s / s0, i / i0, rho / r0_, p["A"] / N - p["d"]
            D0 = p["d"] * h(1 / sg) + p["xi"] * r0_ * (h(1 / sg) + (1 - s) * (k - 1) * (1 / sg - 1 / k)) + p["d"] * s0 * h(sg)
            rest = M * (1 / sg - 1 - (1 - p["xi"] * r0_ / p["g"]) * (rho - r0_))
            beta = c[:, None] * B
            eta = (contact(p, N) / np.where(contact(p, Ns) > 0, contact(p, Ns), 1)) - 1
            q = sg[:, None] * wi / wi[:, None]
            form = -(beta * h(q)).sum() - (c * (D0 + rest)).sum() + (beta * eta * (wi - q)).sum()
            scale = abs(terms).sum() + (beta * q).sum()
            worst = max(worst, abs(direct - form) / scale)
            if t % 2:
                tot += 1
                bad0 += direct > 1e-11 * scale
    print(f"al = 0: formula (4) against the model, largest relative difference {worst:.1e}")
    print(f"al = 0, N at its limit: V' > 0 in {bad0} of {tot} states")


def solve(p, u0, T):
    from scipy.integrate import solve_ivp
    n = len(p["A"])

    def f(_, w):
        S, I, R = w[:n], np.exp(w[n:2 * n]), w[2 * n:]
        a, b, c = field(p, S, I, R)
        return np.concatenate([a, b / I, c])
    w = np.array(u0, float)
    w[n:2 * n] = np.log(w[n:2 * n])
    return solve_ivp(f, (0, T), w, method="LSODA", rtol=1e-10, atol=1e-13, dense_output=True)


def runs():
    for lab, amax in (("al = 0", 0), ("al up to 0.05 d", 0.05)):
        far = []
        for _ in range(40):
            n = rng.integers(2, 5)
            p = network(n, amax)
            p["tau"] *= rng.uniform(1.3, 6) / r0(p)
            Ns, i0 = endemic(p)
            N = p["A"] / p["d"] * 10 ** rng.uniform(-1, 1, n)
            T = 60 / min(p["d"].min(), 1)
            z = solve(p, np.concatenate([N * 0.9, N * 10 ** rng.uniform(-6, -1, n), N * 0.05]), T).y[:, -1]
            far.append(abs(np.exp(z[n:2 * n]) / (Ns * i0) - 1).max())
        print(f"{lab}: 40 runs with N(0) off by up to a factor 10, largest relative distance of I to equilibrium {max(far):.1e}")


def waves():
    from examples import EXAMPLES
    for name, T in (("waves", 100), ("waves_equal_d", 40)):
        p = {k: np.array([float(x) for x in v]) for k, v in EXAMPLES[name].items() if k != "phi"}
        p["De"] = np.zeros(2)
        for start in ("near the equilibrium", "far away"):
            phi = float(EXAMPLES[name]["phi"][0])
            lam = p["b"] * p["tau"] * phi
            r = p["g"] + p["d"] + p["al"]
            I = p["A"] / p["d"] / (r / lam + 1 + p["al"] / p["d"] + p["g"] / (p["d"] + p["xi"]))
            S, R = r * I / lam, p["g"] * I / (p["d"] + p["xi"])
            if start[0] == "n":
                u = np.concatenate([S * 1.001, I, R])
            else:
                u = np.concatenate([p["A"] / p["d"], p["A"] / p["d"] * 1e-4, R])
            sol = solve(p, u, T)
            z = np.exp(sol.sol(np.linspace(T - 10, T, 100001))[2])
            up = np.nonzero((z[1:-1] > z[:-2]) & (z[1:-1] >= z[2:]))[0]
            print(f"{name}, {start}: I_1 in the last 10 time units between {z.min():.4g} and {z.max():.4g}"
                  f" (equilibrium {I[0]:.4g}), mean time between peaks {np.diff(up).mean() * 1e-4:.4f}")


if __name__ == "__main__":
    globals()[sys.argv[1]]()
