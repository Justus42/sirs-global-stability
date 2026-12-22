"""Checks of the theorems in SATZ.md.  Usage: check.py symbolic | count | stability | example | waves | extinction | lyapunov
`symbolic` is exact, the others are floating point hints."""
import sys
import numpy as np

rng = np.random.default_rng(11)
U = lambda lo, hi, *s: 10 ** rng.uniform(lo, hi, s)


def symbolic():
    import sympy as sp
    a, g, F, X, q, k1, x, w, r, d, al, ga, e = sp.symbols("a g Phi X q k1 x w r d alpha gamma e", positive=True)
    c = a + g
    R = (1 / X - 1) / (c * F)
    print("Thm 6, summand of H linear in X:", sp.simplify((R * (1 + a * F) * X - 1) - ((1 + a * F) * (1 - X) / (c * F) - 1)) == 0,
          sp.simplify((R * (1 + a * F) / (1 + c * R * F) - 1) - ((1 + a * F) * (1 - X) / (c * F) - 1)) == 0)
    print("Thm 6, summand of H':", sp.simplify(R * (a - c * R) * X ** 2 - (1 - X) * ((1 + a * F) * X - 1) / (c * F ** 2)) == 0)
    mu = (1 - g * F) / (1 + a * F)
    print("Thm 6, mean value of X:", sp.simplify((1 + a * F) * (1 - mu) / (c * F) - 1) == 0,
          "| bound:", sp.simplify(mu * (1 + c * F) - 1 + g * c * F ** 2 / (1 + a * F)) == 0)
    # stability: the inequality on the imaginary axis, with Lambda = i omega, x = omega/d, kap = d/e
    kap = sp.symbols("kappa", positive=True)
    k1_, k2_ = 1 / (1 + x ** 2), 1 / (1 + kap ** 2 * x ** 2)
    A, Ac = a * k1_ * (1 - sp.I * x), a * k1_ * (1 + sp.I * x)
    B = q * k2_ * (1 - sp.I * kap * x)
    om = d * x
    lhs = F * sp.re(sp.expand((1 + A + B) * (1 + F * Ac))) + (1 - (1 + q) * F) * sp.re(sp.expand((1 + sp.I * om / r) * (1 + F * Ac)))
    rhs = (1 - (1 + q) * F) * sp.expand((1 + F * A) * (1 + F * Ac))
    claim = (F * (1 + q * k2_) + F ** 2 * (a * k1_ + a * q * k1_ * k2_ * (1 + kap * x ** 2) + (1 + q) * a * k1_)
             + (1 + q) * F ** 3 * a ** 2 * k1_ - (1 - (1 + q) * F) * F * a * k1_ * om * x / r)
    print("Thm 6, identity for the stability inequality:", sp.simplify(sp.together(sp.expand_complex(lhs - rhs - claim))) == 0)
    # Theorem 7: S~ = N + (alpha/gamma) R
    N, I, Q, Ab, xi = sp.symbols("N I Q A xi", positive=True)
    print("Thm 7, S~' :", sp.simplify((Ab - d * N - al * I) + al / ga * (ga * I - (d + xi) * Q)
                                       - (Ab - d * (N + al / ga * Q) - al * xi / ga * Q)) == 0)


def count():
    phi = np.logspace(-9, 0, 4000)
    for lab in ("Theorem 5, max a = min(1+q)", "control, max a = 30 min(1+q)", "Theorem 6, same a and q"):
        more = low = 0
        for _ in range(4000):
            n = rng.integers(2, 7)
            q = U(-2, 4, n)
            a = min(1 + q) * U(-2, 0, n)
            a[0] = min(1 + q)
            if "control" in lab:
                a = a * 30
            if "same" in lab:
                q, a = np.full(n, q[0]), np.full(n, U(-1, 4, 1)[0])
            c, R, m = 1 + a + q, U(-0.7, 0.7, n), U(-1, 1, n)
            R *= rng.uniform(0.9, 1.1) / ((m * R).sum() / m.sum())   # several equilibria are likely near R0 = 1
            R0 = (m * R).sum() / m.sum()
            H = (m[:, None] * (R[:, None] * (1 + np.outer(a, phi)) / (1 + np.outer(c * R, phi)) - 1)).sum(0)
            z = (np.diff(np.sign(H)) != 0).sum()
            more += z > 1
            low += (R0 < 1 and z > 0)
        print(f"{lab}: 4000 networks, more than one equilibrium {more}, equilibrium at R0 < 1 {low}")


def jac(d, al, g, xi, m, R, phi):
    n = len(m)
    r = g + d + al
    t, lam = R * r, R * r * phi
    q = g / (d + xi)
    I = m / (r / lam + 1 + al / d + q)
    S = r * I / lam
    M = (S + I + q * I).sum()
    o, dg = np.ones(n), np.diag
    B = np.outer(t * S, o) / M
    Z = np.zeros((n, n))
    top = np.hstack([dg(lam) - phi * B, (1 - phi) * B - dg(r), -phi * B])
    s = -top + np.hstack([-dg(d), -dg(r), dg(xi)])
    return np.vstack([s, top, np.hstack([Z, dg(g), -dg(d + xi)])])


def stability():
    for same in (True, False):
        bad = tot = 0
        worst = -9e9
        while tot < 6000:
            n = rng.integers(1, 6)
            d, al, g, xi = (np.full(n, U(lo, hi, 1)[0]) if same else U(lo, hi, n) for lo, hi in ((-1, 2), (-2, 5), (-1, 4), (-3, 3)))
            m, R = U(-3, 3, n), U(-1.5, 1.5, n)
            R0 = (m * R).sum() / m.sum()
            if R0 <= 1:
                R *= rng.uniform(1.01, 3) / R0
            a, c = al / d, 1 + al / d + g / (d + xi)
            H = lambda p: (m * (R * (1 + a * p) / (1 + c * R * p) - 1)).sum()
            lo, hi = 1e-14, 1.0
            for _ in range(70):
                mid = np.sqrt(lo * hi)
                lo, hi = (mid, hi) if H(mid) > 0 else (lo, mid)
            ev = np.linalg.eigvals(jac(d, al, g, xi, m, R, lo))
            v = ev.real.max() / abs(ev).max()
            tot += 1
            bad += v > 1e-9
            worst = max(worst, v)
        print(("Theorem 6, same rates" if same else "control, different rates") + f": 6000 networks with R0 > 1, unstable {bad}")


def rhs(p, S, I, R):
    N = S + I + R
    f = p["R"] * p["r"] * (p["b"] * I).sum() / (p["b"] * N).sum()
    return p["A"] - f * S - p["d"] * S + p["xi"] * R, f * S - p["r"] * I, p["g"] * I - (p["d"] + p["xi"]) * R


def rates(n):
    p = dict(d=U(-1, 1, n), g=U(-1, 2, n), xi=U(-1.5, 1.5, n), b=np.ones(n), A=U(-1, 1, n), R=U(-1, 1, n))
    p["q"] = p["g"] / (p["d"] + p["xi"])
    return p


def example():
    """Condition (U) does not give stability: extreme rates, exactly one endemic equilibrium, unstable."""
    d, al, g, xi = np.array([1, 1e4]), np.array([1.001, 0.98e8]), np.array([1.323e4, 1.001e8]), np.array([0.323, 14.951])
    m, R = np.array([58.36, 98.0]), np.array([3.711, 0.272])
    a, q = al / d, g / (d + xi)
    c = 1 + a + q
    poly = sum((np.poly1d([a[j] * R[j], R[j]]) - np.poly1d([c[j] * R[j], 1])) * np.poly1d([c[1 - j] * R[1 - j], 1]) * float(m[j]) for j in (0, 1))
    phi = [z.real for z in poly.roots if abs(z.imag) < 1e-12 and z.real > 0]
    ev = np.linalg.eigvals(jac(d, al, g, xi, m, R, phi[0]))
    print(f"max a = {a.max():.0f} <= min(1+q) = {(1 + q).min():.0f}, R0 = {(m * R).sum() / m.sum():.3f}, endemic equilibria {len(phi)}, "
          f"phi = {phi[0]:.4g}, eigenvalues with positive real part: {ev[ev.real > 0]}")


def waves():
    """Example of the reviewer of pull request 108: instability at 6 % case fatality with human life spans."""
    f, d, g, xi = np.array([0.035, 0.06]), 1 / np.array([80, 27]), 365 / np.array([90, 10]), np.array([6.0, 6.0])
    R, phi = np.array([2.5, 0.46]), 0.012
    al = f / (1 - f) * (g + d)
    a, c = al / d, 1 + al / d + g / (d + xi)
    T = R * (1 + a * phi) / (1 + c * R * phi) - 1
    m = np.array([1, -T[0] / T[1]])
    ev = np.linalg.eigvals(jac(d, al, g, xi, m, R, phi))
    print(f"case fatality 3.5 % and 6 %, m = (1, {m[1]:.4f}), R0 = {(m * R).sum() / m.sum():.4f}, two groups, so exactly one endemic equilibrium;")
    print(f"eigenvalues with positive real part (per year): {ev[ev.real > 0]}")


def run(p, T, w0):
    from scipy.integrate import solve_ivp
    n = len(p["d"])

    def f(_, w):
        S, l, R = w[:n], w[n:2 * n], w[2 * n:]
        M = (p["b"] * (S + np.exp(l) + R)).sum()
        fI = p["R"] * p["r"] * (p["b"] * np.exp(np.clip(l[None, :] - l[:, None], -700, 700))).sum(1) / M
        I = np.exp(l)
        return np.concatenate([p["A"] - fI * I * S - p["d"] * S + p["xi"] * R, fI * S - p["r"], p["g"] * I - (p["d"] + p["xi"]) * R])
    w = solve_ivp(f, (0, T), w0, method="LSODA", rtol=1e-8, atol=1e-10).y[:, -1]
    return w[:n], np.exp(w[n:2 * n]), w[2 * n:]


def extinction():
    left, low = [], []
    for k in range(80):
        n = rng.integers(1, 5)
        p = rates(n)
        al = p["d"] * U(-1, 2, n)
        p["r"] = p["g"] + p["d"] + al
        x = np.minimum(al / p["d"], al / p["g"] * (1 + p["xi"] / p["d"]))
        m = p["A"] / p["d"]
        R0 = (m * p["R"]).sum() / m.sum()
        w0 = np.concatenate([m * 0.1, np.log(m * 0.8), m * 0.1])
        if k % 2:
            p["R"] *= rng.uniform(0.7, 0.95) * min(1 / (1 + x)) / R0
            left.append((run(p, 100 / p["d"].min(), w0)[1] / m).max())
        else:
            p["R"] *= 50 / R0                            # nearly everybody infected: is N >= l N0 kept?
            low.append((sum(run(p, 30 / p["d"].min(), w0)) / m * (1 + x)).min())
    print(f"Theorem 7: {len(left)} runs with R0 < min l_j, 80 % infected at the start, largest infected fraction at the end {max(left):.1e}")
    print(f"Lemma for Theorem 7: {len(low)} runs with R0 = 50, smallest N_j / (l_j N_j0) at the end {min(low):.3f}")


def lyapunov():
    """Theorem 8: V' computed from the model by the chain rule, no use of the formulas for V'."""
    for fac in (1, 100, 1e4, 1e6):
        bad = tot = nets = low = ctl = 0
        while nets < 150:
            n = rng.integers(1, 5)
            p = rates(n)
            m = p["A"] / p["d"]
            p["R"] *= rng.uniform(1.05, 8) / ((m * p["R"]).sum() / m.sum())
            al = 0 * m
            for _ in range(5):                          # alpha enters its own bound through r
                r = p["g"] + p["d"] + al
                B = r / 4 * (1.5 / p["d"] + 1 / p["xi"]) * (1 + p["R"] * (1 + p["q"]) / min(1 + p["q"]))
                al = p["d"] / (10 * max(1, B.max()))
            Bm = max(1, B.max())
            al = al * fac * rng.uniform(0.5, 1, n)
            p["r"] = r = p["g"] + p["d"] + al
            d, g, xi, e, a, c = p["d"], p["g"], p["xi"], p["d"] + p["xi"], al / p["d"], 1 + al / p["d"] + p["q"]
            H = lambda z: (m * (p["R"] * (1 + a * z) / (1 + c * p["R"] * z) - 1)).sum()
            lo, hi = 1e-14, 1.0
            for _ in range(80):
                mid = np.sqrt(lo * hi)
                lo, hi = (mid, hi) if H(mid) > 0 else (lo, mid)
            B = r / 4 * (1.5 / d + 1 / xi) * (1 + p["R"] * (1 + p["q"]) * lo)     # 1/s* exactly
            Is = m * p["R"] * lo / (1 + c * p["R"] * lo)
            Ns = m - a * Is
            i0 = Is / Ns
            h0 = p["q"] * i0
            s0 = 1 - i0 - h0
            nu0, J, pk, G0 = p["A"] / Ns, r * i0, Ns / Ns.sum(), g + al * h0
            pi = pk * i0 / (pk * i0).sum()
            ci, St0 = pi / J, Ns * G0 / g
            k0 = 1 + (nu0 - xi * i0) / e
            K = 0.9 * d / (4 * Bm * al ** 2) / i0
            nets += 1
            for t in range(100):
                w = rng.dirichlet(U(-2, 0.5, 3), n) * (1 - 3e-7) + 1e-7
                near = rng.random()
                if near < 0.5:                          # half of the states near the equilibrium
                    w = np.stack([s0, i0, h0], 1) * (1 + U(-4, -0.5, 1) * rng.normal(size=(n, 3)))
                    w = np.abs(w) / np.abs(w).sum(1)[:, None]
                s, i, h = w.T
                nn = 1 + (0.1 if near >= 0.5 else U(-5, -1, 1)[0]) * rng.uniform(-1, 1, n)
                N = Ns * nn
                dS, dI, dR = rhs(p, s * N, i * N, h * N)
                dN = dS + dI + dR
                ds, di, dh = dS / N - s * dN / N, dI / N - i * dN / N, dR / N - h * dN / N
                St, dSt = N + al / g * h * N, dN + al / g * dR
                rho0 = np.clip(g * (p["A"] - d * St) / (al * (e * St - p["A"])), 0, 1)
                rho0 = np.where(e * St <= p["A"], 1, rho0)
                parts = np.array([(1 - s0 / s) * ds, (1 - i0 / i) * di, (al * (h - h0) + xi * h0 * (1 - h0 / h)) / (g + al * h) * dh,
                                  nu0 / al * (1 / Ns - 1 / N) * dN, nu0 * G0 / (e * al) * (1 / St0 - 1 / St) * dSt,
                                  k0 * (h0 - rho0) / St * dSt]) * ci
                # inequality (8): only the groups' functions U_j, any alpha
                eta = nn / (pk * nn).sum() - 1
                damp = i0 / (4 * B)
                up = lambda k: (pi * (eta - np.log1p(eta) + eta * (i / i0 - 1) - k * damp * (i / i0 - 1) ** 2)).sum()
                tol = 1e-9 * abs(parts).sum()
                low += parts.sum() > up(1) + tol
                ctl += parts.sum() > up(30) + tol
                parts = np.vstack([parts, pi * K * (1 / Ns - 1 / N) * dN])
                v = parts.sum()
                tot += 1
                bad += v > 1e-9 * abs(parts).sum()
        print(f"Theorem 8, alpha up to {fac:g} times the bound: V' > 0 in {bad} of {tot} states; inequality (8) violated {low}, control (damping times 30) {ctl}")


if __name__ == "__main__":
    globals()[sys.argv[1]]()
