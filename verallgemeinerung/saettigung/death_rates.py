"""Networks with different death rates (model (4) of Tang, Teng, Jiang 2015).

x' = a(1-x) - f(x) F + dl z,  y' = f(x) F - (a+p+g) y,  z' = g y - (a+q+dl) z,  F_i = sum_j W_ij g_ij(y_j)

  python3 death_rates.py lyapunov   V' of Theorem 5 from the vector field, f(x) = x, condition (T) or (T') per city
  python3 death_rates.py city       the per-city inequality E >= 0 on extreme parameters and states
  python3 death_rates.py local      eigenvalues at the endemic equilibrium, general f, any death rates
  python3 death_rates.py simulate   trajectories where neither (T) nor (T') holds, f(x) = x
Hints, not proofs.
"""
import sys
import mpmath
import numpy as np
from scipy.integrate import solve_ivp

h = lambda r: r - 1 - np.log(r)


def rates(rng, n, kind, w=2.0):
    a, g, dl = 10 ** rng.uniform(-w, w, (3, n))
    p, q = 10 ** rng.uniform(-w, w, (2, n))
    if kind == "T":            # q + dl p/(g+p) <= a, often with equality
        lam = np.where(rng.random(n) < .4, 1.0, rng.random(n)) * a
        share = rng.random(n)
        q = share * lam
        rest = np.minimum((1 - share) * lam / dl, .999)
        p = g * rest / (1 - rest)
    return a, p, q, g, dl


def equilibrium(a, p, q, g, dl, J):
    r, d = a + p + g, a + q + dl
    y = J / r
    z = g * y / d
    x = 1 - J * (1 - dl * g / (d * r)) / a
    return x, y, z


def draw(rng, n, kind):
    a, p, q, g, dl = rates(rng, n, kind, 2.0 if kind == "T" or rng.random() < .5 else 4.0)
    r, d = a + p + g, a + q + dl
    J = rng.uniform(.02, .98, n) * a / (1 - dl * g / (d * r))
    x, y, z = equilibrium(a, p, q, g, dl, J)
    share = rng.random((n, n)) ** 3 * (rng.random((n, n)) < .7)
    for i in range(n):
        share[i, (i + 1) % n] += .1
    share /= share.sum(1, keepdims=True)
    return (a, p, q, g, dl), J, (x, y, z), share


def phi_sat(kinds, c, yv, ys):
    """g(y)/g(y*) for saturating g: y/(1+cy), min(y,c), 1-exp(-cy)."""
    G = [lambda t: t / (1 + c * t), lambda t: np.minimum(t, c / 50), lambda t: -np.expm1(-c * t)]
    out = np.zeros(np.broadcast(yv, c).shape)
    for k in range(3):
        out += (kinds == k) * G[k](yv) / G[k](ys)
    return out


def storage_terms(par, eq, z, n_, useT):
    """dW/dz and dW/dn of the city part W(n, z)."""
    a, p, q, g, dl = par
    xs, ys, zs = eq
    c = 1 + p / g
    eps = c * (q + dl) - dl
    N1 = xs + ys + c * zs
    u = z / zs
    # condition (T): phi = 1-1/u below 1, u-1 above; logarithm in n
    Wz = dl * zs / (g * N1) * np.where(u < 1, 1 - 1 / u, u - 1)
    Wn = dl / eps * np.log(n_ / N1)
    # condition (T'): both quadratic
    Wz2 = dl * (z - zs) / (g * xs)
    Wn2 = dl / (eps * xs) * (n_ - N1)
    return np.where(useT, Wz, Wz2), np.where(useT, Wn, Wn2)


def states(rng, eq, c, m):
    n = len(c)
    e = np.array(eq)
    S = e * np.exp(rng.normal(size=(m, 3, n)) * 10 ** rng.uniform(-2.5, .7, (m, 1, 1)))
    S2 = np.exp(-rng.uniform(0, 10, (m, 3, n))) * rng.random((m, 3, n))
    S = np.where(rng.random((m, 1, n)) < .25, S2, S)
    tot = S[:, 0] + S[:, 1] + c * S[:, 2]
    S = S / np.maximum(1, tot * np.exp(-np.minimum(0, np.log(rng.random((m, n)))) * .3))[:, None, :]
    return S[:, 0], S[:, 1], S[:, 2]


def lyapunov(seed=1, nets=4000):
    rng = np.random.default_rng(seed)
    for label, kind in (("(T) or (T') in each city", "ok"), ("neither holds in some city", "no"),
                        ("control: (T) or (T'), but without the n part of W", "drop")):
        used = bad = 0
        worst = -np.inf
        hybrid = 0
        while used < nets:
            n = rng.integers(1, 5)
            par, J, eq, share = draw(rng, n, "T" if (kind != "no" and rng.random() < .7) else "any")
            a, p, q, g, dl = par
            T = q + dl * p / (g + p) <= a * (1 + 1e-12)
            T2 = a * eq[0] >= dl * eq[2]
            if (kind != "no") != bool(np.all(T | T2)):
                continue
            used += 1
            hybrid += bool(np.any(~T)) and bool(np.any(~T2))
            c = 1 + p / g
            # weights: beta_ij = c_i J_i share_ij with equal row and column sums
            A = share.T - np.eye(n)
            B = np.abs(np.linalg.svd(A)[2][-1])
            kinds, cc = rng.integers(0, 3, (n, n)), 10 ** rng.uniform(-1, 3, (n, n))
            x, y, z = states(rng, eq, c, 400)
            ph = phi_sat(kinds, cc, y[:, None, :], eq[1])
            Jt = J * (x / eq[0]) * (share * ph).sum(2)
            dx = a * (1 - x) - Jt + dl * z
            dy = Jt - (a + p + g) * y
            dz = g * y - (a + q + dl) * z
            Wz, Wn = storage_terms(par, eq, z, x + y + c * z, T)
            Wn = Wn * (kind != "drop")
            V = [(1 - eq[0] / x) * dx, (1 - eq[1] / y) * dy, Wz * dz, Wn * (dx + dy + c * dz)]
            Vd = (B / J * sum(V)).sum(1)
            scale = (B / J * sum(np.abs(t) for t in V)).sum(1) + 1e-300
            m = (Vd / scale).max()
            worst = max(worst, m)
            bad += m > 1e-9
        print(f"{label}: V' > 0 in {bad} of {used} networks, largest V'/size {worst:.2e}, "
              f"networks with a city outside (T) and one outside (T'): {hybrid}")


def exact(xh, ch, b, nu, X, u):
    """E/D at one point with 60 digits."""
    with mpmath.workdps(60):
        xh, b, nu, X, u = (mpmath.mpf(float(t)) for t in (xh, b, nu, X, u))
        s = X / xh
        ph = 1 - 1 / u if u < 1 else u - 1
        return float(mpmath.log(s) - u + u / s + ph * (xh * (s - 1) + (1 - xh) * (u - 1) - (nu - 1))
                     + mpmath.log(nu) * (b * (nu - 1) + u - 1))


def city(seed=2, draws=1500, m=4000):
    """E/D >= 0, written in the variables of the proof: b >= 1/chat, nu >= X + chat u, nu <= 1 + 1/b."""
    rng = np.random.default_rng(seed)
    for fac, label in ((1.0, "b*chat >= 1"), (.05, "control: b*chat = 0.05")):
        neg = points = rechecked = 0
        for _ in range(draws):
            w = 10 ** -rng.uniform(0, 8, 3)
            xh, ch, yh = w / w.sum()
            b = fac / ch * (10 ** rng.uniform(0, 3) if fac == 1 and rng.random() < .5 else 1)
            nu = np.concatenate([np.exp(-rng.uniform(0, 20, m)), 1 + rng.normal(size=m) * 10 ** -rng.uniform(0, 5, m),
                                 1 + rng.random(m) / b])
            nu = nu[(nu > 0) & (nu <= 1 + 1 / b)]
            k = len(nu)
            X = nu * np.where(rng.random(k) < .5, rng.random(k), 1 - 10 ** -rng.uniform(0, 8, k))
            X = np.where(rng.random(k) < .3, nu * 10 ** -rng.uniform(0, 8, k), X)
            u = (nu - X) / ch * np.where(rng.random(k) < .5, rng.random(k), 10 ** -rng.uniform(0, 12, k))
            s = X / xh
            ps = np.log(nu)
            ph = np.where(u < 1, 1 - 1 / u, u - 1)
            parts = [np.log(s) - u + u / s, ph * (xh * (s - 1) + (1 - xh) * (u - 1) - (nu - 1)), ps * (b * (nu - 1) + u - 1)]
            E = sum(parts) / (sum(np.abs(t) for t in parts) + 1e-300)
            points += k
            flagged = np.flatnonzero(E < 1e-9)          # rounding: decide these with 60 digits
            if fac < 1:
                flagged = flagged[np.argsort(E[flagged])[:3]]
            rechecked += len(flagged)
            neg += any(exact(xh, ch, b, nu[i], X[i], u[i]) < 0 for i in flagged)
        print(f"{label}: E < 0 for {neg} of {draws} parameter draws ({points} states, {rechecked} decided with 60 digits)")


def local(seed=3, nets=40000):
    rng = np.random.default_rng(seed)
    for fac, label in ((1.0, "g saturating, any increasing f, any death rates > 0"), (3.0, "control: elasticities up to 3")):
        bad, worst = 0, -np.inf
        for _ in range(nets if fac == 1 else nets // 4):
            n = rng.integers(1, 5)
            a, m2, m3, g, dl = 10 ** rng.uniform(-2, 2, (5, n))
            r, d = m2 + g, m3 + dl
            J = rng.uniform(.02, .98, n) * a / (1 - dl * g / (d * r))
            x, y, z = equilibrium(a, m2 - a, m3 - a, g, dl, J)
            share = rng.random((n, n)) ** 3 * (rng.random((n, n)) < .7)
            for i in range(n):
                share[i, (i + 1) % n] += .1
            share /= share.sum(1, keepdims=True)
            e = fac * np.where(rng.random((n, n)) < .5, 1, rng.random((n, n)))
            ef = 10 ** rng.uniform(-3, 2, n)
            Jx, Jy = np.diag(J * ef / x), J[:, None] * share * e / y
            Z = np.zeros((n, n))
            M = np.block([[-np.diag(a) - Jx, -Jy, np.diag(dl)], [Jx, Jy - np.diag(r), Z], [Z, np.diag(g), -np.diag(d)]])
            lam = np.linalg.eigvals(M).real.max() / np.abs(M).max()
            worst = max(worst, lam)
            bad += lam > 1e-10
        print(f"{label}: unstable in {bad} of {nets if fac == 1 else nets // 4}, largest real part/size {worst:.2e}")


def simulate(seed=4, nets=250):
    rng = np.random.default_rng(seed)
    used = ok = 0
    slow = []
    while used < nets:
        n = rng.integers(1, 4)
        a, g, dl, p, q = 10 ** rng.uniform(-1.3, 1.3, (5, n))
        a = a / 5
        q = q * (rng.random(n) < .5)
        rr, d = a + p + g, a + q + dl
        J = rng.uniform(.05, .98, n) * a / (1 - dl * g / (d * rr))
        eq = equilibrium(a, p, q, g, dl, J)
        if np.any(q + dl * p / (g + p) <= a) or np.any(a * eq[0] >= dl * eq[2]):
            continue
        used += 1
        share = rng.random((n, n)) ** 3 + .02
        share /= share.sum(1, keepdims=True)
        kinds, cc = 2 * rng.integers(0, 2, (n, n)), 10 ** rng.uniform(-1, 2, (n, n))
        E = np.concatenate(eq)

        def rhs(t, S):
            x, y, z = S.reshape(3, n)
            Jt = J * (x / eq[0]) * (share * phi_sat(kinds, cc, y[None, :], eq[1])).sum(1)
            return np.concatenate([a * (1 - x) - Jt + dl * z, Jt - rr * y, g * y - d * z])

        S0 = rng.dirichlet([1, .3, 1, .5], n)[:, :3].T.ravel() + 1e-6
        t = 60 / a.min()
        sol = solve_ivp(rhs, (0, t), S0, method="LSODA", rtol=1e-8, atol=1e-12)
        err = np.abs(sol.y[:, -1] / E - 1).max()
        ok += err < 1e-3
        if err >= 1e-3:
            slow.append(float(err))
    print(f"neither (T) nor (T') in any city: {ok} of {used} end at the equilibrium; others {slow}")


if __name__ == "__main__":
    {"lyapunov": lyapunov, "city": city, "local": local, "simulate": simulate}[sys.argv[1]]()
