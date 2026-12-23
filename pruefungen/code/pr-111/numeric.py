"""Floating point search for counterexamples (hint, not proof).
  numeric.py bound SEED    integrated inequality of step 3 along trajectories; control: c multiplied by 50
  numeric.py sim SEED      convergence for all rates, starts near y = 0 included; control: chain of immune stages
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

# g(y)/y instead of g(y), so that y may become as small as it likes
G = {
    "y": lambda y, k: 1.0,
    "y/(1+ky)": lambda y, k: 1 / (1 + k * y),
    "(1-exp(-ky))/k": lambda y, k: -np.expm1(-k * y) / (k * y) if k * y > 1e-12 else 1.0,
    "min(y,1/k)": lambda y, k: min(1.0, 1 / (k * y)) if k * y > 1e-12 else 1.0,
    "y/(1+ky^2), not monotone": lambda y, k: 1 / (1 + k * y * y),
}


def draw(rng):
    mS, mI, mR, ga, de = 10 ** rng.uniform(-3, 1, 5)
    nu = 0.0 if rng.random() < 0.4 else 10 ** rng.uniform(-3, 1.5)
    name = list(G)[rng.integers(len(G))]
    k = 10 ** rng.uniform(-1, 2)
    R0 = 1 + 10 ** rng.uniform(-1.5, 1.7)
    a, r, e = mS + nu, ga + mI, de + mR
    L, M = r * e - ga * de, a * e - de * nu
    x0 = mS * e / M
    W = R0 * r / x0
    f = lambda y: W * (x0 - L / M * y) * G[name](y, k) - r
    ys = brentq(f, 1e-13, x0 * M / L, xtol=1e-16, rtol=1e-14)
    xs = x0 - L / M * ys
    return dict(mS=mS, a=a, r=r, e=e, ga=ga, de=de, nu=nu, L=L, M=M, W=W, x0=x0, name=name, k=k, R0=R0,
                star=np.array([xs, ys, (ga * ys + nu * xs) / e]))


def jac(m):
    x, y, z = m["star"]
    g = lambda t: t * G[m["name"]](t, m["k"])
    d = (g(y * (1 + 1e-6)) - g(y * (1 - 1e-6))) / (2e-6 * y)
    F = m["W"] * g(y)
    return np.array([[-m["a"] - F, -m["W"] * x * d, m["de"]], [F, m["W"] * x * d - m["r"], 0], [m["nu"], m["ga"], -m["e"]]])


def rhs(m):
    g, W, k = G[m["name"]], m["W"], m["k"]

    def f(t, u):  # u = (x, ln y, z, ...)
        x, y, z = u[0], np.exp(u[1]), u[2]
        f1 = W * x * g(y, k)
        return [m["mS"] - m["a"] * x + m["de"] * z - f1 * y, f1 - m["r"], m["ga"] * y + m["nu"] * x - m["e"] * z]
    return f


class TooMany(Exception):
    pass


def integrate(f, T, u0, atol, cap=200000):
    """LSODA, then Radau if LSODA fails or needs more than cap evaluations.  None if both fail."""
    for method in ("LSODA", "Radau"):
        count = [0]

        def g(t, u):
            count[0] += 1
            if count[0] > cap:
                raise TooMany
            return f(t, u)
        try:
            s = solve_ivp(g, (0, T), u0, method=method, rtol=1e-9, atol=atol)
        except (TooMany, ValueError):
            continue
        if s.success:
            return s
    return None


def start(rng, m):
    kind = rng.integers(4)
    if kind == 0:   # almost no infection
        return [m["x0"], np.log(10 ** rng.uniform(-14, -6)), m["nu"] * m["x0"] / m["e"]]
    if kind == 1:   # almost no infection, everything else arbitrary
        return [10 ** rng.uniform(-4, 1), np.log(10 ** rng.uniform(-14, -6)), 10 ** rng.uniform(-4, 1)]
    if kind == 2:   # nobody susceptible, many infected
        return [0.0, np.log(10 ** rng.uniform(-2, 1)), 10 ** rng.uniform(-4, 1)]
    return [10 ** rng.uniform(-3, 1), np.log(10 ** rng.uniform(-3, 1)), 10 ** rng.uniform(-3, 1)]


def sim(seed, n=1500):
    rng = np.random.default_rng(seed)
    worst, unstable, failed, bad = 0.0, 0, 0, 0
    for _ in range(n):
        m = draw(rng)
        ev = np.linalg.eigvals(jac(m)).real.max()
        unstable += ev >= 0
        T = 45 / min(-ev, 10) + 60 / min(m["r"] * (m["R0"] - 1), 10) + 40 / min(m["a"], m["e"], m["M"] / (m["a"] + m["e"]))
        s = integrate(rhs(m), T, start(rng, m), 1e-13)
        if s is None:
            failed += 1
            continue
        u = s.y[:, -1]
        d = np.max(np.abs(np.array([u[0], np.exp(u[1]), u[2]]) / m["star"] - 1))
        bad += d > 1e-3
        worst = max(worst, d)
    print(f"sim seed {seed}: {n} runs, unstable equilibria {unstable}, integrator failed {failed}, not converged {bad}, largest relative distance {worst:.1e}")
    # control: same test on a model known to oscillate, a chain of N immune stages without births
    N, ga, W, de, hit, tot = 20, 1.0, 2.0, 1.08, 0, 6

    def chain(t, u):
        y, z = np.exp(u[0]), u[1:]
        x = 1 - y - z.sum()
        dz = np.empty(N)
        dz[0] = ga * y - de * z[0]
        dz[1:] = de * (z[:-1] - z[1:])
        return np.concatenate([[W * x - ga], dz])
    ys = (1 - ga / W) / (1 + N * ga / de)
    for _ in range(tot):
        s = solve_ivp(chain, (0, 3000), np.concatenate([[np.log(ys) + rng.uniform(-1, 1)], np.full(N, ga * ys / de)]), method="LSODA", rtol=1e-9, atol=1e-13)
        hit += np.max(np.abs(np.exp(s.y[0, s.t > 2500]) / ys - 1)) > 1e-3
    print(f"  control, {N} immune stages: not converged {hit} of {tot}")


def bound(seed, n=400):
    """V(y(T)) + (W c/2) int (y-y*)^2 <= V(y(0)) + W/(2c) int theta^2, theta from the homogeneous system."""
    rng = np.random.default_rng(seed)
    om = np.concatenate([[0], np.logspace(-6, 6, 6000)])
    viol, ctrl, failed = 0, 0, 0
    for _ in range(n):
        m = draw(rng)
        H = ((1j * om + m["r"]) * (1j * om + m["e"]) - m["ga"] * m["de"]) / ((1j * om + m["a"]) * (1j * om + m["e"]) - m["de"] * m["nu"])
        c = min(H.real.min(), 1.0) * 0.999
        xs, ys, zs = m["star"]
        g, k = G[m["name"]], m["k"]
        f = rhs(m)
        u0 = start(rng, m)

        def full(t, u):
            y = np.exp(u[1])
            th, om2 = u[3], u[4]
            dx, dl, dz = f(t, u)
            return [dx, dl, dz, -m["a"] * th + m["de"] * om2, m["nu"] * th - m["e"] * om2, (y - ys) ** 2, th * th, (y - ys) / g(y, k) * dl]
        T = 30 / min(m["a"], m["e"], m["M"] / (m["a"] + m["e"]), m["r"] * (m["R0"] - 1))
        s = integrate(full, T, list(u0) + [u0[0] - xs + np.exp(u0[1]) - ys, u0[2] - zs, 0, 0, 0], 1e-14)
        if s is None:
            failed += 1
            continue
        I, Th, dV = s.y[5], s.y[6], s.y[7]           # dV = V(y(t)) - V(y(0))
        lhs, right = dV + m["W"] * c / 2 * I, m["W"] / (2 * c) * Th
        scale = np.abs(dV) + right + m["W"] * c / 2 * I + 1e-12
        viol += np.any(lhs - right > 1e-6 * scale)
        ctrl += np.any(dV + m["W"] * 50 * c / 2 * I - m["W"] / (100 * c) * Th > 1e-6 * scale)
    print(f"bound seed {seed}: {n} runs, integrator failed {failed}, violated {viol};  control (50 c): violated {ctrl}")


if __name__ == "__main__":
    {"sim": sim, "bound": bound}[sys.argv[1]](int(sys.argv[2]))
