"""Counterexample search, SAIRS with vaccination (stages a, y).
python search.py local cities seed   largest real part / modulus of an oscillating eigenvalue at the endemic equilibrium
python search.py control 1 seed      same for one city with 20 immune stages and vaccination: must be positive
python search.py simulate nets seed  random networks NOT covered by the theorem, distance to the equilibrium at the end
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import differential_evolution
from model import equilibrium, rhs, derived


def sairs(al, ka, ga, mu, nu, de, WA, WI):
    n = len(al)
    c = np.tile(np.arange(n), 2)
    t = np.zeros((2 * n, 2 * n))
    t[np.arange(n), n + np.arange(n)] = al
    return dict(city=c, b=np.r_[np.ones(n), np.zeros(n)], t=t, rho=np.r_[ka, ga], W=np.c_[WA, WI], mu=mu, nu=nu, de=de, pb=0 * mu)


def flow(P, n):
    def f(_, q):                                              # q = (x, I), z from the sum
        x, I = q[None, :n], q[None, n:]
        z = 1 - x - I[:, :n] - I[:, n:]
        dx, dI, _ = rhs(P, x, I, z)
        return np.r_[dx[0], dI[0]]
    return f


def jac(P, eq):
    """Exact Jacobian in the coordinates (x, a, y)."""
    x, I, z = eq
    n = len(x)
    f, d = P["W"] @ I, np.diag
    out = P["rho"] + P["mu"][P["city"]] + P["t"].sum(1)
    al = P["t"][np.arange(n), n + np.arange(n)]
    WA, WI = x[:, None] * P["W"][:, :n], x[:, None] * P["W"][:, n:]
    return np.block([[-d(P["mu"] + P["nu"] + P["de"] + f), -d(P["de"]) - WA, -d(P["de"]) - WI],
                     [d(f), WA - d(out[:n]), WI], [np.zeros((n, n)), d(al), -d(out[n:])]])


def osc(J):
    ev = np.linalg.eigvals(J)
    ev = ev[np.abs(ev.imag) > 1e-9 * np.abs(ev).max()]
    return 1.0 if len(ev) == 0 else -(ev.real / np.abs(ev)).max()


def local(v, n):
    r = np.exp(v)
    p = r[:6 * n].reshape(6, n)
    P = sairs(*p, r[6 * n:6 * n + n * n].reshape(n, n), r[6 * n + n * n:].reshape(n, n))
    eq = equilibrium(P)
    return 1.0 if eq is None or min(e.min() for e in eq) < 1e-10 else osc(jac(P, eq))


def control(v, _, k=20):
    """x' = de z_k - nu x - W x y, y' = W x y - y, z_1' = y + nu x - de z_1, z_i' = de (z_{i-1} - z_i)."""
    W, de, nu = np.exp(v)
    y = (1 - 1 / W * (1 + k * nu / de)) / (1 + k / de)
    if y <= 0:
        return 1.0
    J = np.zeros((k + 1, k + 1))                              # variables y, z_1..z_k, x = 1 - y - sum z
    J[0] = -W * y
    J[1] = -nu
    J[1, 0] += 1
    J[1, 1] -= de
    for i in range(2, k + 1):
        J[i, i - 1], J[i, i] = de, -de
    return osc(J)


def simulate(nets, seed):
    rng = np.random.default_rng(seed)
    used, worst = 0, 0.
    while used < nets:
        n = rng.integers(1, 4)
        ln = lambda *s: np.exp(rng.normal(0, 1.5, s))
        al, ka, ga, nu, de = ln(n), ln(n) * rng.choice([0, 1]), ln(n), ln(n) * rng.choice([1, 5]), ln(n)
        WA, WI = ln(n, n) * rng.choice([0, 1]), ln(n, n)
        if ((nu <= np.minimum(ka, ga)) | (ka == ga)).any():   # keep only cities outside the theorem
            continue
        P = sairs(al, ka, ga, ln(n) * rng.choice([0, .1]), nu, de, WA, WI)
        R0 = np.abs(np.linalg.eigvals(derived(P)[3])).max()
        P["W"] *= (1 + np.exp(rng.uniform(-2, 3))) / R0       # R0 between 1.14 and 21
        eq = equilibrium(P)
        slow = -np.linalg.eigvals(jac(P, eq)).real.max()
        e = np.r_[eq[0], eq[1]]
        q0 = rng.dirichlet([.3] * 4, n)
        f = flow(P, n)
        sol = solve_ivp(f, (0, 60 / slow), np.r_[q0[:, 0], q0[:, 1], q0[:, 2]], method="LSODA", rtol=1e-9, atol=1e-12)
        worst = max(worst, np.abs(sol.y[:, -1] - e).max())
        used += 1
    print(f"simulate seed {seed}: {used} networks outside the theorem, largest distance to the equilibrium at the end {worst:.1e}")


if __name__ == "__main__":
    mode, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if mode == "simulate":
        simulate(n, seed)
    else:
        dim = 3 if mode == "control" else 6 * n + 2 * n * n
        r = differential_evolution(control if mode == "control" else local, [(-6, 6)] * dim, args=(n,), seed=seed, popsize=6,
                                   maxiter={1: 150, 2: 50}.get(n, 25), tol=0, polish=False)
        print(f"{mode}, {n} cities, seed {seed}: largest Re/|.| of an oscillating eigenvalue = {-r.fun:.4g}")
