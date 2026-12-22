"""Trajectories, spectra and extinction for the vaccinated network model (review of PR 56).

python trajectories.py sim seed      covered networks, R0 > 1, fast vaccination, starts outside the set z >= 0 included
python trajectories.py simB seed     the same for part B, SAIRS networks with nu <= ka
python trajectories.py ext seed      R0 <= 1 for arbitrary stage networks, including R0 = 1
python trajectories.py local seed    spectrum at the endemic equilibrium, SAIRS and SEIRS networks, arbitrary rates
python trajectories.py control 0     positive control: three stages with vaccination, outside the theorem, unstable
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import differential_evolution
from net import Net, general, sairs, irreducible
from lyap import drawB


def run(N, x0, I0, T, tol=1e-9):
    n = N.n

    def fun(_, q):
        a, b = N.rhs(q[None, :n], q[None, n:])
        return np.r_[a[0], b[0]]
    J = lambda _, q: N.jacobian(q[:n], q[n:])
    return solve_ivp(fun, (0, T), np.r_[x0, I0], method="LSODA", jac=J, rtol=tol, atol=1e-14)


def start(rng, N, kind):
    """kind 0: spread out; 1: almost everybody susceptible (z < 0 if vaccination is fast), one stage with few infected; 2: almost all infected."""
    x, I = np.zeros(N.n), np.zeros(N.m)
    if kind == 1:
        x[:] = 1
        q = rng.integers(N.m)
        I[q] = 10**rng.uniform(-8, -2)
        x[N.city[q]] -= I[q]
    else:
        for i in range(N.n):
            q = np.flatnonzero(N.city == i)
            w = rng.dirichlet(np.r_[.3, np.full(len(q), 3. if kind == 2 else .3), .3])
            x[i], I[q] = w[0], w[1:-1]
    return x, I


def can_infect(N, I):
    w = np.linalg.solve(N.M.T, N.W.T)                                          # expected infections caused from stage q
    return (w.sum(1) * I).sum() > 1e-300


def sim(seed, nets=120, partB=False):
    rng = np.random.default_rng(seed)
    used = neg = fails = 0
    worst, low, nus = 0, 9, []
    while used < nets:
        N = drawB(rng) if partB else general(rng, True, fast=(-1, 4) if rng.random() < .8 else (0, 0), nmax=3, mmax=3)
        N = N.scaled(1 + 10**rng.uniform(-2, 1.3))
        eq = N.equilibrium()
        if eq is None:
            continue
        ev = np.linalg.eigvals(N.jacobian(*eq)).real.max()
        x0, I0 = start(rng, N, rng.integers(3))
        if not can_infect(N, I0):
            continue
        if ev >= 0:
            print("UNSTABLE", ev, vars(N))
        sol = run(N, x0, I0, 60 / abs(ev))
        d = np.abs(np.r_[sol.y[:N.n, -1] / eq[0], sol.y[N.n:, -1] / eq[1]] - 1).max()
        used += 1
        fails += d > 1e-4 or not sol.success
        worst = max(worst, d)
        low = min(low, N.R0)
        rho = np.array([N.rho[N.city == i].min() for i in range(N.n)])
        neg += (x0 / N.X + (I0 @ N.S) / N.X > np.where(N.nu > rho, (N.mu + N.nu + N.de) / (N.de + rho + N.mu), 1)).any()
        nus += list(N.nu / rho)
    print(f"sim{'B' if partB else ''} seed {seed}: {used} networks, starts with some z < 0: {neg}, nu/rho up to {max(nus):.1e}, smallest R0 {low:.4f}, "
          f"not at the equilibrium at the end: {fails}, largest relative distance {worst:.1e}")


def ext(seed, nets=90):
    rng = np.random.default_rng(seed)
    used, worst, bad, fail_id, ident, naive = 0, {}, 0, 0, 0., 0.
    while used < nets:
        N = general(rng, False, fast=(-1, 3), nmax=3, mmax=3)
        R0 = [1., .99, .5][used % 3]
        N = N.scaled(R0)
        x0, I0 = start(rng, N, rng.integers(3))
        # identity (6) at random states, in the scaled variables, with the Perron vector of the scaled and of the unscaled matrix
        Ks = N.K * N.X[None] / N.X[:, None]
        for name, M in (("s", Ks), ("u", N.K)):
            w, V = np.linalg.eig(M.T)
            l = np.abs(V[:, np.argmax(w.real)].real)
            x, I = rng.random((5, N.n)), rng.random((5, N.m)) * 10**rng.uniform(-3, 0, (5, N.m))
            dI = N.rhs(x, I)[1]
            Ws, Is, dIs = N.W * N.X[N.city], I / N.X[N.city], dI / N.X[N.city]
            E = np.linalg.solve(N.M.T, Ws.T)                                   # stage x city: infections still to come
            left, f = dIs @ E @ l, Is @ Ws.T
            right = (l * f * (R0 * x / N.X - 1)).sum(1)
            err = np.abs(left - right).max() / (l * f * (R0 * x / N.X + 1)).sum(1).max()
            if name == "s":
                ident = max(ident, err)
            else:
                naive = max(naive, err)
        ev = np.sort(np.abs(np.linalg.eigvals(N.jacobian(N.X, 0 * N.dur)).real))
        slow = ev[1] if R0 == 1 else ev[0]
        T = (1e5 if R0 == 1 else 60) / slow
        sol = run(N, x0, I0, T)
        size = (sol.y[N.n:, -1]).sum() + np.abs(sol.y[:N.n, -1] / N.X - 1).max()
        worst[R0] = max(worst.get(R0, 0), size)
        fail_id += not sol.success
        used += 1
    print(f"ext seed {seed}: {used} networks with arbitrary rates; infected + distance of x from X at the end, by R0: "
          + ", ".join(f"{k}: {v:.1e}" for k, v in worst.items()) + f"; solver failures {fail_id}; identity (6): error {ident:.0e} with the Perron "
          f"vector of the scaled matrix, {naive:.0e} with that of K as defined in section 3")


def leading(N):
    eq = N.equilibrium()
    if eq is None:
        return None
    ev = np.linalg.eigvals(N.jacobian(*eq))
    return (ev.real / np.abs(ev)).max(), ev.real.max()


def local(seed, nets=3000):
    rng = np.random.default_rng(seed)
    used, worst = 0, -9.
    while used < nets:
        n = rng.integers(1, 6)
        ln = lambda *s: np.exp(rng.normal(0, 2.5, s))
        z = lambda q: rng.random(n) < q
        WA, WI = ln(n, n) * (rng.random((n, n)) < .5) * (rng.random() < .6), ln(n, n) * (rng.random((n, n)) < .5)
        if not irreducible(WA + WI):
            continue
        N = sairs(ln(n), ln(n) * z(.6), ln(n), ln(n) * z(.5), ln(n) * rng.choice([1, 100], n), ln(n), WA, WI)
        N = N.scaled(1 + 10**rng.uniform(-3, 2))
        got = leading(N)
        if got is None:
            continue
        used += 1
        worst = max(worst, got[0])

    def goal(q):                                                               # one and two cities, searched on purpose
        n = 1 if len(q) == 9 else 2
        r = np.exp(q[:6 * n]).reshape(6, n)
        rest = np.exp(q[6 * n:-1])
        WA, WI = rest[:n * n].reshape(n, n), rest[n * n:].reshape(n, n)
        N = sairs(*r[:3], r[3], r[4], r[5], WA, WI).scaled(1 + np.exp(q[-1]))
        eq = N.equilibrium()
        if eq is None:
            return 1.
        ev = np.linalg.eigvals(N.jacobian(*eq))
        ev = ev[np.abs(ev.imag) > 1e-8 * np.abs(ev)]
        return 1. if len(ev) == 0 else -(ev.real / np.abs(ev)).max()
    best = differential_evolution(goal, [(-7, 7)] * 9, seed=seed, popsize=8, maxiter=60, polish=False).fun
    print(f"local seed {seed}: {used} SAIRS/SEIRS networks, 1 to 5 cities, largest Re/|ev| {worst:.2e}; "
          f"directed search in one city, largest Re/|ev| of an oscillating eigenvalue {-best:.2e}")


def control():
    nu = 1e-3
    T = np.zeros((3, 3))
    T[0, 1], T[1, 2] = 300, 1
    N = Net([0, 0, 0], [1., 0, 0], T, np.array([nu, nu, 1 + nu]), [[321., 0, 0]], np.zeros(1), np.array([nu]), np.ones(1), np.zeros(1))
    x, I = N.equilibrium()
    ev = np.linalg.eigvals(N.jacobian(x, I))
    sol = run(N, x * .99, I, 3000)
    late = sol.y[0, sol.t > 2700]
    print(f"control: three stages, nu > 0, not one rate: R0 {N.R0:.3f}, largest real part {ev.real.max():.4f}, "
          f"x keeps moving between {late.min():.3f} and {late.max():.3f} (x* = {x[0]:.3f})")


mode, seed = sys.argv[1], int(sys.argv[2])
sim(seed, partB=True) if mode == "simB" else control() if mode == "control" else dict(sim=sim, ext=ext, local=local)[mode](seed)
