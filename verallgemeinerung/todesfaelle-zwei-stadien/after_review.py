"""Points raised in the review pruefungen/pr-184.md, computed again with the model equations written out here.
1. Model I, realistic rates: time until the number of infected people stays within 5 % of its final value.
2. Model B, deaths only in the second stage, only the first stage infects: two equal cities that infect each other.
3. Model C, ring: infections per person in the second stage, share that reaches it, waves from two different starts."""
import numpy as np
from scipy.integrate import solve_ivp

from examples import BEST
from realistic import CASES, one_city, equilibrium_force
from model import derived
from shares import response


def settle(c, R0=3.0):
    """start: population without disease, 1 % infected (the review used an outbreak too, the exact start may differ)"""
    N, _, damp, slow, F = one_city(c, R0)
    r, rho, e = derived(c)
    X = equilibrium_force(c, R0)[1]
    x = X / R0
    a = F * x / r
    y = c["al"] * a / rho
    beta = F / (a + y)

    def f(t, u):
        s, p, q, z = u
        J = beta * s * (p + q)
        return [1 - (c["mu"] + c["nu"]) * s + c["dl"] * z - J, J - r * p, c["al"] * p - rho * q,
                c["ka"] * p + c["ga"] * q + c["nu"] * s - e * z]

    T = 12 * slow
    t = np.concatenate([np.linspace(0, 20, 20001), np.linspace(20, T, 40001)[1:]])
    q = solve_ivp(f, (0, T), [X, 0.01 * X, 0, c["nu"] * X / e], method="LSODA", t_eval=t, rtol=1e-9, atol=1e-12)
    dev = abs((q.y[1] + q.y[2]) / (a + y) - 1)
    return damp, slow, t[np.nonzero(dev > 0.05)[0][-1]], dev[-1]


def two_cities():
    c = dict(mu=0.0371, nu=0.0, dl=32.9, al=50.4, ka=0.0219, ga=0.0744, da=0.0, dy=9.63, eta=0.0)
    b, F = 0.0811, 7.47
    u, ga, _ = response(c, F, "B", b)
    beta = F / u[1]
    r, rho, e = c["al"] + c["ka"] + b, c["ga"] + b + c["dy"], c["dl"] + b
    A = np.array([[0, 0, 0, c["dl"]], [0, -r, 0, 0], [0, c["al"], -rho, 0], [0, c["ka"], c["ga"], -e]])
    A[0, 0] = -b

    def f(t, q):
        s = q.reshape(2, 4)
        s = s / s.sum(1, keepdims=True)
        J = beta * s[:, 0] * s[::-1, 1]
        d = s @ A.T + np.outer([b, b], [1, 0, 0, 0]) + J[:, None] * [-1, 1, 0, 0] + c["dy"] * s[:, 2:3] * s
        return d.ravel()

    q0 = np.tile(u, 2)
    J = np.array([(f(0, q0 + h) - f(0, q0 - h)) / 2e-7 for h in 1e-7 * np.eye(8)]).T
    P = np.linalg.svd(np.kron(np.eye(2), np.ones(4)))[2][2:]
    v = np.linalg.eigvals(P @ J @ P.T)
    print(f"2. B, two cities: threshold number {beta / r:.3f}, residual {abs(f(0, q0)).max():.0e}, "
          f"response of a/N {ga.max():.3f}, largest real part {v.real.max():.4f}")
    for m in ("LSODA", "Radau"):
        s = q0 * np.r_[1.001, 1, 1, 1, 0.999, 1, 1, 1]
        z = solve_ivp(f, (0, 3000), s, method=m, rtol=1e-10, atol=1e-13).y[:, -1].reshape(2, 4)
        print(f"   {m}: shares x a y z at the end", np.round(z / z.sum(1, keepdims=True), 4).tolist(),
              f"rest {abs(f(0, z.ravel())).max():.0e}")


def ring(n=60):
    c = dict(BEST)
    F = c.pop("F")
    c.update(nu=0.0, eta=0.0)
    r, rho, e = derived(c)
    u = response(c, F, "C")[0]
    beta = F / u[2]
    print(f"3. C, ring: share that reaches the second stage {c['al'] / r:.2e}, dies in the first {c['da'] / r:.2%}, "
          f"infections per person in the second stage {beta / rho:.0f}, threshold number {beta * c['al'] / (r * rho):.3f}")
    M = np.array([[-c["mu"], 0, 0, c["dl"]], [0, -r, 0, 0], [0, c["al"], -rho, 0], [0, c["ka"], c["ga"], -e]])
    A = M + np.array([[-F, 0, 0, 0], [F, 0, 0, 0], [0] * 4, [0] * 4])
    E = np.linalg.solve(A, [-1.0, 0, 0, 0])

    def f(t, q):
        s = q.reshape(n, 4)
        J = beta * s[:, 0] * np.roll(s[:, 2] / s.sum(1), 1)
        return (s @ M.T + np.outer(np.ones(n), [1, 0, 0, 0]) + J[:, None] * [-1, 1, 0, 0]).ravel()

    small = np.tile(E, (n, 1)) * (1 + 1e-3 * np.random.default_rng(1).standard_normal((n, 4)))
    burst = np.tile([1 / c["mu"], 0, 0, 0], (n, 1)).astype(float)
    burst[0, 1] = 0.01 / c["mu"]
    for name, s in (("small disturbance", small), ("outbreak in one city", burst)):
        q = solve_ivp(f, (0, 300), s.ravel(), method="LSODA", rtol=1e-8, atol=1e-13, t_eval=np.linspace(0, 300, 30001))
        Y = q.y[2::4] / E[2]
        for a, b in ((200, 250), (250, 300)):
            w = Y[:, a * 100:b * 100]
            print(f"   {name}, time {a} to {b}: y / equilibrium from {w.min():.3f} to {w.max():.3f}")


if __name__ == "__main__":
    print("1. model I, one city, R0 = 3, years")
    for name, c in CASES.items():
        alive = {**c, "da": 0.0, "dy": 0.0, "ka": c["ka"] + c["da"], "ga": c["ga"] + c["dy"]}
        d, s, t, end = settle(c)
        d0, s0, t0, end0 = settle(alive)
        print(f"   {name}: oscillation damped in {d:.2f}, slowest part {s:.1f}, infected within 5 % for good after "
              f"{t:.1f} (without deaths {t0:.1f}); distance at the end {end:.0e}, {end0:.0e}")
    two_cities()
    ring()
