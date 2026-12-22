"""Own search for counterexamples to stability in the models of SATZ.md (pull request 57, head f71851d).  Floating point: hints only.

attack_dynamics.py spectrum MODEL    eigenvalues at the infected equilibrium, random networks, rates over many decades
attack_dynamics.py run MODEL [seed]  trajectories in logarithmic coordinates, starts down to y = 1e-14 and with nearly empty z
MODEL: I (condition A) | I_out (arbitrary death rates, A violated) | C | B (d <= b) | B_out (d > b) | D (control: must be flagged)
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp


def network(rng, model, n, spread):
    """Rates and a prescribed equilibrium (x, y, z).  Returns None if the draw is not admissible."""
    r10 = lambda s=spread: 10.0 ** rng.uniform(-s, s, n)
    P = dict(ga=r10(), de=r10())
    x, y = r10(), r10()
    if model == "D":
        mu = r10()
        P.update(b=mu * (1 + r10(1)), mu=mu)
        P["d"] = P["b"] * (1 + r10(1) * 3)                             # deaths outweigh births, so the disease can hold the city in check
        r, e = P["ga"] + P["d"] + P["mu"], P["de"] + P["mu"]
        den = 1 - P["de"] * P["ga"] / (r * e) - P["b"] / r - P["b"] * P["ga"] / (r * e)
        f = (P["b"] - P["mu"]) / den
        if not ((P["b"] > P["mu"]) & (den > 0)).all():
            return None
        x = r * y / f
        z = P["ga"] * y / e
        out = y
    elif model[0] == "B":
        P["b"] = r10()
        P["d"] = P["b"] * (rng.random(n) ** .3 if model == "B" else 10 ** rng.uniform(0, 2.5, n))
        y = 1 / (1 + 10.0 ** rng.uniform(-2, 3, n))
        e = P["de"] + P["b"] - P["d"] * y
        z = P["ga"] * y / e
        if not ((e > 0) & (y + z < 1)).all():
            return None
        x, r, out = 1 - y - z, P["ga"] + P["d"] + P["b"] - P["d"] * y, y
    else:
        m1, m2, m3 = r10(), r10(), r10()
        if model != "I_out":
            m2, m3 = m1 + m2 * rng.choice([1, 100]), m1 + m3 * rng.choice([0, 1])
        if model == "C":
            m3 = m1
        a, i = P["ga"] + m2 - m1, P["de"] + m3 - m1
        inside = (a > 0) & (i > 0) & (a * i >= P["ga"] * P["de"])
        if model == "I_out" and inside.all():
            return None
        P.update(m1=m1, m2=m2, m3=m3)
        r = P["ga"] + m2
        z = P["ga"] * y / (P["de"] + m3)
        P["L"] = m1 * x + r * y - P["de"] * z
        out = y / (x + y + z) if model == "C" else y
    W = 10.0 ** rng.uniform(-2, 2, (n, n)) * (rng.random((n, n)) < rng.choice([0, .4, 1]))
    ring = np.roll(np.eye(n), 1, 1)
    W = W + ring * (10.0 ** rng.uniform(-1, 2, n))[:, None]
    P["W"] = W * (r * y / x / (W @ out))[:, None]
    return P, np.concatenate([x, y, z])


def field(model, P, s):
    """s has shape (3 n, ...)."""
    x, y, z = np.split(s, 3)
    c = lambda k: P[k].reshape((-1,) + (1,) * (s.ndim - 1))
    ga, de = c("ga"), c("de")
    if model[0] == "B":                                                # homogeneous form: numbers, births b N, share infection, no natural deaths
        N, b = x + y + z, c("b")
        J = x * (P["W"] @ (y / N))
        g = c("d") * y / N - b                                         # subtract growth so that the total stays fixed
        return np.concatenate([b * N + de * z - J + g * x, J - (ga + c("d")) * y + g * y, ga * y - de * z + g * z])
    if model == "D":
        J = x * (P["W"] @ y)
        return np.concatenate([c("b") * (x + y + z) - c("mu") * x + de * z - J, J - (ga + c("d") + c("mu")) * y, ga * y - (de + c("mu")) * z])
    J = x * (P["W"] @ (y / (x + y + z) if model == "C" else y))
    return np.concatenate([c("L") - c("m1") * x + de * z - J, J - (ga + c("m2")) * y, ga * y - (de + c("m3")) * z])


def jac(model, P, eq):
    """Jacobian in logarithmic coordinates by complex steps."""
    s = eq[:, None] * np.exp(1j * 1e-30 * np.eye(len(eq)))
    return (field(model, P, s) / s).imag / 1e-30


def leading(model, A, n):
    ev = np.linalg.eigvals(A)
    if model[0] == "B":                                                # n neutral directions: the fixed total of each city
        ev = ev[np.argsort(np.abs(ev))[n:]]
    return ev


def draw(rng, model, n, spread):
    while (t := network(rng, model, n, spread)) is None:
        pass
    return t


if __name__ == "__main__":
    what, model = sys.argv[1:3]
    rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 11)
    if what == "spectrum":
        nets = 25000
        bad, worst = 0, -np.inf
        for _ in range(nets):
            n = int(rng.integers(2, 6))
            P, eq = draw(rng, model, n, rng.choice([.5, 1.5]))
            A = jac(model, P, eq)
            ev = leading(model, A, n)
            rel = ev.real.max() / np.abs(A).max()
            bad += rel > 1e-12
            worst = max(worst, rel)
        print(f"spectrum {model}: {nets} networks, eigenvalue with positive real part in {bad}, largest real part / norm {worst:.2e}")
    else:
        nets, away, failed, worst = 90, 0, 0, 0
        for _ in range(nets):
            n = int(rng.integers(1, 6)) if model != "D" else int(rng.integers(2, 6))
            P, eq = draw(rng, model, n, rng.choice([.4, .8]))
            slow = np.abs(leading(model, jac(model, P, eq), n).real).min()
            s = eq * 10.0 ** rng.normal(0, .7, 3 * n)
            kind = rng.integers(4)
            if kind == 1:
                s[n:2 * n] *= 10.0 ** rng.uniform(-14, -4)
            elif kind == 2:                                            # one infected city only, nobody immune
                s[n:] *= 1e-14
                s[n + rng.integers(n)] *= 1e10
            elif kind == 3:                                            # few susceptibles, many infected
                s[:n] *= 1e-6
                s[n:2 * n] *= 30
            if model[0] == "B":
                s = (s.reshape(3, n) / s.reshape(3, n).sum(0)).ravel()
            f = lambda t, q: field(model, P, np.exp(q)) * np.exp(-q)
            stop = lambda t, q: np.abs(q).max() - (60 if model == "D" else 650)   # D may run off; elsewhere y may get tiny and come back
            stop.terminal = True
            q, dist = np.log(s), np.inf
            ends = (60 / max(slow, .05),) if model == "D" else (60 / slow, 600 / slow)
            for T in ends:
                S = solve_ivp(f, (0, T), q, method="LSODA", rtol=1e-8, atol=1e-10, events=stop)
                q = S.y[:, -1]
                dist = np.abs(q - np.log(eq)).max()
                if dist < 1e-4 or not S.success or S.t_events[0].size:
                    break
            failed += not S.success
            away += dist > 1e-4
            worst = max(worst, dist)
        print(f"run {model}: {nets} networks, not at the equilibrium: {away} (integrator failures {failed}), largest final distance {worst:.1e}")
