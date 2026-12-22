"""Do trajectories settle where the theorem does not apply?

  python3 simulate.py KIND SEED SECONDS     KIND: notD, not6, control (g overproportional)
Half of the networks are one-way rings of 3 to 8 equal cities started with a travelling wave.  A run counts as settled when
max |ln(y/y*)|, |x-x*| fall below 1e-3; the horizon grows up to 30000 slow time units.  Only a hint.
"""
import sys
import time
import numpy as np
from scipy.integrate import solve_ivp
from common import equilibrium, network, rates, rho, saturation, susceptibility


def main():
    kind, seed, secs = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    rng = np.random.default_rng(seed)
    t0, total, settled, failed, rest = time.time(), 0, 0, 0, []
    while time.time() - t0 < secs:
        ring = rng.random() < .5
        n = rng.integers(3, 9) if ring else rng.integers(1, 5)
        k = "not6" if kind == "control" else kind
        if ring:
            par = np.repeat(rates(rng, 1, k), n, axis=1)
            x, y, z, J = (np.repeat(v[:1], n) for v in equilibrium(rng, par))
            share = np.roll(np.eye(n), 1, axis=1)
            st = rng.bit_generator.state
            f1 = susceptibility(rng, x[:1])
            f = lambda t: np.array([f1(t[i:i + 1])[0] for i in range(n)])
            G = lambda t: np.maximum(t, 0) / y
        else:
            par = rates(rng, n, k)
            x, y, z, J = equilibrium(rng, par)
            share, f, G = network(rng, n), susceptibility(rng, x), saturation(rng, y)
        a, r, d, g, dl = par
        if kind == "control":
            G = lambda t: (np.maximum(t, 0) / y) ** 2.5
        fs = f(x)

        start = time.time()

        def rhs(t, s):
            if time.time() - start > 3:
                raise TimeoutError
            X, Y, Z = s[:n], np.exp(np.minimum(s[n:2 * n], 50)), s[2 * n:]
            Jn = f(X) / fs * (share @ G(Y)) * J
            return np.r_[a * (1 - X) - Jn + dl * Z, Jn / Y - r, g * Y - d * Z]
        phase = 2 * np.pi * np.arange(n) / n
        if ring:
            X0 = np.clip(x * (1 + .9 * np.cos(phase)), 1e-3, .95)
            Y0 = y * np.exp(rng.uniform(.5, 3) * np.cos(phase + rng.uniform(0, 6.3)))
            Z0 = z * (1 + .9 * np.cos(phase + rng.uniform(0, 6.3)))
        else:
            X0, Y0, Z0 = (rng.dirichlet([.5, .5, .5], n) + 1e-6).T
        s, unit, dist = np.r_[X0, np.log(Y0), Z0], 1 / np.minimum(rho(r, d, g, dl), a).min(), 9.0
        seen = []
        for hor in (30, 300, 3000, 30000):
            try:
                sol = solve_ivp(rhs, (0, hor * unit), s, method="LSODA", rtol=1e-7, atol=1e-9)
            except TimeoutError:
                sol = None
            if sol is None or sol.status != 0 or not np.isfinite(sol.y[:, -1]).all():
                dist = np.nan
                break
            s = sol.y[:, -1]
            dist = max(np.abs(s[n:2 * n] - np.log(y)).max(), np.abs(s[:n] - x).max())
            tail = sol.y[n, len(sol.t) // 2:]
            seen.append((round(float(dist), 4), round(float(np.ptp(tail)), 4)))
            if dist < 1e-3:
                break
        total += 1
        if np.isnan(dist):
            failed += 1
        elif dist < 1e-3:
            settled += 1
        else:
            rest.append((round(float(dist), 4), "ring" if ring else "net", int(n), par[:, 0].round(4).tolist(), float(x[0].round(4)), seen))
    print(f"{kind} seed {seed}: {total} networks, settled {settled}, integration stopped {failed}, not settled {len(rest)}")
    if kind != "control":
        for q in rest[:8]:
            print("   ", q)


main()
