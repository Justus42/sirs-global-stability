"""Search for a counterexample to Conjecture 15 by simulation (numerical hint only, no proof).

Original model, one city, R0 > 1, parameters outside the known cases: nu > kappa != gamma (gap 1) or
kappa > gamma with delta (kappa - nu) >= (gamma - nu)(alpha + kappa - nu) (gap 2). Half of the parameter sets are
the most weakly damped of 100 draws. Starts include almost no infected and only stage 1 or stage 2 infected.
Control: the same code with waning in 12 steps instead of one, where sustained oscillations are known to occur.
Usage: python3 counterexample_search.py SEED SECONDS
"""
import sys
import time
import warnings

import numpy as np
from scipy.integrate import solve_ivp

warnings.filterwarnings('ignore')
rng = np.random.default_rng(int(sys.argv[1]))
STARTS = [(.99, 1e-8, 1e-10), (.99, 1e-10, 1e-8), (.01, .98, 1e-6), (.01, 1e-6, .98), (1e-4, 1e-6, 1e-6), (.3, .3, .3)]


def field(t, w, k, n):
    al, ka, ga, de, mu, nu, bA, bI = k
    S, a, y, R = w[0], np.exp(w[1]), np.exp(w[2]), w[3:]
    f = bA * a + bI * y
    d = np.empty_like(w)
    d[0] = mu - (f + mu + nu) * S + n * de * R[-1]
    d[1] = f * S / a - (al + ka + mu)
    d[2] = al * a / y - (ga + mu)
    d[3:] = -(n * de + mu) * R
    d[3] += ka * a + ga * y + nu * S
    d[4:] += n * de * R[:-1]
    return d


def equilibrium(k, n):
    al, ka, ga, de, mu, nu, bA, bI = k
    S = (al + ka + mu) / (bA + bI * al / (ga + mu))
    stay = (n * de / (n * de + mu)) ** np.arange(n) / (n * de + mu)
    y = al / (ga + mu)
    a = (1 - S - nu * S * stay.sum()) / (1 + y + (ka + ga * y) * stay.sum())
    return np.r_[S, a, y * a, (ka * a + ga * y * a + nu * S) * stay]


def spectrum(k, n, w):
    J = np.empty((len(w), len(w)))
    for j in range(len(w)):
        h = np.zeros(len(w))
        h[j] = 1e-5 * (1 if j in (1, 2) else w[j])
        J[:, j] = (field(0, w + h, k, n) - field(0, w - h, k, n)) / (2 * h[j])
    return np.linalg.eigvals(J)


def draw(gap, n):
    while True:
        al, ka, ga, de, mu, nu = np.exp(rng.uniform(-3, 3, 6))
        mu *= rng.integers(2) * rng.random()
        if gap == 0:
            nu = 0
        if gap == 1 and nu <= ka or gap == 2 and not (ka > ga and nu < ka and de * (ka - nu) >= (ga - nu) * (al + ka - nu)):
            continue
        q, xs = rng.random(), 1 - 10 ** rng.uniform(-2.5, -.05)
        X0 = (mu + de) / (mu + nu + de) if n == 1 else 1
        r, g = al + ka + mu, ga + mu
        k = al, ka, ga, de, mu, nu, (1 - q) * r / (xs * X0), q * r * g / (al * xs * X0)
        e = equilibrium(k, n)
        if e.min() > 1e-9:
            w = e.copy()
            w[1:3] = np.log(e[1:3])
            ev = spectrum(k, n, w)
            ev = np.delete(ev, np.argmin(np.abs(ev + mu)))  # total population, always decays at rate mu
            return k, w, ev, np.max(ev.real / np.abs(ev))


def run(gap, n, seconds):
    end, sets, sims, away, fail, damp = time.time() + seconds, 0, 0, 0, 0, []
    while time.time() < end:
        weak = sets % 2
        k, w, ev, m = max((draw(gap, n) for _ in range(100 if weak else 1)), key=lambda c: c[3])
        sets += 1
        damp.append(m)
        slow = np.sort(np.abs(ev.real))[0]
        for s in STARTS:
            start = np.r_[s[0], np.log(s[1:]), (1 - sum(s)) / n * np.ones(n)]
            T = 40 / slow + 60 / min(k[:4])
            sol = solve_ivp(field, (0, T), start, 'LSODA', args=(k, n), rtol=1e-7, atol=1e-9, t_eval=np.linspace(.9 * T, T, 40))
            sims += 1
            if not sol.success:
                fail += 1
            elif np.abs(sol.y - w[:, None]).max() > 1e-3:
                away += 1
    print(f'  parameter sets {sets}, runs {sims}, not at the equilibrium at the end {away}, integrator failures {fail}, '
          f'largest Re/|lambda| {max(damp):.4f}')


if __name__ == '__main__':
    sec = float(sys.argv[2]) / 3
    for name, gap, n in (('gap 1', 1, 1), ('gap 2', 2, 1), ('control, 12 waning steps', 0, 12)):
        print(name)
        run(gap, n, sec)
