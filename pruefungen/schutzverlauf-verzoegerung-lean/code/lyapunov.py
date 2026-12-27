"""Numbers for the extension to any size at the start, without Lean and without numpy.

1. System (6.1) from starts with other sizes than N = B / mu, zero included: the end of a long run against the equilibrium.
2. Along each course the function V of BEWEIS.md, section 7, may only grow by the integral of the error E0*|eps0|*exp(-mu t).
   Printed is the largest value of V(t) - V(s) - int_s^t error over s < t, which has to be 0 up to the error of the method,
   and the same without the error.
3. The largest distance from the equilibrium in [0, oo), for starts at distance zeta: it has to go to 0 with zeta.
"""
from math import exp, log, sin
from itertools import product


def endemic(p):
    B, mu, beta, alpha, gamma, delta, h = p
    i = (B / mu - (mu + gamma) / beta) / (1 + alpha * (mu + gamma) / beta + gamma / (mu + delta))
    return (mu + gamma) / beta * (1 + alpha * i), i, gamma / (mu + delta) * i


def course(p, S0, hist, R0, T, m):
    B, mu, beta, alpha, gamma, delta, h = p
    dt = h / m
    I = [hist(-h + k * dt) for k in range(m + 1)]  # I[k] is at time (k - m) * dt
    S, R = [S0], [R0]

    def f(s, i, r, id):
        v = beta * s * id / (1 + alpha * id)
        return B - mu * s - v + delta * r, v - (mu + gamma) * i, gamma * i - (mu + delta) * r
    for n in range(round(T / dt)):
        s, i, r = S[-1], I[-1], R[-1]
        a = f(s, i, r, I[n])
        b = f(s + dt * a[0], i + dt * a[1], r + dt * a[2], I[n + 1])
        S.append(s + dt * (a[0] + b[0]) / 2)
        I.append(i + dt * (a[1] + b[1]) / 2)
        R.append(r + dt * (a[2] + b[2]) / 2)
    return S, I, R, dt


def gap(c, x):
    return x - c - c * log(x / c)


def growth(p, S, I, R, dt, m):
    B, mu, beta, alpha, gamma, delta, h = p
    N, a = B / mu, mu + gamma
    rho, y1, z1 = (x / N for x in endemic(p))
    K = delta * (1 - rho) / (gamma + delta + mu)
    eps0 = (S[0] + I[m] + R[0]) / N - 1
    # start where T = 1 - y - z is at least half of the lower bound s0 of S / N from there on
    n0 = 1
    while True:
        s0 = min(S[n0:]) / N
        if abs(eps0) * exp(-mu * n0 * dt) <= s0 / 2 and I[n0] > 0:
            break
        n0 += 1
    E0 = rho * beta / alpha / (s0 / 2) + a * y1 / s0
    g = [gap(a * y1, a * x / N) if x > 0 else float("inf") for x in I]
    low, worst, past = float("inf"), 0.0, None
    low1, alone = float("inf"), 0.0
    for n in range(n0, len(S)):
        if past is None:
            past = dt * (sum(g[n:n + m + 1]) - (g[n] + g[n + m]) / 2)
        else:
            past += dt * (g[n + m] + g[n + m - 1] - g[n] - g[n - 1]) / 2
        y, z = I[n + m] / N, R[n] / N
        V = gap(rho, 1 - y - z) + K * gap(z1, z) + gap(y1, y) + past
        W = V + E0 * abs(eps0) / mu * exp(-mu * n * dt)  # has to be non-increasing
        low = min(low, W)
        worst = max(worst, W - low)
        low1 = min(low1, V)
        alone = max(alone, V - low1)
    return n0 * dt, alone, worst


base = (10, .02, .05, .1, .077, .03)
mild = (10, .02, .000388, .001, .077, .03)
starts = {"S = R = 0, I = 1": (0., lambda t: 1., 0.), "all 0 at time 0, infection before": (0., lambda t: -t, 0.),
          "ten times the size": (4000., lambda t: 500. + 100 * sin(t), 500.), "a tenth of the size": (30., lambda t: 10., 10.)}
for (rates, tag), h in product(((base, "R0 = 257.7"), (mild, "R0 = 2.0")), (2., 20.)):
    p = (*rates, h)
    e = endemic(p)
    print(f"{tag}, h = {h:g}, equilibrium " + " ".join(f"{x:.4f}" for x in e))
    for name, (S0, hist, R0) in starts.items():
        for m in (40,):
            S, I, R, dt = course(p, S0, hist, R0, 2500, m)
            t0, alone, worst = growth(p, S, I, R, dt, m)
            print(f"   {name}, step h/{m}: end {S[-1]:.4f} {I[-1]:.4f} {R[-1]:.4f}; from t = {t0:.1f} on V plus the rest of the"
                  f" error grows by at most {worst:.1e}, V alone by {alone:.1e}")
    for zeta in (30., 3., .3, .03):
        far = 0.
        for a, b, c in product((-1, 1), repeat=3):
            for hist in (lambda t: e[1] + b * zeta, lambda t: e[1] + b * zeta * sin(9 * t / h + 1)):
                S, I, R, dt = course(p, max(e[0] + a * zeta, 0), hist, e[2] + c * zeta, 1000, 40)
                far = max(far, max(abs(x - e[0]) for x in S), max(abs(x - e[1]) for x in I[40:]), max(abs(x - e[2]) for x in R))
        print(f"   start at distance {zeta:g}: largest distance later {far:.4f}")
