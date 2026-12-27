"""Floating point controls for SATZ.md (no proof).

1. Lemma 1: G_x(p) > G_x(r) type separation, i.e. Q_minus(x) < Q_plus(x) on a grid, both nonincreasing.
2. The quadratic identity and monotone function used in its proof.
3. The mean value inequality <m(r)(Z - T r)> >= 0 and (*) for random periodic infection histories.
   Negative control: a gamma law of shape 6, where (*) must fail for some history.
4. Births and deaths: formula (8) for psi_mu, and part 3 for min(zeta, Exp(mu)).
   Negative control: three exponential stages (SEIRS) with small mu, where (C) fails.
"""
import numpy as np

rng = np.random.default_rng(16)
U = np.concatenate([np.geomspace(1e-9, 0.02, 2000), np.linspace(0.02, 1, 5001)[1:]])


def phi(x, S, rho):
    return (1 - x) * (1 - rho / S) - (1 - rho) * np.log(S / rho)


def q_bounds(x, rho):
    G = phi(x, U, rho) / np.where(U == x, np.nan, U - x)
    lo = np.nanmax(G[U > x])
    hi = np.nanmin(G[U < x]) if (U < x).any() else np.inf
    return lo, hi


gap, mono = np.inf, True
for rho in np.concatenate([np.geomspace(1e-4, 0.05, 12), np.linspace(0.08, 0.995, 30)]):
    xs = np.concatenate([np.linspace(-3, 0, 7), np.geomspace(1e-5, 0.05, 12), np.linspace(0.0612, 0.9951, 60)])
    b = np.array([q_bounds(x, rho) for x in xs])
    away = np.abs(xs - rho) > 0.02 * rho
    gap = min(gap, ((b[:, 1] - b[:, 0]) / (1 + np.abs(b[:, 0])))[away].min())
    mono &= bool((np.diff(b[:, 0]) <= 1e-9 * (1 + abs(b[1:, 0]))).all())
    fin = np.isfinite(b[:, 1])
    mono &= bool((np.diff(b[fin, 1]) <= 1e-9 * (1 + abs(b[fin, 1][1:]))).all())
print("1. smallest relative gap Q_plus - Q_minus:", f"{gap:.3e}", " both nonincreasing:", mono)

err = 0
for _ in range(20000):
    p, x = np.sort(rng.uniform(0.001, 0.999, 2))
    rho = rng.uniform(0.001, 0.999)
    f, g, e, M = 1 - x, 1 - p, 1 - rho, 1 - p - np.log(p)
    N = f * phi(x, p, rho) + (x - p) * phi(x, 1.0, rho)
    err = max(err, abs(N - (-rho * g / p * f * f + e * M * f + g * e * np.log(rho))) / (1 + rho * g / p * f * f))
    assert N < 1e-12
print("2. largest error of the quadratic identity:", f"{err:.1e}", " N < 0 in all samples")


def histories(n):
    """Periodic J >= 0 on n points: narrow pulses of random mass on a small background."""
    t = np.arange(n) / n
    J = np.full(n, 10 ** rng.uniform(-5, -0.5))
    for _ in range(rng.integers(1, 6)):
        d = (t - rng.uniform() + 0.5) % 1 - 0.5
        wd = 10 ** rng.uniform(-2.3, -0.7)
        J += 10 ** rng.uniform(-1, 1) * np.exp(-0.5 * (d / wd) ** 2) / wd
    return J


def run(fhat, T, trials, n=4096):
    psi_min, mv_min = np.inf, np.inf
    for _ in range(trials):
        per = T * 10 ** rng.uniform(-1, 1.3)
        J = histories(n)
        z = 2j * np.pi * np.fft.fftfreq(n, per / n)
        fh = fhat(z)
        Ph = np.empty(n, complex)
        Ph[1:], Ph[0] = (1 - fh[1:]) / z[1:], T
        Jh = np.fft.fft(J)
        Z, r = np.fft.ifft(Ph * Jh).real, np.fft.ifft(fh * Jh).real
        c = (1 - 10 ** rng.uniform(-4, -0.05)) / Z.max()
        J, Z, r = c * J, c * Z, c * r
        S = 1 - Z
        psi_min = min(psi_min, np.log((J / S).mean()) + np.log(S).mean() - np.log(J.mean()))
        for m in (r, np.log(r), -1 / r, np.tanh(8 * (r / np.median(r) - 1))):
            mv_min = min(mv_min, (m * (Z - T * r)).mean() / (np.abs(m).mean() * Z.mean()))
    return psi_min, mv_min


print("3. law of zeta                     min ln<F>+<ln S>-ln<J>    min <m(r)(Z-Tr)> (normalised)")
for name, f, T in (
    ("exp + exp, rates 1 and 1", lambda z: 1 / (1 + z) ** 2, 2.0),
    ("exp + exp, rates 1 and 1/30", lambda z: 1 / ((1 + z) * (1 + 30 * z)), 31.0),
    ("gamma, shape 1.2", lambda z: (1 + z) ** -1.2, 1.2),
    ("gamma, shape 1.5", lambda z: (1 + z) ** -1.5, 1.5),
    ("gamma, shape 2", lambda z: (1 + z) ** -2.0, 2.0),
    ("control: gamma, shape 6", lambda z: (1 + z) ** -6.0, 6.0),
):
    a, b = run(f, T, 3000)
    print(f"   {name:32s} {a:12.3e} {b:28.3e}")


def killed(P, mu):
    """Laplace transform and mean of min(zeta, Exp(mu)), P the Laplace transform of the curve P(t)."""
    return (lambda z: 1 - z * P(z + mu)), P(mu)


def curve(fhat):
    return lambda z: (1 - fhat(z)) / z


def seirs(z):
    return 0.3 / ((3 + z) * (1 + z) * (0.1 + z))


err = 0
for f in (lambda z: 1 / ((1 + z) * (1 + 30 * z)), lambda z: (1 + z) ** -1.5, seirs):
    for mu in (0.02, 0.5):
        z = np.geomspace(0.01, 100, 50)
        fm = killed(curve(f), mu)[0](z)
        psi = (1 - f(z + mu)) / ((z + mu) * f(z + mu))
        err = max(err, np.abs((1 - fm) / (z * fm) / (psi / (1 + mu * psi)) - 1).max())
print("4. largest relative error of formula (8):", f"{err:.1e}")
for name, P, mu in (
    ("exp + exp, 1 and 1/30, mu 0.02", curve(lambda z: 1 / ((1 + z) * (1 + 30 * z))), 0.02),
    ("gamma, shape 1.5, mu 0.05", curve(lambda z: (1 + z) ** -1.5), 0.05),
    ("lifelong immunity, mu 0.02", lambda z: 1 / z, 0.02),
    ("SEIRS 3, 1, 1/10, mu 0.5", curve(seirs), 0.5),
    ("control: SEIRS, mu 0.02", curve(seirs), 0.02),
):
    fm, Tm = killed(P, mu)
    a, b = run(fm, Tm, 3000)
    print(f"   {name:32s} {a:12.3e} {b:28.3e}")
