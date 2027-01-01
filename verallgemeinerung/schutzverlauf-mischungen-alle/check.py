"""Floating point checks of SATZ.md. They are hints, not part of the proof.

1. The pointwise inequality (4) at random points, and its equality case.
2. Periodic courses, computed mode by mode (Fourier): the two inequalities (2) and (3), the balance (6), and the result.
3. Controls: times of protection that are not mixtures of exponential times must violate (2), and the claim must fail if the
   constants in (4) are changed.
"""
import numpy as np

rng = np.random.default_rng(1)


def form(S, y, r, Z, rho, theta, ystar=None):
    """The left side of (4)."""
    T = 1 + theta
    ystar = (1 - rho) / T if ystar is None else ystar
    b, Zs, B = rho + ystar, theta * ystar, S + y
    return np.log(S / rho) + rho * r * y / (ystar * S * B) + ystar * y / (b * r) - y / B - ystar / b + (b / B - 1) * Z / Zs


def pointwise(n=4_000_000, wrong=1.0):
    rho = 10 ** rng.uniform(-4, -1e-3, n)
    theta = 10 ** rng.uniform(-4, 5, n)
    Z = np.where(rng.random(n) < .5, rng.random(n), 1 - 10 ** rng.uniform(-9, 0, n))
    B = 1 - Z
    S = B * np.where(rng.random(n) < .5, rng.random(n), 10 ** rng.uniform(-9, 0, n))
    y = B - S
    # the best r for given S, y is rho r / (ystar S B) = ystar / (b r); take it, and points around it
    ystar = (1 - rho) / (1 + theta)
    r = ystar * np.sqrt(S * B / (rho * (rho + ystar))) * np.exp(rng.normal(0, 1, n) * (rng.random(n) < .5))
    ok = (S > 0) & (y > 0) & (Z > 0)
    v = form(S, y, r, Z, rho, theta, ystar * wrong)[ok]
    return v.min()


def near(n=1_000_000):
    """Smallest value close to the equilibrium."""
    rho = rng.uniform(.01, .99, n); theta = 10 ** rng.uniform(-2, 2, n)
    ystar = (1 - rho) / (1 + theta); b = rho + ystar
    d = 10 ** rng.uniform(-3, -1, n)
    S = rho * (1 + d * rng.normal(size=n)); Z = theta * ystar * (1 + d * rng.normal(size=n)); y = 1 - S - Z
    r = ystar * np.sqrt(np.abs(S * (S + y)) / (rho * b)) * (1 + d * rng.normal(size=n))
    ok = (y > 0) & (S > 0) & (Z > 0) & (r > 0)
    return form(S, y, r, Z, rho, theta)[ok].min()


def course(fD, FD, theta, m=4096):
    """A random periodic course. fD, FD: transforms of the density of D and of P(D > t). Infectious stage: rate 1."""
    L = 10 ** rng.uniform(-1, 3)
    t = np.arange(m) / m
    k = np.fft.fftfreq(m, 1 / m); w = 2j * np.pi * k / L
    J = np.full(m, 10 ** rng.uniform(-3, 0))
    for _ in range(rng.integers(1, 5)):
        c, s = rng.random(), 10 ** rng.uniform(-2, -.5)
        J = J + 10 ** rng.uniform(-1, 1) * np.exp((np.cos(2 * np.pi * (t - c)) - 1) / s ** 2)
    conv = lambda h: np.fft.ifft(np.fft.fft(J) * h).real
    y = conv(1 / (1 + w)); r = conv(fD(w) / (1 + w)); Z = conv(FD(w) / (1 + w))
    a = (1 - 10 ** rng.uniform(-4, -.1)) / (y + Z).max()          # S comes close to 0
    J, y, r, Z = a * J, a * y, a * r, a * Z
    return J, 1 - y - Z, y, r, Z


def averages(S, J, y, r, Z, theta):
    M = np.mean
    rho = M(J) / M(J / S); T = 1 + theta; ys = (1 - rho) / T; b = rho + ys; B = S + y
    two = 1 - M(y / r)                                 # (2): >= 0
    three = M(y / B) - M(Z / B) / theta                # (3): >= 0
    R = form(S, y, r, Z, rho, theta)
    err = M(np.log(S / rho)) - M(R) - ys / b * two - b / ys * three
    return M(np.log(S / rho)), two, three, R.min(), err if S.min() > .02 else 0, 1 / rho


def mixture():
    n = rng.integers(1, 5)
    g = 10 ** rng.uniform(-4, 3, n); p = rng.dirichlet(np.ones(n) * .5)
    if rng.random() < .3: p = p * rng.random()         # the rest has D = 0
    return (lambda w: 1 - p.sum() + sum(pi * gi / (gi + w) for pi, gi in zip(p, g)),
            lambda w: sum(pi / (gi + w) for pi, gi in zip(p, g)), (p / g).sum())


def gamma(k):
    th = 10 ** rng.uniform(-1, 1)
    f = lambda w: (1 + th * w / k) ** (-k)
    return f, lambda w: np.where(w == 0, th, (1 - f(w)) / np.where(w == 0, 1, w)), th


def hazard(c=.25, h1=.5, h2=.05):
    """The counterexample of pruefungen/pr-383-rest.md, in the time unit 1/c."""
    h1, h2, a = h1 / c, h2 / c, c
    S1 = np.exp(-h1 * a)
    F = lambda w: (1 - np.exp(-(h1 + w) * a)) / (h1 + w) + S1 * np.exp(-w * a) / (h2 + w)
    return (lambda w: 1 - w * F(w)), F, F(0.)


def steps(n=200_000):
    """(5): (4) is at least g(t) = 2 ln(t/tau) + t^2 + tau^2 - 2 + 2 tau (1/t - t), and g >= 0."""
    rho = 10 ** rng.uniform(-3, -1e-3, n); theta = 10 ** rng.uniform(-3, 3, n); Z = rng.random(n); B = 1 - Z
    S = B * rng.random(n); y = B - S; r = 10 ** rng.uniform(-6, 1, n); b = rho + (1 - rho) / (1 + theta)
    t, tau = np.sqrt(S / B), np.sqrt(rho / b)
    g = 2 * np.log(t / tau) + t ** 2 + tau ** 2 - 2 + 2 * tau * (1 / t - t)
    R = form(S, y, r, Z, rho, theta)
    return ((R - g) / (1 + np.abs(R) + np.abs(g))).min(), g.min()


if __name__ == '__main__':
    print('steps of (5), smallest (scaled) difference and smallest g:', *(f'{x:.1e}' for x in steps()))
    print('pointwise, smallest value of (4):', f'{pointwise():.2e}', ' near the equilibrium:', f'{near():.2e}')
    print('control, y* replaced by 1.2 y* and 0.8 y* in (4):', *(f'{pointwise(400_000, x):.3f}' for x in (1.2, .8)))
    for name, make, n in (('mixtures', mixture, 4000), ('control: D gamma, shape 1.5', lambda: gamma(1.5), 1000),
                          ('control: D gamma, shape 3', lambda: gamma(3), 1000), ('control: falling hazard', hazard, 1000)):
        res = []
        while len(res) < n:
            f, F, th = make()
            J, S, y, r, Z = course(f, F, th)
            if min(S.min(), y.min(), r.min(), Z.min()) <= 1e-12: continue
            res.append(averages(S, J, y, r, Z, th))
        a = np.array(res)
        scale = 1e-9
        print(f'{name}: {n} courses, 1/rho from {a[:,5].min():.3g} to {a[:,5].max():.3g}')
        print(f'   smallest <ln(S/rho)> {a[:,0].min():.2e}, (2) violated {np.sum(a[:,1] < -scale)}, smallest {a[:,1].min():.2e};'
              f' (3) violated {np.sum(a[:,2] < -scale * (1 + abs(a[:,2])))}, smallest {a[:,2].min():.2e}')
        print(f'   smallest value of (4) {a[:,3].min():.2e}, largest error in the balance (6), courses with S > 0.02: {np.abs(a[:,4]).max():.1e}')
