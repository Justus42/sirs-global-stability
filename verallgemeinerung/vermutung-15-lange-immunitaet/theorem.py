"""Attack on the theorem of SATZ.md with V' computed from the original model (births included).  Floating point: a hint, not a proof.

Usage: python3 theorem.py SEED SECONDS
"""
import sys
import time

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))


def draw(inside=True):
    """rates (alpha, kappa, gamma, delta, mu, nu) with the hypotheses of the theorem, often on their boundary"""
    while True:
        al, ka, ga = np.exp(rng.uniform(-3, 3, 3))
        ka *= rng.random() < .8
        mu = rng.choice([0, np.exp(rng.uniform(-6, 0)) * min(al, ga)])
        r, g = al + ka + mu, ga + mu
        Gam = g * r / (al + g)
        de = Gam / 6 * (1 if rng.random() < .3 else np.exp(-rng.exponential() * 2))
        nu = Gam * rng.choice([0, 1, rng.random(), rng.random()**4]) - mu
        if not inside:
            de = Gam * np.exp(rng.uniform(.5, 2))
        if nu >= 0 and (de + nu + mu <= 4 * g or not inside):
            return al, ka, ga, de, mu, nu


def storage(p_, t, ka, ga, al, de, nu):
    """symmetric matrix P of S1 = (z,y) P (z,y)/2, primed rates, Gamma = 1"""
    m = al + ga
    if ka > ga:
        ab = ka - nu
        g_ = (ka - ga) / (ab * (m + nu + de) - al * (ka - ga))
        return np.array([[(1 + al * g_) / ab, -g_], [-g_, ab * g_ / al]])
    M = np.array([[-(ka + de), ga - ka], [-al, -m]])
    G, e = np.array([[nu - ka], [-al]]), np.array([[1.], [0.]])
    Mt, Q0, R = M + G @ e.T / (2 * p_), e @ e.T * (2 + 1 / (2 * p_)), G @ G.T / (2 * p_)
    w, U = np.linalg.eig(np.block([[Mt, R], [-Q0, -Mt.T]]))
    U = U[:, np.argsort(w.real)[:2]]
    P = np.real(U[2:] @ np.linalg.inv(U[:2]))
    return (P + P.T) / 2


def setup(rates, R0, wrong=1.):
    al, ka, ga, de, mu, nu = rates
    k1, g1, n1 = ka + mu, ga + mu, nu + mu           # births absorbed
    r, m = al + k1, al + g1
    Gam = g1 * r / m
    al1, k1, g1, n1, d1, m = [v / Gam for v in (al, k1, g1, n1, de, m)]
    ell = (1 + d1) / (R0 - 1) / (n1 + d1)            # x*/N*
    n, t = n1 * ell, d1 * ell
    b, sg = 1 - k1 + (n1 - k1) * (n1 + d1) / m, (m + k1 + d1)**2 / m
    p = 0.
    if k1 <= g1:
        p0 = max(b, 0) / sg
        pmax = min(1 / 3, 1 / (3 * t), 4 / (9 * t * t))
        p = p0 + .1 * (pmax - p0)
    A = 1 + n
    eps = wrong * t * (1 + A) / (A * A + A * t - p * t * t)
    return dict(P=storage(p, t, k1, g1, al1, d1, n1) * d1 * eps / ell, N=1., Gam=Gam, p=p, t=t)


def limits(rates):
    al, ka, ga, de, mu, nu = rates
    A, g = mu + nu + de, ga + mu
    T, G = (al + ka + mu + de + de * al / g) / A, 1 + (al + ka - nu) / g
    return T / (T + G)


def equilibrium(rates, R0):
    al, ka, ga, de, mu, nu = rates
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    X0 = (mu + de) / A
    x = X0 / R0
    a = A * (X0 - x) / (r + de + de * al / g)
    return x, a, al * a / g


def vdot(rates, eq, st, q, S):
    """relative V' in the original variables; S holds x, a, y"""
    al, ka, ga, de, mu, nu = rates
    xs, as_, ys = eq
    x, a, y = S.T
    r, g = al + ka + mu, ga + mu
    B = r * as_
    J = B * (x / xs) * ((1 - q) * a / as_ + q * y / ys)
    R = 1 - x - a - y
    dx, da, dy = mu - J - (mu + nu) * x + de * R, J - r * a, al * a - g * y
    Ns = as_ + ys
    # z of the absorbed model: total 1 in scaled variables lam*(x,a,y)
    lam = de / (de + mu)
    zh, yh = -lam * (x - xs + a - as_ + y - ys), lam * (y - ys)
    dz, dyy = -lam * (dx + da + dy), lam * dy
    P = st['P'] / (lam * Ns)                          # population unit N* = 1
    c = np.array([(1 - xs / x) * dx * lam, (1 - as_ / a) * da * lam, q * B / (al * as_) * (1 - ys / y) * dy * lam,
                  (P[0, 0] * zh + P[0, 1] * yh) * dz, (P[0, 1] * zh + P[1, 1] * yh) * dyy])
    return c.sum(0) / (np.abs(c).sum(0) + 1e-300)


def worst(rates, R0, q, wrong=1.):
    eq, st = equilibrium(rates, R0), setup(rates, R0, wrong)
    E = np.array(eq)

    def ok(S):
        return (S.sum(1) < 1) & (S.min(1) > 0) & (np.abs(S / E - 1).max(1) > 1e-3)
    n = 2500
    S = np.vstack([E * np.exp(rng.normal(size=(n, 3)) * rng.choice([.01, .1, 1, 3], size=(n, 1))),
                   np.exp(rng.uniform(np.log(1e-9), 0, (n, 3))), rng.dirichlet(np.ones(4) * .3, n)[:, :3]])
    S = S[ok(S)]
    f = lambda S: vdot(rates, eq, st, q, S)
    b = S[np.argsort(-f(S))[:100]]
    for _ in range(25):
        c = b * np.exp(rng.normal(size=b.shape) * rng.choice([.001, .01, .1, .5], size=(len(b), 1)))
        c = np.where(ok(c)[:, None], c, b)
        b = np.where((f(c) > f(b))[:, None], c, b)
    return f(b).max()


if __name__ == '__main__':
    end = time.time() + float(sys.argv[2])
    res = {k: [] for k in ('theorem, kappa <= gamma', 'theorem, kappa > gamma', 'control: loss of immunity 10 to 45 times too fast', 'control: weight eps/2')}
    while time.time() < end:
        p = draw()
        d = limits(p)
        R0 = 1 + d * (1.0001 if rng.random() < .3 else np.exp(rng.exponential() * rng.choice([.3, 2, 5])))
        q = rng.choice([0, 1, rng.random()])
        res['theorem, kappa > gamma' if p[1] > p[2] else 'theorem, kappa <= gamma'].append(worst(p, R0, q))
        res['control: weight eps/2'].append(worst(p, R0, 1, .5))
        p = draw(False)
        res['control: loss of immunity 10 to 45 times too fast'].append(worst(p, 1 + limits(p) * 1.001, 1))
    for k, v in res.items():
        v = np.array(v)
        print(f"{k}: V' > 0 in {(v > 1e-8).sum()} of {len(v)}, largest relative value {v.max():.1e}")
