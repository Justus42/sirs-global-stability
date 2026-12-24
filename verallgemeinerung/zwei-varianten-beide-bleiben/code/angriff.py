"""Attack on the persistence claim (floating point, hints only).

Random networks in which each variant can invade the equilibrium of the other one, started from
unfavourable states. Everything is integrated in log(u), log(v), so nothing is lost by underflow.
Reported per run and variant: the largest log(total) in the second and in the last quarter of the run.
A variant that dies out shows a last value far below the earlier one (positive control: invasion
number < 1).

usage: python angriff.py SEED NETWORKS control|attack|knapp
"knapp": the second variant is weakened until its invasion number is only 1.002.
"""
import sys
import warnings
import numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp


warnings.simplefilter('ignore')      # overflow in rejected trial steps; results are checked for NaN


def rho(A):
    return np.abs(np.linalg.eigvals(A)).max()


def alone(A):
    """largest fixed point of U = AU / (1 + AU): one variant, unit recovery, no immunity"""
    U = np.ones(len(A))
    for _ in range(200000):
        f = A @ U
        Un = f / (1 + f)
        if np.abs(Un - U).max() < 1e-14:
            break
        U = Un
    return U


def facts(P):
    """susceptibles and scaled infected at the two one-variant equilibria, invasion numbers, growth rates"""
    W, M, g1, g2, d1, d2 = P
    D1, D2 = 1 / (1 + g1 / d1), 1 / (1 + g2 / d2)
    U = alone(W * D1[None, :] / (D1 * g1)[:, None])
    V = alone(M * D2[None, :] / (D2 * g2)[:, None])
    x1, x2 = 1 - U, 1 - V
    inv2, inv1 = rho((x1 / g2)[:, None] * M), rho((x2 / g1)[:, None] * W)
    s = lambda A: np.linalg.eigvals(A).real.max()
    return (U * D1, V * D2, inv1, inv2,
            s(x2[:, None] * W - np.diag(g1)), s(x1[:, None] * M - np.diag(g2)))


def rhs(t, s, W, M, g1, g2, d1, d2):
    n = len(g1)
    a, b, p, q = s.reshape(4, n)
    x = 1 - np.exp(a) - np.exp(b) - p - q
    E = np.exp(np.minimum(a[None, :] - a[:, None], 600))
    F = np.exp(np.minimum(b[None, :] - b[:, None], 600))
    return np.concatenate([x * (W * E).sum(1) - g1, x * (M * F).sum(1) - g2,
                           g1 * np.exp(a) - d1 * p, g2 * np.exp(b) - d2 * q])


def weaken(P):
    """scale M so that the invasion number of variant 2 is 1.002 (it is linear in the scale)"""
    M = P[1] * 1.002 / facts(P)[3]
    return (P[0], M) + P[2:]


def draw(rng, mode):
    control = mode == 'control'
    while True:
        n = int(rng.choice([2, 3, 5]))
        eps = 10.0 ** rng.choice([0, -1, -3, -6])
        L = lambda: 10 ** rng.uniform(-1, 1, (n, n)) * np.where(np.eye(n) > 0, 1, eps)
        g1, g2 = 10 ** rng.uniform(-.3, .3, (2, n))
        T1, T2 = 10 ** (rng.uniform(.5, 3.7) + rng.uniform(-.3, .3, (2, n)))
        W, M = L() * g1[:, None], L() * g2[:, None]
        W *= rng.uniform(1.2, 6) / rho(W / g1[:, None])
        M *= rng.uniform(1.2, 6) / rho(M / g2[:, None])
        P = (W, M, g1, g2, g1 / T1, g2 / T2)
        if mode == 'knapp':
            P = weaken(P)
        f = facts(P)
        if control and f[2] > 1.05 and f[3] < .97:
            return P, f, eps
        if not control and min(f[2], f[3]) > 1.001:
            return P, f, eps


def run(job):
    seed, mode = job
    rng = np.random.default_rng(seed)
    P, (u, v, i1, i2, l1, l2), eps = draw(rng, mode)
    W, M, g1, g2, d1, d2 = P
    n = len(g1)
    t = 1e-9
    starts = {
        'both rare, all susceptible': (t * np.ones(n), t * np.ones(n), 0 * u, 0 * v),
        '2 rare in one city at E1': (u, 1e-12 * v + t * v * (np.arange(n) == 0), g1 * u / d1, 0 * v),
        '1 rare in one city at E2': (1e-12 * u + t * u * (np.arange(n) == 0), v, 0 * u, g2 * v / d2),
        'almost all immune after 2': (1e-6 * np.ones(n), t * np.ones(n), 0 * u, .999 * np.ones(n)),
        'big wave of 1, 2 very rare': (.5 * np.ones(n), 1e-30 * np.ones(n), .4 * np.ones(n), 0 * v)}
    slow = max(1 / d1.min(), 1 / d2.min(), 1 / g1.min())
    H = min(max(60 * slow, 400 / min(abs(l1), abs(l2))), 4e5)
    out = []
    for name, (a, b, p, q) in starts.items():
        r = solve_ivp(rhs, (0, H), np.r_[np.log(a), np.log(b), p, q], args=P, method='LSODA',
                      rtol=1e-8, atol=1e-10, t_eval=np.linspace(0, H, 8001))
        if not (r.success and np.isfinite(r.y).all()):       # implicit method, tighter, as second try
            r = solve_ivp(rhs, (0, H), np.r_[np.log(a), np.log(b), p, q], args=P, method='BDF',
                          rtol=1e-7, atol=1e-10, t_eval=np.linspace(0, H, 8001))
        ok = r.success and np.isfinite(r.y).all()
        if not ok:
            out.append((name, False) + (np.nan,) * 6)
            continue
        A, B = (np.logaddexp.reduce(r.y[k * n:(k + 1) * n]) for k in (0, 1))
        m = r.y.shape[1]
        Q = lambda z, k: z[k * m // 4:(k + 1) * m // 4]
        late = r.y[:2 * n, m // 2:].min()          # rarest infected fraction in any city, second half
        out.append((name, ok, Q(A, 1).max(), Q(A, 3).max(), Q(B, 1).max(), Q(B, 3).max(), late,
                    min(A.min(), B.min())))
    return seed, n, eps, i1, i2, H, out


if __name__ == '__main__':
    seed, N, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    with Pool() as pool:
        R = pool.map(run, [(seed * 10 ** 6 + k, mode) for k in range(N)], chunksize=1)
    runs = [(r, o) for r in R for o in r[6]]
    print('networks', N, 'runs', len(runs), 'solver failures', sum(not o[1] for _, o in runs))
    good = [(r, o) for r, o in runs if o[1]]
    lost2 = [(r, o) for r, o in good if o[5] < o[4] - 3 and o[5] < -25]
    lost1 = [(r, o) for r, o in good if o[3] < o[2] - 3 and o[3] < -25]
    print('variant 1 fading', len(lost1), ' variant 2 fading', len(lost2))
    for r, o in (lost1 + lost2)[:0 if mode == 'control' else 20]:
        print('  ', r[:6], o)
    print('smallest late maximum of a variant (ln)', min(min(o[3], o[5]) for _, o in good))
    print('rarest late infected fraction in a city (ln): quantiles 0, 10, 50 %',
          np.quantile([o[6] for _, o in good], [0, .1, .5]).round(1))
    print('deepest total over whole runs (ln): quantiles 0, 10, 50 %',
          np.quantile([o[7] for _, o in good], [0, .1, .5]).round(1))
    rare = [o for _, o in good for a, b in ((o[2], o[3]), (o[4], o[5])) if b < -25]
    up = [o for _, o in good for a, b in ((o[2], o[3]), (o[4], o[5])) if b < -25 and b > a + 1]
    print('late maximum below exp(-25):', len(rare), ' of these rising:', len(up))
    print('late minimum below 1e-9 in some city:', sum(o[6] < np.log(1e-9) for _, o in good), 'of', len(good), 'runs')
    for r, o in sorted(good, key=lambda z: z[1][6])[:0 if mode == 'control' else 4]:
        print('   rarest: seed', r[0], 'cities', r[1], 'coupling', r[2], 'invasion', round(r[3], 3), round(r[4], 3), 'ln', round(o[6], 1), '|', o[0])
    print('smallest invasion number', min(min(r[3], r[4]) for r in R))
