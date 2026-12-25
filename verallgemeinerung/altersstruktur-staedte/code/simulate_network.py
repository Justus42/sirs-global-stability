"""Random networks with g <= 2w: age structure, non-separable contacts, moving, own death rates (float).

For each case: next-generation number R0, equilibrium by iteration from two very different guesses, then three
time runs.  M(t) = max over cities, ages and the last life span of |ln(lambda/lambda*)| must never rise once
everybody alive was born after the start.  Expected: one equilibrium, all runs end there.  Hint only.
"""
from multiprocessing import Pool
import numpy as np
from scipy.linalg import expm

NA = 120


def case(seed):
    rng = np.random.default_rng(seed)
    K = int(rng.integers(2, 5))
    om = np.exp(rng.uniform(0, 3))
    da = om / NA
    age = (np.arange(NA) + 0.5) / NA
    cls = lambda: np.exp(rng.normal(0, 1.2, (K, 5)))[:, np.minimum((age * 5).astype(int), 4)]
    w = cls()
    g = w * rng.uniform(0.2, 2.0, (K, 5))[:, np.minimum((age * 5).astype(int), 4)]
    mu = cls() / om
    mv = np.exp(rng.normal(-1, 1.5, (K, K, 5)))[:, :, np.minimum((age * 5).astype(int), 4)] / om * rng.integers(0, 2)
    # non-separable kernel beta_kl(a, a'): random exponent with interaction of both ages; some city pairs cut
    f = lambda: rng.normal(0, 1, (K, K, 6, 6))
    basis = np.array([np.cos(np.pi * q * age) for q in range(6)])
    beta = np.exp(1.5 * np.einsum("klpq,pa,qb->klab", f() / 2, basis, basis))
    cut = rng.random((K, K)) < 0.4
    for k in range(K):
        cut[k, (k + 1) % K] = False        # a ring stays, so the network is connected
    beta[cut] = 0
    kernel = beta.transpose(0, 2, 1, 3).reshape(K * NA, K * NA) * da
    E = np.zeros((NA, 3 * K, 3 * K))
    for a in range(NA):
        A = np.zeros((3 * K, 3 * K))
        m = mv[:, :, a] - np.diag(np.diag(mv[:, :, a]))
        mix = m.T - np.diag(m.sum(1)) - np.diag(mu[:, a])
        for c in range(3):
            A[c * K:(c + 1) * K, c * K:(c + 1) * K] = mix
        S, I, R = slice(0, K), slice(K, 2 * K), slice(2 * K, 3 * K)
        A[I, I] -= np.diag(g[:, a]); A[R, I] += np.diag(g[:, a])
        A[R, R] -= np.diag(w[:, a]); A[S, R] += np.diag(w[:, a])
        E[a] = expm(A * da / 2)
    birth = np.zeros(3 * K); birth[:K] = np.exp(rng.normal(0, 0.5, K))
    SI = slice(0, K), slice(K, 2 * K)

    def infect(v, lam):
        new = v[..., SI[0]] * -np.expm1(-lam * da)
        v[..., SI[0]] -= new; v[..., SI[1]] += new

    def cohort(lam):                       # lam[k, a] -> infected at age mid points
        v, out = birth.copy(), np.zeros((K, NA))
        for a in range(NA):
            v = E[a] @ v; out[:, a] = v[K:2 * K]; infect(v, lam[:, a]); v = E[a] @ v
        return out

    force = lambda i: (kernel @ i.reshape(-1)).reshape(K, NA)
    x = np.ones((K, NA))                   # R0 by power iteration of the linearised map
    for _ in range(60):
        y = force(cohort(1e-9 * x / x.max())) / 1e-9; R0 = y.max(); x = y
    target = np.exp(rng.uniform(np.log(1.3), np.log(30)))
    kernel *= target / R0
    eq = []
    for start in (1e-3, 1e3):
        lam = np.full((K, NA), start)
        for _ in range(3000):
            new = force(cohort(lam))
            if np.abs(np.log(new / lam)).max() < 1e-13:
                break
            lam = np.sqrt(lam * new)
        eq.append(lam)
    star, worst_rise, ends = eq[0], 0.0, []
    for run in range(3):
        v = np.zeros((NA, 3 * K))
        u = birth.copy()
        for a in range(NA):                # demographic profile, then a random split
            u = E[a] @ u; v[a] = u; u = E[a] @ u
        tot = v[:, SI[0]] + v[:, SI[1]] + v[:, 2 * K:]
        fr = [1e-4, 0.5, 0.95][run] * rng.random((NA, K))
        re = rng.random((NA, K)) * (1 - fr)
        v[:, SI[0]], v[:, SI[1]], v[:, 2 * K:] = tot * (1 - fr - re), tot * fr, tot * re
        hist, Ms = [], []
        for t in range(40 * NA):
            lam = force(v[:, SI[1]].T)
            hist.append(np.abs(np.log(lam / star)).max())
            if t >= 2 * NA:
                Ms.append(max(hist[-NA - 1:]))
                if Ms[-1] < 1e-9:
                    break
            infect(v, lam.T)
            v = np.einsum("aij,aj->ai", E, v)
            v = np.concatenate([birth[None], v[:-1]])
            v = np.einsum("aij,aj->ai", E, v)
        worst_rise = max(worst_rise, np.diff(Ms).max() if len(Ms) > 1 else 0)
        ends.append(hist[-1])
    return seed, K, om, target, np.abs(np.log(eq[0] / eq[1])).max(), worst_rise, max(ends)


if __name__ == "__main__":
    print("seed cities lifespan   R0     |ln eq1/eq2|  largest rise of M   distance at the end")
    bad = 0
    with Pool(4) as pool:
        for r in pool.imap(case, range(60)):
            bad += r[4] > 1e-9 or r[5] > 1e-9 or r[6] > 1e-6
            print(f"{r[0]:3d} {r[1]:4d} {r[2]:9.2f} {r[3]:7.2f}   {r[4]:.1e}      {r[5]:+.1e}         {r[6]:.1e}", flush=True)
    print("cases that contradict the theorem:", bad)
