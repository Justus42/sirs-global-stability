"""Trajectories of system (1) (floating point): do all starts with infection reach the equilibrium?
A and I in logarithms, so that very small infections are followed correctly.
Usage: trajectories.py SEED COUNT STAGES. With 1 stage this is the
model. With 16 it is the control, with rates near those where the equilibrium is unstable."""
import sys
import numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp
from local_jac import jac


def one(arg):
    seed, K = arg
    rng = np.random.default_rng([seed, K])
    while True:
        p = np.exp(rng.normal(size=8) * rng.choice([1, 2]))
        if K > 1:
            p = np.array([0, rng.uniform(1.3, 2), 50, 0, 1, rng.uniform(.02, .04), 0, 1e-6])
        else:
            zero = rng.random(8) < .2
            zero[2] = False
            p[zero] = 0
        if p[4] + p[7] <= 0 or p[5] + p[7] <= 0 or p[0] + p[1] <= 0:
            continue
        J = jac(p, K)
        if J is not None:
            break
    bA, bI, al, dA, dI, gam, nu, mu = p
    r, g, c = al + dA + mu, dI + mu, K * gam
    S = r / (bA + bI * al / g)
    q = np.array([(c / (c + mu)) ** j / (c + mu) for j in range(K)])
    A = (1 - S * (1 + nu * q.sum())) / (1 + al / g + (dA + dI * al / g) * q.sum())
    eq = np.array([S, A, al / g * A])
    ev = np.linalg.eigvals(J)
    if mu >= 0:
        ev = np.delete(ev, np.argmin(abs(ev + mu)))
    slow = abs(ev.real).min()
    S0 = 1 / (1 + nu * q.sum())
    M = np.array([[bA * S0 - r, bI * S0], [al, -g]])
    grow = np.linalg.eigvals(M).real.max()
    if slow < 1e-3 or grow < 1e-3:
        return seed, "slow", p
    # start: a random point of the simplex, half of them pushed to the boundary
    s = rng.dirichlet(np.ones(3 + K) * rng.choice([1, .1]))
    if rng.random() < .5:
        s[1:3] *= np.exp(-rng.uniform(5, 40, 2))
    s = np.maximum(s, 1e-30); s /= s.sum()

    def rhs(t, z):
        x, a, i = z[0], np.exp(z[1]), np.exp(z[2])
        R = z[3:]
        ratio = np.exp(z[2] - z[1])
        inf = (bA + bI * ratio) * x
        d = np.empty_like(z)
        d[0] = mu - inf * a - (mu + nu) * x + c * R[-1]
        d[1] = inf - r
        d[2] = al / ratio - g
        d[3] = dA * a + dI * i + nu * x - (c + mu) * R[0]
        d[4:] = c * R[:-1] - (c + mu) * R[1:]
        return d

    z0 = np.concatenate([[s[0], np.log(s[1]), np.log(s[2])], s[3:]])
    T = 60 / slow + 150 / grow if K == 1 else 2000.
    # LSODA sometimes breaks down (nan); whatever is not "ok" is repeated with an implicit method
    for method, note in (("LSODA", ""), ("Radau", " (Radau)")):
        with np.errstate(all="ignore"):
            sol = solve_ivp(rhs, (0, T), z0, method=method, rtol=1e-8, atol=1e-10)
        x = np.array([sol.y[0, -1], np.exp(sol.y[1, -1]), np.exp(sol.y[2, -1])])
        low = min(sol.y[0].min(), sol.y[3:].min())
        if sol.success and low > -1e-6 and (abs(x - eq) < 1e-4 * eq + 1e-7).all():
            return seed, "ok" + note, p
    return seed, "failed" if not sol.success else "negative" if low < -1e-6 else "FAR", p


if __name__ == "__main__":
    seed, n, K = map(int, sys.argv[1:])
    with Pool(2) as pool:
        out = pool.map(one, [(seed + i, K) for i in range(n)], chunksize=20)
    names = [o[1] for o in out]
    print(f"{K} immune stage(s):", {k: names.count(k) for k in sorted(set(names))})
    for o in out:
        if o[1] in ("FAR", "failed", "negative") and K == 1:
            print(o[0], o[1], np.array2string(o[2], precision=4))
