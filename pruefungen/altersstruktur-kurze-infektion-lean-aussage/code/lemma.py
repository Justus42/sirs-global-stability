"""Checks for the lemma and the numbers on short infections. Own program, no error bounds: hints, not proofs.

One cohort, shares s, i, r = 1 - s - i, force of infection l, recovery g, loss of immunity w.
N = -J ds/dJ and Z = i - J di/dJ (the limit k -> 1 of BEWEIS.md, section 1). Z < 0 at the oldest age is what
several equilibria need. Rates are constant on stages, every stage is solved by a matrix exponential.
"""
import numpy as np
from scipy.linalg import expm
from scipy.optimize import differential_evolution
G, W = 365/14, 2.0
F = (G**.5 - W**.5)**2

def stage(l, g, w):                              # states s, i, N, Z, 1
    return np.array([[-l-w, -w, 0, 0, w], [l, -g, 0, 0, 0], [l, w, -l-w, -w, 0], [0, 0, l, -g, 0], [0]*5])

def run(stages):
    x = np.array([1, 0, 0, 0, 1.])
    for t, l, g, w in stages: x = expm(stage(l, g, w)*t) @ x
    return x

def first():
    print(f"numbers: F = {F:.4f}, K = {G+F:.4f}, K/gamma0 = {1+F/G:.4f}, 39/gamma0 = {39/G:.4f}, 365/39 = {365/39:.2f} days, 365/13 = {365/13:.1f} days")
    # no age dependence, long life: i = l w/(l g + l w + g w), force l = g (R0 - 1) w/(g + w)
    print(f"no age dependence, long life: force = {F:.2f} at R0 = {1+F*(G+W)/(G*W):.2f}; R0 = 1.5 gives force {.5*G*W/(G+W):.2f}")
    print("infection of d days, protection 6 months: R0 at most 39/gamma with the fixed 39, K/gamma with gamma0 = gamma")
    for d in (14, 12, 10, 9.36, 7, 4.8):
        g = 365/d; print(f"  {d:5} days: {39/g:.2f}   {1+(1-(W/g)**.5)**2:.2f}")

    # random profiles below the bound, rates vary with age
    rng = np.random.default_rng(5); worst = 9
    for _ in range(20000 // 4):
        n = rng.integers(2, 9)
        st = [(10**rng.uniform(-2.5, .7), F*rng.choice([1, 10**rng.uniform(-3, 0)]), G*rng.choice([1, 10**rng.uniform(0, 1.2)]), W*rng.choice([1, 0, rng.random()])) for _ in range(n)]
        x = run(st); worst = min(worst, x[3]/x[1])
    print(f"lemma, 5000 random profiles with force <= F: smallest Z/i = {worst:.2e} (must be > 0)")

# How large must the force be before Z < 0 is possible at all? Search over four stages, the third one free of a lower
# bound for the force. "fixed": gamma = G, delta = W at every age. "free": gamma in [G, 20 G], delta in [0, W] by stage.
def smallest(job):
    L, free, seed = job
    def obj(p):
        t = 10**p[:4]; l = L*np.append(10**p[4:7], 1)[[0, 3, 1, 2]]
        g = G*20**p[7:11] if free else [G]*4
        w = W*p[11:15] if free else [W]*4
        x = run(list(zip(t, l, g, w)))
        return x[3]/x[1]
    r = differential_evolution(obj, [(-1.5, .6)]*4 + [(-7, 0)]*3 + ([(0, 1)]*8 if free else []), seed=seed,
                               maxiter=70, popsize=8, tol=1e-12, polish=False)
    return r.fun

if __name__ == "__main__":
    first()
    from multiprocessing import Pool
    Ls = (F, 25, 40, 60, 80, 120, 200, 1000)
    jobs = [(L, free, seed) for free in (False, True) for L in Ls for seed in (1, 2, 3)]
    with Pool(4) as pool: res = pool.map(smallest, jobs, chunksize=1)
    for free in (False, True):
        for L in Ls:
            v = min(r for j, r in zip(jobs, res) if j[0] == L and j[1] == free)
            print(f"  {'free ' if free else 'fixed'} rates, largest force {L:7.1f} per year: smallest Z/i found {v:.2e}")
