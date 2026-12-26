"""Many pulses of free size (one per grid point of the period), protection curve fixed or optimised as well.  Needs jax.
ratio = Psi/(ln<S>-<ln S>) for (*);  'long' = the same for one excursion from a constant state in an infinitely long period
(X=T<J/S>, m=T<J>, constant state S0=y, worst y): v = (X y-m)/(1-y)+<ln S>-ln y, normalised by <S/y-1-ln(S/y)>.  Violation = negative.
The ratio is small whenever ln S varies a lot, also for P=exp(-t) where (*) is a theorem, so compare with that row, not with 1.
usage: many_pulses.py fixed FAMILY[:shape] | joint n K star|long peak|free slack runs"""
import os; os.environ['XLA_FLAGS'] = '--xla_cpu_multi_thread_eigen=false intra_op_parallelism_threads=1'; os.environ['OMP_NUM_THREADS'] = '1'
import sys
import numpy as np, jax, jax.numpy as jn
from scipy.optimize import minimize, linprog
from scipy.special import gammainc
from common import fourier_rows
jax.config.update('jax_enable_x64', True)


def lnm(a, b):
    d = b-a; sm = jn.abs(d) < 1e-4*(a+b); d_ = jn.where(sm, 1., d); r = jn.where(sm, d/(a+b), 0.)
    return jn.where(sm, jn.log((a+b)/2)-r*r/6, (b*jn.log(b)-a*jn.log(a))/d_-1)


def f(z, p, n, mode):               # z = log pulse sizes and logit of max(1-S); S is linear between grid points
    x, a = z[:-1], z[-1]; K = p.shape[0]; M = jn.exp(x-jn.max(x)); P = jn.concatenate([jn.ones(1), 1-jn.cumsum(p)])[:K]
    idx = (np.arange(n)[:, None]-np.arange(K)[None]) % n; Z = M[idx]@P; c = jax.nn.sigmoid(a)/jn.max(Z); M = M*c
    Sp = 1-c*Z; Sm = Sp+M; g = lnm(Sp, jn.roll(Sm, -1)).mean(); T = p@(np.arange(K)+.5)
    X = T*jn.log1p(M/Sp).sum()/n; m = T*M.sum()/n
    if mode == 'star': v = g+jn.log(X)-jn.log(m); q = jn.log(1-m)-g
    else:
        D = X-m; r = jn.sqrt(D); y = ((-r+jn.sqrt(D+4))/2)**2
        v = (X*y-m)/(1-y)+g-jn.log(y); q = (1-m)/y-1-g+jn.log(y)
    return v/(q+1e-13)


vg = jax.jit(jax.value_and_grad(f, argnums=(0, 1)), static_argnums=(2, 3)); f0 = jax.jit(f, static_argnums=(2, 3))


def opt(z, p, n, mode, it):
    def h(z):
        v, (g, _) = vg(z, p, n, mode); return np.nan_to_num(float(v), nan=1e3), np.nan_to_num(np.asarray(g))
    o = minimize(h, z, jac=True, method='L-BFGS-B', bounds=[(-30, 30)]*n+[(-9, 9)], options=dict(maxiter=it)); return float(o.fun), o.x


def density(nm, h):
    a, *k = nm.split(':'); k = float(k[0]) if k else 0
    if a == 'triangle': K = round(2/h); return np.ones(K)/K
    if a == 'gamma': C, L = (lambda t: gammainc(k, k*t)), 16/min(k, 2)+1
    if a == 'sirs': m = 1+1/k; C, L = (lambda t: 1-(np.exp(-t*m)-np.exp(-t*m*k)/k)/(1-1/k)), 14      # rates in ratio 1:k, mean 1
    if a == 'mix': C, L = (lambda t: 1-(np.maximum(1-t, 0)+np.exp(-t))/2), 16
    t = np.arange(round(L/h)+1)*h; return np.diff(C(t))/C(t[-1])


def fixed(nm, per=3., runs=6):      # start: constant, gap, big pulse; then refine the grid, keeping the best three
    L = []
    for s in range(runs):
        rng = np.random.default_rng(s); n = int(16*per); x = rng.normal(size=n)*.05; g = rng.uniform(.3, 1.5)*16; x[np.arange(n) < g] -= 6; x[int(g)] += 2
        L.append(np.r_[x, rng.choice([0, 2, 4, 6])])
    res = []
    for m in (16, 32, 64):
        p = density(nm, 1/m); n = int(m*per); out = sorted((opt(z, p, n, 'star', 300) for z in L), key=lambda r: r[0]); res.append(out[0][0]); L = []
        for _, z in out[:3]:
            x = z[:-1]; i = x.argmax(); y = np.repeat(x, 2)-np.log(2); y[2*i] = x[i]; y[2*i+1] = np.median(x)-np.log(2); L.append(np.r_[y, z[-1]])
    print(f'{nm:12s} smallest ratio with 16, 32, 64 cells per E zeta: '+' '.join(f'{r:.4f}' for r in res), flush=True)


def joint(n, K, mode, shape, slack, runs):
    res = []
    for seed in range(runs):
        rng = np.random.default_rng(seed); A = fourier_rows(K); b = np.full(len(A), slack)
        if shape == 'peak':
            D = (np.eye(K, k=1)-np.eye(K))[:-1]; D[:[2, 4, 7, 3, 10, 5, 1, 12][seed % 8]] *= -1; A = np.vstack([A, D]); b = np.r_[b, np.zeros(K-1)]
        lp = lambda c, lo, hi: linprog(c, A_ub=A, b_ub=b, A_eq=np.ones((1, K)), b_eq=[1.], bounds=list(zip(lo, hi)), method='highs').x
        p = lp(rng.normal(size=K)*np.exp(-np.arange(K)/K), np.zeros(K), np.ones(K)); e = np.exp(-np.arange(K)/rng.uniform(1, n))
        p = .6*p+.4*e/e.sum() if shape == 'free' else p
        x = rng.normal(size=n)*rng.choice([.5, 2, 5]); z = np.r_[x-x.max(), rng.normal()]; rad = .2; last = 9.
        for it in range(80):
            F, z = opt(z, p, n, mode, 40); g = np.asarray(vg(z, p, n, mode)[1][1]); ok = False
            if not np.isfinite(g).all(): break
            for _ in range(4):
                pn = lp(g/np.abs(g).max(), np.maximum(0, p-rad), p+rad)
                if pn is not None and float(f0(z, pn, n, mode)) < F-1e-8: p = pn; ok = True; rad *= 1.5; break
                rad *= .3
            if not ok or (it > 10 and last-F < 1e-6): break
            last = F
        res.append(F)
    res.sort(); print(f'joint n={n} K={K} {mode} {shape} slack={slack}: {sum(r < 0 for r in res)} of {runs} negative, smallest', np.round(res[:4], 4), flush=True)


if __name__ == '__main__':
    a = sys.argv
    if a[1] == 'fixed': [fixed(nm) for nm in a[2:]]
    else: joint(int(a[2]), int(a[3]), a[4], a[5], float(a[6]), int(a[7]))
