"""Usage: kernel_attack.py margin seeds.  Attack over ALL laws of the immune period: alternate (a) course step, (b) law step (LP, criterion as constraint)."""
import sys, numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
from modes import *

def lawgrid(tmax, n=241): return np.concatenate([[0], np.linspace(tmax/(n-1), tmax, n-1)])
def omgrid(tau): 
    t = tau.max(); return np.concatenate([np.linspace(1e-3, 60/t, 900), np.linspace(60/t, 400/t, 1200)[1:]])
def critvals(tau, p, om): return 1+(np.sin(np.outer(om, tau))@p)/om

def law_step(tau, p, c, margin, B, N, om, S):
    """Frank-Wolfe step in p for the fixed course c"""
    kind = ('atoms', (tau, p)); C = City(kind, N); X = full(c, B); L, ka = np.exp(c[-1]), np.exp(c[-2])
    J0 = C.gap(X, False)
    r, a, v, q, s = C.state(X[:N], *X[N:])
    phi = v*r/s; gq = -ka*(-phi/s/phi.mean()+1/s)/N
    # q = v-1 + Re ifft(Phat * W);  dq/dp_j = ifft( (1-exp(-i w tau_j))/(i w) W )
    W = np.fft.fft(v-1); w = 2*np.pi*C.k/L; z = w == 0
    E = (1-np.exp(-1j*np.outer(w, tau)))/np.where(z, 1, 1j*w)[:, None]; E[z] = tau
    dq = np.fft.ifft(E*W[:, None], axis=0).real
    g = gq@dq
    res = linprog(g*1e3/np.abs(g).max(), A_ub=-S, b_ub=np.full(len(om), 1-margin), A_eq=np.ones((1, len(tau))), b_eq=[1], bounds=(0, 1), method='highs')
    if res.status != 0: return p, J0
    d = res.x-p; best = (J0, 0.)
    for t in (1, .7, .5, .35, .2, .1, .05, .02, .01):
        qq = q+t*(dq@d); ss = 1-ka*qq
        if ss.min() <= 1e-9: continue
        J = np.log((v*r/ss).mean())-np.log(v.mean())-np.log(r).mean()+np.log(ss).mean()
        if J < best[0]: best = (J, t)
    pn = np.clip(p+best[1]*d, 0, None); return pn/pn.sum(), best[0]

def attack(a):
    seed, Q0, margin = a; rng = np.random.default_rng(seed)
    M, N = 12, 128; B = basis(M, N); tmax = rng.choice([10, 20, 40, 80]); tau = lawgrid(tmax); om = omgrid(tau); S = np.sin(np.outer(om, tau))/om[:, None]
    # random admissible start law
    res = linprog(rng.normal(size=len(tau)), A_ub=-S, b_ub=np.full(len(om), 1-margin), A_eq=np.ones((1, len(tau))), b_eq=[1], bounds=(0, 1), method='highs')
    p = res.x; best = None; c = None; hist = []
    for it in range(25):
        kp = p > 1e-9; kind = ('atoms', (tau[kp], p[kp]))
        r = ratio_search(kind, M, N, rng, 4 if c is None else 1, maxiter=150 if c is None else 60, Q0=Q0, Lrange=(1, 4*tmax), init=None if c is None else [c])
        r = [x for x in r if np.isfinite(x[0]) and abs(x[0]-x[1]) < .02+.2*abs(x[0])]
        if not r: break
        if best is None or r[0][0] < best[0]-1e-7: best = r[0]+(kind,); c = r[0][6]
        elif it > 3: break
        p, J = law_step(tau, p, c, margin, B, N, om, S)
    return a, best
if __name__ == '__main__':
    margin = float(sys.argv[1]); ns = int(sys.argv[2])
    jobs = [(s, q, margin) for q in (.02, .1, .3, 1.) for s in range(ns)]
    with Pool(4) as p: R = p.map(attack, jobs, chunksize=1)
    for q in (.02, .1, .3, 1.):
        r = sorted([(b[0], a, b) for a, b in R if b is not None and a[1] == q and b[3] > .5*q], key=lambda x: x[0])
        for f, a, b in r[:3]:
            tau, p = b[7][1]
            om = np.linspace(1e-3, 100, 200001) if tau.max() < 1 else np.linspace(1e-3, 600/tau.max(), 100001)
            print(f"Q0={q} seed={a[0]} ratio={f:+.5f} coarse={b[1]:+.5f} uneven={b[3]:.3g} kappa={b[4]:.3g} period={b[5]:.3g} true crit={critvals(tau,p,om).min():+.4f} law:", ' '.join(f'{x:.3g}:{y:.3g}' for x, y in zip(tau, p) if y > .003))
