"""Pruefer, PR 332, Ungleichung (*) <J/S> exp<ln S> >= <J> fuer P mit Re P^>=0, unabhaengig von joint_attack.py: Stoesse an FREIEN Zeitpunkten einer Periode L,
P = Mischung aus einem Vorrat zulaessiger Kurven (Zelt, Gauss, (1+t)e^-t, Summen zweier Exponentialzeiten, exp(-t^1.5), und 150 Extremalkurven: fallend, positiv definit, stueckweise linear, 38 Stuetzstellen,
per linearem Programm mit Zufallsziel) in beliebigem Zeitmassstab. Minimiert Psi/(ln<S>-<ln S>). Kontrolle: Vorrat aus Kurven mit Re P^<0. Gleitkomma."""
import os; os.environ['XLA_FLAGS'] = '--xla_cpu_multi_thread_eigen=false'
import numpy as np, jax, jax.numpy as jnp, sys
from scipy.optimize import linprog, minimize
from multiprocessing import Pool
jax.config.update('jax_enable_x64', True)
K, X = 38, 4001; tg = np.linspace(0, 40, X)
def dic(bad):
    if bad: return np.array([np.exp(-tg)*(1+tg+tg**2/2), 1.*(tg < 3), np.exp(-(tg/3)**4), np.exp(-tg/2)*(1+tg/2+(tg/2)**2/2+(tg/2)**3/6)])
    r = np.random.default_rng(1); D = [np.maximum(1-tg/s, 0) for s in (1, 5, 20)]+[np.exp(-(tg/s)**2) for s in (1, 4, 12)]+[np.exp(-(tg/s)**1.5) for s in (1, 4)]
    D += [np.exp(-tg/s)*(1+tg/s) for s in (.5, 2, 4)]+[(3*np.exp(-tg)-np.exp(-3*tg))/2, (9*np.exp(-tg/3)-np.exp(-3*tg))/8]
    th = np.linspace(0, np.pi, 12*K+1); C = 2*np.cos(np.outer(th, np.arange(1, K+1))); A = np.vstack([-C, -np.eye(K)+np.eye(K, k=1), np.eye(1, K)]); b = np.r_[np.full(len(th), 1-1e-3), np.zeros(K), 1]
    for i in range(150):
        c = r.normal(size=K)*np.exp(-np.arange(K)/r.choice([5, 15, 60])); s = linprog(c, A_ub=A, b_ub=b, bounds=(0, 1), method='highs'); p = np.r_[1, s.x, 0]
        D.append(np.interp(tg*r.choice([1, 2, 4]), np.arange(K+2)*1., p))
    return np.array(D)
gx, gw = np.polynomial.legendre.leggauss(12); gx = (gx+1)/2; gw = gw/2; Kp = 60
def make(D, n):
    D = jnp.array(D); m = len(D); k = jnp.arange(Kp)
    def f(v):
        w = jax.nn.softmax(v[:m]); P = w@D; L = jnp.exp(jnp.clip(v[m], -.4, 3.)); g = jax.nn.softmax(v[m+1:m+1+n])*L; t = jnp.cumsum(g)-g[0]
        A = lambda x: jnp.interp((x[..., None]+k*L)*100, jnp.arange(X)*1., P, right=0.).sum(-1)
        M = jax.nn.softmax(v[m+1+n:m+1+2*n]); dt = (t[:, None]-t[None])
        lo = jnp.tril(jnp.ones((n, n)), -1); Bm = A(dt+(1-lo)*L)    # kurz vor dem Stoss, Reihenfolge nach Nummer
        Z = Bm@M; am = 1/(Z+M).max()*jax.nn.sigmoid(jnp.maximum(v[-1], -3.))*.9999; M = M*am; Sm = 1-Z*am; Sp = Sm-M
        gn = jnp.roll(g, -1); x = t[:, None]+gn[:, None]*gx[None]; y = x[..., None]-t; y = y+(1-jnp.tril(jnp.ones((n, n))))[:, None, :]*L; S = 1-(A(y)*M).sum(-1)
        ml = ((gw*jnp.log(S)).sum(-1)*gn).sum()/L; ms = ((gw*S).sum(-1)*gn).sum()/L; q = jnp.log(ms)-ml+1e-9
        return (jnp.log(jnp.log(Sm/Sp).sum())+ml-jnp.log(M.sum()))/q
    return jax.jit(jax.value_and_grad(f)), m
def job(a):
    bad, n, s = a; vg, m = make(dic(bad), n); r = np.random.default_rng(1000*n+s); B = []
    def fn(x):
        v, g = vg(x); return (float(v), np.array(g)) if np.isfinite(v) and np.isfinite(g).all() else (1e3, 0*x)
    for _ in range(6):
        x = np.r_[r.normal(size=m)*r.choice([1, 5]), r.uniform(0, 3), r.normal(size=2*n)*r.choice([.3, 2]), r.uniform(-2, 6)]
        B.append(minimize(fn, x, jac=True, method='L-BFGS-B', bounds=[(-40, 40)]*len(x), options=dict(maxiter=250)).fun)
    return bad, n, B
if __name__ == '__main__':
    jobs = [(b, n, s) for b in (False, True) for n in (1, 2, 3, 5, 8) for s in range(3 if not b else 1)]
    with Pool(4) as p: R = p.map(job, jobs, chunksize=1)
    for b in (False, True):
        for n in (1, 2, 3, 5, 8):
            v = np.concatenate([x[2] for x in R if x[0] == b and x[1] == n]); print('Kontrolle (Re P^<0)' if b else 'zulaessig', 'Stoesse', n, 'Laeufe', len(v), 'kleinstes Verhaeltnis %.4f' % v.min(), 'davon < 0:', (v < -1e-4).sum(), flush=True)
