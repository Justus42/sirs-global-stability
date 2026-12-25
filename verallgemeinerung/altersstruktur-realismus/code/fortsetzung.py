"""Continuation of the RISING branch (R > 0): start at the five-stage example, lower rho step by step.
Finds the mildest age differences for which Phi can still increase (upper bound for that threshold).
usage: fortsetzung.py which [K lo hi seed]   (which = rates that may vary, ratio max/min <= rho each)"""
import sys
import numpy as np, jax, jax.numpy as jnp
import suche

def example(K, starts, seed, lo, hi, rho, which, noise=.6):
    rng = np.random.default_rng(seed)
    L = np.array([2, .3, .3, 1, 3.]); b = np.array([1, 1e-3, 1e-3, 1e-2, 1e-3])
    g = np.array([1, 1e-3, 30, .5, .5]); w = np.array([1e-3, 30, 1e-3, 1e-3, 1e-3]); h = np.array([1e-5, 1e-5, 1e-5, 1, 1e-5])
    rep = np.ones(5, int)
    order = [0, 3, 1, 2, 4]
    for k in range(K-5): rep[order[k % 5]] += 1
    ex = lambda x: np.repeat(x, rep)
    T = L.sum()
    P = dict(base=[], shape=[], len=[])
    logit = lambda y: np.log(y/(1-y))
    for _ in range(starts):
        J = np.exp(rng.uniform(np.log(1.), np.log(10.)))
        r = [ex(b)*J*T, ex(g)*T, ex(w)*T, ex(h)]
        base, sh = [], []
        for n, x in zip('bgwh', r):
            lx = np.log(x) + noise*rng.normal(size=K)*(n in which)
            c = max(lx.max()-np.log(rho), lx.min()) if n in which else lx.mean()
            if n != 'h': base.append(logit(np.clip((c-np.log(lo))/np.log(hi/lo), .01, .99)))
            sh.append(logit(np.clip((lx-c)/np.log(rho), .02, .98)))
        P['base'].append(base); P['shape'].append(sh); P['len'].append(np.log(ex(L/rep)/T)+noise*rng.normal(size=K))
    return {k: jnp.array(np.array(v)) for k, v in P.items()}

if __name__ == '__main__':
    a = sys.argv + [None]*5
    which = a[1]; K = int(a[2] or 7); lo = float(a[3] or 1e-2); hi = float(a[4] or 1e3); seed = int(a[5] or 0)
    np.set_printoptions(precision=3, linewidth=200)
    mask = jnp.array([float(c in which) for c in 'bgwh'])
    rho = 3e4; warm = example(K, 32, seed, lo, hi, rho, which); last = None
    fac = .4
    for it in range(22):
        best, (el, prev, rel), r, top = suche.search(rho, mask, K, lo, hi, starts=32, iters=250, seed=seed+it, warm=warm)
        from kohorte import cohort
        _, I = cohort(1.0, *r[:4]); chk = r[4]@I[:, 3]/(r[4]@I[:, 1])
        print(f'{which} rho={rho:.4g} R={best[0]:.4g} elasticity={el:.3g} (scipy {chk:.3g}) mean_i={prev:.3g} Phi/Phi0={rel:.3g}', flush=True)
        if best[0] > 0:
            last = (rho, r, el, prev, rel); warm = {k: jnp.repeat(v, 3, 0) + .15*np.random.default_rng(it).normal(size=(24,)+v.shape[1:])*(jnp.arange(24) >= 8).reshape((-1,)+(1,)*(v.ndim-1)) if v.shape[0] == 8 else v for k, v in top.items()}
            rho *= fac
        else:
            if last is None: break
            fac = fac**.5; rho = last[0]*fac
            if fac > .95: break
    if last:
        print('LAST POSITIVE rho', last[0])
        for n, x in zip(('len', 'bJ', 'g', 'w', 'h'), last[1]): print('   ', n, x)
