"""Second mechanism (from task 2): g, w constant with g > 2w, pulses of infection.
Continuation in rho from the interval-checked examples of task 2.  usage: pulse_start.py which rho0 [K seed noise]"""
import sys
import numpy as np, jax, jax.numpy as jnp
import suche
from kohorte import cohort

lo, hi = 1e-4, 1e4
EXC = [([20, .1, 12, 1e-2, .9, .09, .01], [.01, 100, 1e-3, 1e-3, 1e-3, 1e-3, 1e-3], .01, (5, 20)),    # b = 0 replaced by 1e-3
       ([1, 2, .1, 14, .01, .01, .01], [1, 1e-3, 300, 1e-3, .5, 1e-3, 1e-3], .1, (.25, 3))]
def starts(n, rho, which, seed, K=7):
    """Examples C and A of task 2 (g = 1, w constant), small noise."""
    rng = np.random.default_rng(seed); P = dict(base=[], shape=[], len=[])
    lg = lambda y: np.log(y/(1-y))
    for k in range(n):
        L, b, w, J = EXC[k % 2]; L = np.array(L)*np.exp(.1*rng.normal(size=7)*(k > 7)); T = L.sum()
        b = np.array(b, float)*np.exp(rng.uniform(np.log(J[0]), np.log(J[1])))*np.exp(.2*rng.normal(size=7)*(k > 7))
        b = np.maximum(b, b.max()/rho); h = np.array([1/rho]*4+[1., 1., 1.]) if 'h' in which else np.ones(7)
        if k % 2: h[6] = 1/rho
        base = [b.min()*T, T, w*T]
        P['base'].append([lg(np.clip(np.log(x/lo)/np.log(hi/lo), .01, .99)) for x in base])
        P['shape'].append(np.array([lg(np.clip(np.log(b/b.min())/np.log(rho), .005, .995)), np.full(7, -4.), np.full(7, -4.), lg(np.clip(np.log(h*rho)/np.log(rho), .005, .995))])); P['len'].append(np.log(L/T))
    return {k: jnp.array(np.array(v)) for k, v in P.items()}

if __name__ == '__main__':
    np.set_printoptions(precision=4, linewidth=200, suppress=True)
    which = sys.argv[1]; rho = float(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    mask = jnp.array([float(c in which) for c in 'bgwh']); warm = starts(48, rho, which, seed); fac = .4; last = None
    for it in range(16):
        best, (el, prev, rel), r, top = suche.search(rho, mask, 7, lo, hi, starts=48, iters=200, seed=seed+it, warm=warm)
        _, I = cohort(1.0, *r[:4]); chk = r[4]@I[:, 3]/(r[4]@I[:, 1])
        print(f'{which} rho={rho:.4g} R={best[0]:.4g} elasticity={el:.3g} (scipy {chk:.3g}) mean_i={prev:.3g} Phi/Phi0={rel:.3g}', flush=True)
        if best[0] > 0:
            last = (rho, r, top); rho *= fac
        elif last is None: break
        else:
            fac = fac**.5; rho = last[0]*fac
            if fac > .93: break
        rng = np.random.default_rng(it); q = last[2]
        warm = {k: jnp.repeat(v, 6, 0)+.2*rng.normal(size=(48,)+v.shape[1:])*(np.arange(48) % 6 > 0).reshape((-1,)+(1,)*(v.ndim-1)) for k, v in q.items()}
    if last:
        print('LAST POSITIVE', which, last[0])
        for n, x in zip(('len', 'bJ', 'g', 'w', 'h'), last[1]): print('   ', n, x)
