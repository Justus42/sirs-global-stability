"""How mild may age differences be?  Search over K age stages with free lengths (life span = 1).

Each rate x in {b*J, g, w, h} that may vary stays in [x0, rho*x0]; the others are constant.
Levels x0 of b*J, g, w lie in [lo, hi].  Maximised:
    R = [J Phi'(J)/Phi(J)] / [1 - Phi(J)/Phi(0)],
which tends to -1 as J -> 0 and usually as J -> infinity, and has the sign of Phi'(J).  R > 0 at some J means: Phi rises there,
hence several equilibria for suitable transmission strength.  Matrix exponentials, multistart Adam.
A negative maximum is numerical evidence only.   usage: suche.py which rho1,rho2,.. [K lo hi seed]"""
import sys
import numpy as np, jax, jax.numpy as jnp
from jax.scipy.linalg import expm
jax.config.update('jax_enable_x64', True)


def rates(p, rho, mask, lo, hi):
    base = jnp.log(lo) + jnp.log(hi/lo)*jax.nn.sigmoid(p['base'])
    sh = jax.nn.sigmoid(p['shape'])*mask[:, None]*jnp.log(rho)
    da = jax.nn.softmax(p['len']) 
    return da, jnp.exp(base[0]+sh[0]), jnp.exp(base[1]+sh[1]), jnp.exp(base[2]+sh[2]), jnp.exp(sh[3])


def stage_matrix(da, b, g, w):
    # order: s,i,P,Q,z, int i, int Q, int z, 1
    M = jnp.zeros((9, 9))
    M = M.at[0].set(jnp.array([-(b+w), -w, 0, 0, 0, 0, 0, 0, w]))
    M = M.at[1].set(jnp.array([b, -g, 0, 0, 0, 0, 0, 0, 0]))
    M = M.at[2].set(jnp.array([-b, -w, -(b+w), -w, 0, 0, 0, 0, 0]))
    M = M.at[3].set(jnp.array([0, 0, b, -g, 0, 0, 0, 0, 0]))
    M = M.at[4].set(jnp.array([0, 0, 0, 0, -g, 0, 0, 0, b]))
    M = M.at[5, 1].set(1.).at[6, 3].set(1.).at[7, 4].set(1.)
    return expm(M*da, max_squarings=16)


def value(da, b, g, w, h):
    X = jax.vmap(stage_matrix)(da, b, g, w)
    def f(x, r):
        X, h = r
        y = X @ x
        return y.at[5:8].set(0.), h*y[5:8]
    _, I = jax.lax.scan(f, jnp.zeros(9).at[0].set(1.).at[8].set(1.), (X, h))
    I = I.sum(0)
    return I[1]/I[0]*I[2]/(I[2]-I[0]), (I[1]/I[0], I[0]/(h@da), I[0]/I[2])


def search(rho, mask, K=8, lo=.05, hi=60., starts=48, iters=350, seed=0, warm=None):
    k1, k2, k3 = jax.random.split(jax.random.PRNGKey(seed), 3)
    p = dict(base=jax.random.normal(k2, (starts, 3))*1.5, shape=jax.random.normal(k1, (starts, 4, K))*4,
             len=jax.random.normal(k3, (starts, K)))
    if warm is not None:
        m = warm['base'].shape[0]; p = {k: p[k].at[:m].set(warm[k]) for k in p}
    obj = lambda q: value(*rates(q, rho, mask, lo, hi))
    vg = jax.vmap(jax.value_and_grad(obj, has_aux=True))
    ex = lambda c, a: c.reshape((-1,)+(1,)*(a.ndim-1))
    @jax.jit
    def run(p):
        def body(c, it):
            p, m, v, best, bp = c
            (val, _), gr = vg(p)
            val = jnp.where(jnp.isfinite(val) & (jnp.abs(val) < 1e6), val, -1e9)
            bp = jax.tree.map(lambda a, b: jnp.where(ex(val > best, a), a, b), p, bp)
            best = jnp.maximum(best, val)
            gr = jax.tree.map(jnp.nan_to_num, gr)
            nrm = jnp.sqrt(sum(jnp.sum(x**2, axis=tuple(range(1, x.ndim))) for x in jax.tree.leaves(gr)))+1e-300
            gr = jax.tree.map(lambda x: x/ex(nrm, x), gr)
            m = jax.tree.map(lambda a, b: .9*a+.1*b, m, gr); v = jax.tree.map(lambda a, b: .99*a+.01*b*b, v, gr)
            lr = .15*(1-it/iters)+.01
            p = jax.tree.map(lambda q, a, b: q+lr*a/(jnp.sqrt(b)+1e-5), p, m, v)
            return (p, m, v, best, bp), None
        z = jax.tree.map(jnp.zeros_like, p)
        c, _ = jax.lax.scan(body, (p, z, z, jnp.full(starts, -1e9), p), jnp.arange(iters))
        return c[3], c[4]
    best, bp = run(p)
    k = np.argsort(-np.asarray(best))[:8]
    top = {q: bp[q][k] for q in bp}
    q = {q: top[q][0] for q in top}
    return np.asarray(best)[k], [float(x) for x in obj(q)[1]], [np.asarray(x) for x in rates(q, rho, mask, lo, hi)], top


if __name__ == '__main__':
    a = sys.argv + [None]*6
    which, rhos = a[1], [float(x) for x in a[2].split(',')]
    K = int(a[3] or 8); lo = float(a[4] or .05); hi = float(a[5] or 60); seed = int(a[6] or 0)
    mask = jnp.array([float(c in which) for c in 'bgwh']); warm = None
    np.set_printoptions(precision=3, suppress=False, linewidth=200)
    from kohorte import cohort
    for rho in rhos:
        best, (el, prev, rel), r, warm = search(rho, mask, K, lo, hi, seed=seed, warm=warm)
        _, I = cohort(1.0, *r[:4])
        print(f'{which} rho={rho:g} R={best[0]:.4g} (8th {best[-1]:.3g}) elasticity={el:.3g} (scipy {r[4]@I[:,3]/(r[4]@I[:,1]):.3g}) '
              f'mean_i={prev:.3g} Phi/Phi0={rel:.3g}', flush=True)
        for n, x in zip(('len', 'bJ', 'g', 'w', 'h'), r): print('   ', n, x, flush=True)
