"""Which rates must go up AND down with age?  Start on the rising branch (free profiles) and deform:
log x = (1-t)*[monotone in age] + t*[free], t: 1 -> 0, for the chosen rates; the others stay free.
usage: monoton2.py rho pattern[,pattern..]   pattern e.g. w+ , g- , b+g-  (rate, direction)"""
import sys, re
import numpy as np, jax, jax.numpy as jnp
import suche
from fortsetzung import example
from kohorte import cohort

K = 7
def run(rho, pat, seed=0, lo=1e-3, hi=1e4, verbose=True):
    d = np.zeros(4)
    for c, s in re.findall(r'([bgwh])([+-])', pat): d['bgwh'.index(c)] = 1 if s == '+' else -1
    d = jnp.array(d)[:, None]; L = np.log(rho)
    e = example(K, 48, seed, lo, hi, rho, 'bgwh', noise=.5)
    warm = dict(base=e['base'], shape=jnp.concatenate([e['shape'], .5*jax.random.normal(jax.random.PRNGKey(seed), (48, 4, K))], 1), len=e['len'])
    res = []
    for t in (1., .6, .35, .2, .1, .04, 0.):
        def rates(p, *_):
            base = jnp.log(lo)+jnp.log(hi/lo)*jax.nn.sigmoid(p['base'])
            free = jax.nn.sigmoid(p['shape'][:4]); m = jnp.cumsum(jax.nn.softmax(p['shape'][4:], axis=1), axis=1)
            m = jnp.where(d > 0, m, 1-m); y = jnp.where(d == 0, free, (1-t)*m+t*free)*L
            return jax.nn.softmax(p['len']), jnp.exp(base[0]+y[0]), jnp.exp(base[1]+y[1]), jnp.exp(base[2]+y[2]), jnp.exp(y[3])
        suche.rates = rates
        best, (el, prev, rel), r, top = search(rho, warm, seed)
        res.append((t, best[0]))
        if best[0] <= 0: break
        rng = np.random.default_rng(seed+int(100*t))
        warm = {k: jnp.repeat(v, 6, 0)+.25*rng.normal(size=(48,)+v.shape[1:])*(np.arange(48) % 6 > 0).reshape((-1,)+(1,)*(v.ndim-1)) for k, v in top.items()}
    ok = res[-1][0] == 0. and res[-1][1] > 0
    print(f'{pat} rho={rho:g} ' + ' '.join(f'{t:g}:{v:.3g}' for t, v in res), '=> RISING with exactly monotone rate(s)' if ok else '=> lost', flush=True)
    if ok:
        _, I = cohort(1.0, *r[:4]); print('   scipy elasticity %.3g' % (r[4]@I[:, 3]/(r[4]@I[:, 1])))
        for n, x in zip(('len', 'bJ', 'g', 'w', 'h'), r): print('   ', n, x, flush=True)

def search(rho, warm, seed):
    old = jax.random.normal
    jax.random.normal = lambda k, s, *a: old(k, (s[0], 8, K) if len(s) == 3 and s[1] == 4 else s, *a)
    try: return suche.search(rho, jnp.ones(4), K, starts=48, iters=150, seed=seed, warm=warm)
    finally: jax.random.normal = old

if __name__ == '__main__':
    np.set_printoptions(precision=4, linewidth=200, suppress=True)
    for p in sys.argv[2].split(','): run(float(sys.argv[1]), p, seed=int(sys.argv[3]) if len(sys.argv) > 3 else 0)
