"""Mildest all-monotone pattern found: susceptibility, recovery and loss of protection fall with age,
contagiousness rises (b- g- w- h+).  Continuation in rho.  usage: monoton3.py [seed]"""
import sys
import numpy as np, jax, jax.numpy as jnp
import suche, monoton2
from kohorte import cohort
K, lo, hi = 7, 1e-3, 1e4
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
# start: solution of monoton2.py 1e5 b-g-w-h+
Ls = np.array([.0002, .0009, .027, .7834, .003, .1797, .0058]); L0 = np.log(1e5)
X = np.array([[5450.75, 5450.75, .0546, .0545, .0545, .0545, .0545], [188216, 13.402, 13.4015, 13.401, 3.4044, 1.8977, 1.8855],
              [120.2453, 120.2452, 120.2451, .0012025, .0012024, .0012023, .0012022], [1, 1.00001, 1.0001, 1.001, 112.3, 99990, 1e5]])
sgn = jnp.array([-1., -1., -1., 1.])[:, None]
def make(rho):
    def rates(p, *_):
        base = jnp.log(lo)+jnp.log(hi/lo)*jax.nn.sigmoid(p['base'])
        q = jax.nn.softmax(jnp.concatenate([p['shape'], jnp.zeros((4, 1))*0-2.], 1), axis=1)
        m = jnp.cumsum(q, axis=1)[:, :K]; y = jnp.where(sgn > 0, m, 1-m)*jnp.log(rho)
        return jax.nn.softmax(p['len']), jnp.exp(base[0]+y[0]), jnp.exp(base[1]+y[1]), jnp.exp(base[2]+y[2]), jnp.exp(y[3])
    return rates
m = np.log(X/X.min(1, keepdims=True))/L0; m[:3] = 1-m[:3]
q = np.maximum(np.diff(np.concatenate([np.zeros((4, 1)), np.clip(m, 0, 1)], 1), axis=1), 1e-4); rest = 1e-3
S = np.log(q)-np.log(rest)-2
b0 = X[:3].min(1); lg = lambda y: np.log(y/(1-y))
one = dict(base=lg(np.log(b0/lo)/np.log(hi/lo)), shape=S, len=np.log(Ls))
rng = np.random.default_rng(seed); n = 48
rep = lambda v, e, k: jnp.array(np.repeat(v, k, 0)+e*rng.normal(size=(v.shape[0]*k,)+v.shape[1:])*(np.arange(v.shape[0]*k) % k > 0).reshape((-1,)+(1,)*(v.ndim-1)))
warm = {k: rep(np.array(v)[None], .1, n) for k, v in one.items()}
rho, fac, last = 1e5, .3, None
np.set_printoptions(precision=4, linewidth=200, suppress=True)
for it in range(16):
    suche.rates = make(rho)
    best, (el, prev, rel), r, top = suche.search(rho, jnp.ones(4), K, starts=n, iters=200, seed=it, warm=warm)
    _, I = cohort(1.0, *r[:4])
    print(f'b-g-w-h+ rho={rho:.4g} R={best[0]:.4g} elasticity={el:.3g} (scipy {r[4]@I[:,3]/(r[4]@I[:,1]):.3g})', flush=True)
    if best[0] > 0: last = (rho, r, top); rho *= fac
    elif last is None: break
    else:
        fac = fac**.5; rho = last[0]*fac
        if fac > .93: break
    warm = {k: rep(np.array(v), .2, 6) for k, v in last[2].items()}
if last:
    print('LAST POSITIVE', last[0])
    for nme, x in zip(('len', 'bJ', 'g', 'w', 'h'), last[1]): print('   ', nme, x)
