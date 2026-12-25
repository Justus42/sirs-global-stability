"""Random sampling: how often does Phi rise somewhere, for arbitrary step profiles (positive control)
and for profiles monotone in age?   usage: zufall.py kind(any|mono|one) rho n seed"""
import sys
import numpy as np, jax, jax.numpy as jnp
import suche
from kohorte import cohort

K = 6
def draw(key, kind, rho, n):
    k = jax.random.split(key, 5); L = jnp.log(rho)
    u = jax.random.uniform(k[0], (n, 4, K))
    u = jnp.where(jax.random.bernoulli(k[1], .5, (n, 4, K)), jnp.round(u), u)      # half of the values at the ends
    if kind == 'mono':
        s = jnp.sort(u, axis=2); u = jnp.where(jax.random.bernoulli(k[2], .5, (n, 4, 1)), s, s[:, :, ::-1])
    base = jax.random.uniform(k[3], (n, 3))*jnp.log(1e5)+jnp.log(1e-2)-L*jnp.array([.5, .5, .5])+0*L
    r = jnp.exp(jnp.concatenate([base, jnp.zeros((n, 1))], 1)[:, :, None]+u*L)
    e = jax.random.exponential(k[4], (n, K))**2
    return e/e.sum(1, keepdims=True), r

if __name__ == '__main__':
    kind, rho, n, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    f = jax.jit(jax.vmap(lambda d, r: suche.value(d, r[0], r[1], r[2], r[3])[0]))
    pos = 0; best = -9; tot = 0; key = jax.random.PRNGKey(seed); arg = None
    while tot < n:
        key, k = jax.random.split(key); d, r = draw(k, kind, rho, 4000)
        v = np.array(f(d, r)); v[~np.isfinite(v)] = -9
        for i in np.where(v > 1e-3)[0]:                       # confirm every hit with scipy
            _, I = cohort(1., np.array(d[i]), *np.array(r[i][:3])); h = np.array(r[i][3])
            if h@I[:, 3] > 1e-9*abs(h@I[:, 1]): pos += 1
            else: v[i] = -9
        i = v.argmax(); tot += 4000
        if v[i] > best: best = v[i]; arg = (np.array(d[i]), np.array(r[i]))
    print(f'{kind} rho={rho:g} samples={tot} rising={pos} best R={best:.4g}', flush=True)
    if pos:
        np.set_printoptions(precision=3, linewidth=200, suppress=True); print(arg[0]); print(arg[1])
