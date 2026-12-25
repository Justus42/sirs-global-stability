"""Wide malaria ranges with SMOOTH age profiles: log-rates smoothed over age (Gaussian, sd in years), own search.
Cells of 0.1 year up to age 13, constant afterwards.   Continuation from ranges widened 8-fold down to the stated ranges.
usage: smooth.py sd fmax seed"""
import sys, numpy as np, jax, jax.numpy as jnp
from search import BOX, ascend, R
sd, fmax, seed = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
T, *B = BOX['wide']; B = np.array(B, float); B[0, 1] = fmax; box = lambda f: (np.log(B[:, 0]/f)[:, None], np.log(B[:, 1]*f)[:, None])
d, m, n = .1, 130, 48; x = (np.arange(m) + .5)*d; X = np.arange(-40, m + 40)*d + d/2
W = np.exp(-.5*((x[:, None] - X[None])/sd)**2); W /= W.sum(1, keepdims=True)
G = np.zeros((m, m)); np.add.at(G.T, np.clip(np.arange(-40, m + 40), 0, m - 1), W.T); G = jnp.array(G)   # edge values continued
# sharp optimum of boxes.py (R = 0.156) and the author's rounded example, shifted and stretched
S = [([.42, .27, .40, .38, .63, .02, 6.66], [2.1, .75, 10, .01, .01, 10, .01], [12, 12, .5, .5, 12, .5, .5], [.05, .05, .05, 4, .05, .05, .05], [1, 1, 1, 1, 1, 20, 20]),
     ([.85, .4, .4, .65, 5.8], [1.4, 10, .01, .01, .05], [12, .5, .5, 12, .5], [.05, .05, 4, .05, .05], [1, 1, 1, 1, 20])]
rng = np.random.default_rng(seed); u0 = []
for k in range(n):
    L, *r = S[k % 2]; st = np.exp(rng.uniform(0, 1.2)); e = np.cumsum(np.array(L)*st) + rng.uniform(0, 2); j = np.searchsorted(e, x)
    pre = np.array([.01, 12, .05, 1.]); post = np.array([.01, 12, 4, 1.]); r = np.array(r, float)
    y = np.array([[pre[q] if a < e[0] - L[0]*st else (r[q][i] if i < len(L) else post[q]) for a, i in zip(x, j)] + [post[q]] for q in range(4)])
    u0.append(np.log(y) + .3*rng.normal(size=y.shape)*(k > 5))
r = np.array(u0); da = jnp.array([d]*m + [T - m*d])
for f in (8., 4., 2., 1.414, 1.):
    l0, h0 = box(f); lo, hi = jnp.array(l0), jnp.array(h0)
    if f == 8.: r = l0 + (r - np.log(B[:, 0])[:, None])/np.log(B[:, 1]/B[:, 0])[:, None]*(h0 - l0)    # stretch to the wide box
    u = np.clip((r - l0)/(h0 - l0), .03, .97)
    def rates(p):
        u = jax.nn.sigmoid(p['u']); y = jnp.exp(lo + (hi - lo)*jnp.concatenate([u[:, :m]@G.T, u[:, m:]], 1)); return da, y[0], y[1], y[2], y[3]
    best, bp = jax.jit(lambda p: ascend(p, rates, 350, .2))(dict(u=jnp.array(np.log(u/(1 - u))))); best = np.asarray(best); k = int(np.argmax(best))
    x = rates(dict(u=bp['u'][k])); print(f'wide, sd {sd:g} y, widened {f:g}, force up to {fmax:g}, seed {seed}: best R = {best[k]:.4g}, elasticity = {float(R(*x)[1]):.4g}', flush=True)
    top = np.argsort(-best)[:12]; r = l0 + (h0 - l0)*np.asarray(jax.nn.sigmoid(bp['u']))[np.repeat(top, 4)]; r = r + .2*rng.normal(size=r.shape)*((np.arange(n) % 4) > 0)[:, None, None]
