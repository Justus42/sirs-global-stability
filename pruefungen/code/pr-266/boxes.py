"""Rates inside given ranges per year (section 4 of PR 266), own search with continuation from widened to the stated ranges.
usage: boxes.py name fmax seed [K]      widening 4 -> 2 -> 1.41 -> 1.19 -> 1"""
import sys, numpy as np, jax, jax.numpy as jnp
from search import BOX, ascend, report, pattern
name, fmax, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); K = int(sys.argv[4]) if len(sys.argv) > 4 else 8
T, *B = BOX[name]; B = np.array(B, float); B[0, 1] = fmax; rng = np.random.default_rng(seed); n = 192
lg = lambda u: np.log(u/(1 - u)); logL = []; r = []
for k in range(n):                                       # pattern of tau years, then (or before it) the rest of life
    l, x = pattern(rng, K - 1, 0); tau = np.exp(rng.uniform(np.log(.5), np.log(20))); x = x.copy(); x[:3] -= np.log(tau); x[0] += rng.normal()*.5
    pos = K - 1 if k % 2 else 0; l = np.insert(l*tau, pos, T - tau); rest = [-9, 9, 9, -9] if rng.random() < .7 else rng.normal(size=4)
    logL.append(np.log(l)); r.append(np.insert(x, pos, rest, axis=1))
logL, r = np.array(logL), np.array(r) + .3*rng.normal(size=(n, 4, K)); r[:, 3] -= r[:, 3].max(1)[:, None]
for f in (4., 2., 1.414, 1.19, 1.):
    lo, hi = np.log(B[:, 0]/f), np.log(B[:, 1]*f)
    if f == 4.: r[:, 3] += hi[3]
    u = np.clip((r - lo[None, :, None])/(hi - lo)[None, :, None], .02, .98)
    def rates(p):
        x = jnp.exp(jnp.array(lo)[:, None] + jnp.array(hi - lo)[:, None]*jax.nn.sigmoid(p['u'])); return T*jax.nn.softmax(p['L']), x[0], x[1], x[2], x[3]
    best, bp = jax.jit(lambda p: ascend(p, rates, 700))(dict(L=jnp.array(logL), u=jnp.array(lg(u)))); best = np.asarray(best)
    x = report(f'{name}, force up to {fmax:g}, widened {f:g}, seed {seed}', best, bp, rates)
    top = np.argsort(-best)[:24]; P = [np.stack([np.asarray(v) for v in rates({a: q[k] for a, q in bp.items()})]) for k in top]
    P = np.repeat(np.array(P), 8, 0); e = .3*((np.arange(n) % 8) > 0)[:, None]
    logL = np.log(P[:, 0]) + e*rng.normal(size=(n, K)); r = np.log(P[:, 1:]) + e[:, None]*rng.normal(size=(n, 4, K))
np.set_printoptions(precision=4, linewidth=180, suppress=True)
for a, v in zip(('len', 'force', 'g', 'w', 'h'), x): print('   ', a, v)
