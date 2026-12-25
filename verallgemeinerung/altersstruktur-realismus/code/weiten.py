"""Box search with absolute ranges per year, and how far the ranges must be widened.

b*J, g, w, h may be ANY step function of age (K stages, free lengths) inside the ranges of BOX, life span T.
Range [x, y] is widened to [x/f, y*f].  Starts lie on the rising branch (rescaled five-stage example and the
mildest example found by fortsetzung.py, clipped to the box), plus random starts.
Positive control: at large f a rising Phi must be found.   usage: weiten.py name f1,f2,... | auto [seed]"""
import sys
import numpy as np, jax, jax.numpy as jnp
import suche
from kohorte import cohort

# per year: (force of infection b*J, recovery g, loss of protection w, contagiousness h)
BOX = {
 'malaria':        (60, (.01, 10), (.5, 6), (.2, 1), (1, 10)),
 'malaria-weit':   (60, (.01, 10), (.5, 12), (.05, 4), (1, 20)),
 'atemweg':        (80, (.02, 10), (18, 180), (.1, 2), (1, 10)),
 'atemweg-weit':   (80, (.01, 50), (9, 365), (.03, 6), (1, 50)),
}
EX = [  # lengths, b*J, g, w, h
 np.array([[2, .3, .3, 1, 3], [5, .005, .005, .05, .005], [1, .001, 30, .5, .5], [.001, 30, .001, .001, .001], [1e-5, 1e-5, 1e-5, 1, 1e-5]], float),
 np.array([[.158, .165, .072, .112, .49], [6.51, 24.4, .59, .59, .59], [52.4, 1.27, 1.27, 52.4, 1.27], [.516, .516, 21.35, .516, .516], [1, 1, 1, 1, 41.4]], float)]


def box(name, f):
    T, B, G, W, H = BOX[name]
    lo = np.array([B[0], G[0], W[0], 1/T])*T/f; hi = np.array([B[1], G[1], W[1], H[1]/T])*T*f
    return T, jnp.array(lo), jnp.array(hi)


def seeds(name, f, n, seed, K):
    T, lo, hi = box(name, f); lo = np.array(lo); hi = np.array(hi); rng = np.random.default_rng(seed)
    P = dict(base=np.zeros((n, 3)), shape=[], len=[])
    for k in range(n):
        L, *r = EX[k % 2].copy(); r = np.array(r); m = L.sum()
        tau = np.exp(rng.uniform(np.log(.02), 0))           # the pattern fills the fraction tau of life
        L = L*tau/m; r[:3] *= m/tau; r[3] /= r[3].max()/hi[3]
        pad = 0 if rng.random() < .5 else 5                 # rest of life before or after the pattern
        rest = np.array([lo[0], np.sqrt(lo[1]*hi[1]), np.sqrt(lo[2]*hi[2]), lo[3]])
        while len(L) < K:
            pos = pad if pad == 0 else len(L)
            L = np.insert(L, pos, max(1-tau, 1e-3)/(K-5)); r = np.insert(r, pos, rest, axis=1)
        x = np.log(r)+(.3*rng.normal(size=r.shape) if k > 5 else 0)
        y = (x-np.log(lo)[:, None])/np.log(hi/lo)[:, None]
        y = np.clip(y, .01, .99); P['shape'].append(np.log(y/(1-y))); P['len'].append(np.log(L))
    return {k: jnp.array(np.array(v)) for k, v in P.items()}


def search(name, f, K=7, seed=0, warm=None, starts=32, iters=250):
    T, lo, hi = box(name, f)
    def rates(p, *_):
        x = jnp.exp(jnp.log(lo)[:, None]+jnp.log(hi/lo)[:, None]*jax.nn.sigmoid(p['shape']))
        return jax.nn.softmax(p['len']), x[0], x[1], x[2], x[3]
    suche.rates = rates
    s = seeds(name, f, starts-8, seed, K)
    if warm is not None:
        s = {k: jnp.concatenate([warm[k], s[k][8:]]) for k in s}
    best, (el, prev, rel), r, top = suche.search(1., jnp.ones(4), K, starts=starts, iters=iters, seed=seed, warm=s)
    _, I = cohort(1.0, *r[:4]); chk = r[4]@I[:, 3]/(r[4]@I[:, 1])
    print(f'{name} f={f:.3g} max R={best[0]:.4g} elasticity={el:.3g} (scipy {chk:.3g}) mean_i={prev:.3g} Phi/Phi0={rel:.3g}', flush=True)
    # same rates expressed in the next box: keep log-rates, clip there
    return best[0], r, top, (np.array(lo), np.array(hi))


def show(T, r):
    print('    years', r[0]*T)
    for n, x in zip(('force', 'g', 'w'), r[1:4]): print('   ', n, x/T)
    print('    h', r[4]/r[4].min(), flush=True)


def rebox(top, old, new):
    (l0, h0), (l1, h1) = old, new
    y = np.log(l0)[:, None]+np.log(h0/l0)[:, None]*np.array(jax.nn.sigmoid(top['shape']))
    z = np.clip((y-np.log(l1)[:, None])/np.log(h1/l1)[:, None], .02, .98)
    return dict(base=top['base'], shape=jnp.array(np.log(z/(1-z))), len=top['len'])


if __name__ == '__main__':
    np.set_printoptions(precision=3, linewidth=200, suppress=True)
    name = sys.argv[1]; seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    if sys.argv[2] != 'auto':
        for f in map(float, sys.argv[2].split(',')):
            v, r, *_ = search(name, f, seed=seed)
        show(BOX[name][0], r); sys.exit()
    f, fac, last, warm = 64., .5, None, None
    for it in range(12):
        v, r, top, b = search(name, f, seed=seed+it, warm=warm)
        if v > 0: last = (f, r, top, b); f *= fac
        elif last is None: break
        else: fac = fac**.5; f = last[0]*fac
        if f < 1 or fac > .9: break
        n = box(name, f); warm = rebox(last[2], last[3], (np.array(n[1]), np.array(n[2])))
    if last: print('smallest widening with rising Phi:', name, round(last[0], 3)); show(BOX[name][0], last[1])
