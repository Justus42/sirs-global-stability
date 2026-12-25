"""Own search: how mild may age differences be?  (ranges per year: boxes.py)
Closed 2x2 solution per age stage in JAX, normalised Adam ascent on
    R = (dlnF/dlnJ) / (1 - F/F(0))   (R > 0: F rises, several equilibria possible).
Starts: (a) known example with strongly varying rates, stages split and disturbed, (b) that pattern repeated, (c) random.
A miss proves nothing.   usage: search.py ratio r1,r2,.. K seed [varying rates]"""
import sys, numpy as np, jax, jax.numpy as jnp
jax.config.update('jax_enable_x64', True)

def stage(v, r):
    s, i, tot, z, tz = v; t, lam, g, w, h = r
    det = (lam + w)*g + w*lam; se, ie = w*g/det, w*lam/det
    a11, a22 = -(lam + w), -g; m = (a11 + a22)/2; D = m*m - det; y2 = D*t*t
    big = y2 > 1e-4; neg = y2 < -1e-4; q = jnp.sqrt(jnp.where(big, D, 1.)); p = jnp.sqrt(jnp.where(neg, -D, 1.))
    e = jnp.exp(m*t); E1, E2 = jnp.exp((m + q)*t*big), jnp.exp((m - q)*t*big)
    C = jnp.where(big, (E1 + E2)/2, jnp.where(neg, e*jnp.cos(p*t), e*(1 + y2/2 + y2*y2/24)))
    S = jnp.where(big, (E1 - E2)/(2*q), jnp.where(neg, e*jnp.sin(p*t)/p, e*t*(1 + y2/6 + y2*y2/120)))
    x, y = s - se, i - ie
    X = C*x + S*((a11 - m)*x - w*y); Y = C*y + S*(lam*x + (a22 - m)*y)
    I = ie*t + (-lam*(X - x) + a11*(Y - y))/det
    eg = jnp.exp(-g*t); Z = lam/g + (z - lam/g)*eg; IZ = lam/g*t + (z - lam/g)*(1 - eg)/g   # first-order infections (s=1)
    return (se + X, ie + Y, tot + h*I, Z, tz + h*IZ), None

def lnF(lnJ, L, b, g, w, h):
    J = jnp.exp(lnJ); v, _ = jax.lax.scan(stage, (1., 0., 0., 0., 0.), (L, J*b, g, w, h))
    return jnp.log(v[2]) - lnJ, jnp.log(v[4]) - lnJ
def R(L, b, g, w, h):
    (a, a0), (e, _) = jax.jvp(lambda x: lnF(x, L, b, g, w, h), (0.,), (1.,))
    x = -jnp.expm1(a - a0); ok = x > 1e-3                 # below that R is 0/0 in rounding error: rejected
    return jnp.where(ok, e/jnp.where(ok, x, 1.), -10.), e

def ascend(p, rates, iters, lr=.1):
    vg = jax.vmap(jax.value_and_grad(lambda q: R(*rates(q))[0]))
    def body(c, it):
        p, m, v, best, bp = c; val, g = vg(p); ok = jnp.isfinite(val) & (jnp.abs(val) < 1e3); val = jnp.where(ok, val, -1e9)
        ex = lambda c, a: c.reshape((-1,) + (1,)*(a.ndim - 1))
        bp = jax.tree.map(lambda a, b: jnp.where(ex(val > best, a), a, b), p, bp); best = jnp.maximum(best, val)
        g = jax.tree.map(jnp.nan_to_num, g); n = jnp.sqrt(sum((x**2).reshape(x.shape[0], -1).sum(1) for x in jax.tree.leaves(g))) + 1e-300
        g = jax.tree.map(lambda x: x/ex(n, x), g); m = jax.tree.map(lambda a, b: .9*a + .1*b, m, g); v = jax.tree.map(lambda a, b: .99*a + .01*b*b, v, g)
        s = lr*(1 - it/iters) + .003; p = jax.tree.map(lambda q, a, b: q + s*a/(jnp.sqrt(b) + 1e-6), p, m, v)
        return (p, m, v, best, bp), None
    z = jax.tree.map(jnp.zeros_like, p); n = jax.tree.leaves(p)[0].shape[0]
    c, _ = jax.lax.scan(body, (p, z, z, jnp.full(n, -1e9), p), jnp.arange(iters)); return c[3], c[4]

# rising pattern: lengths, force, g, w, h (extreme five-stage example, life span 1 -> scaled later)
PAT = np.array([[.3, .05, .05, .15, .45], [6., .005, .005, .06, .005], [6., .006, 180., 3., 3.], [.006, 180., .006, .006, .006], [1e-4, 1e-4, 1e-4, 1., 1e-4]])
MILD = np.array([[.158, .165, .072, .112, .0036, .49], [6.5, 24.4, .59, .59, 24.4, .59], [52.4, 1.27, 1.27, 52.4, 1.27, 1.27], [.516, .516, 21.35, .516, .516, .516], [1., 1., 1., 1., 41.4, 41.4]])

def pattern(rng, K, kind):
    P = (PAT if rng.random() < .5 else MILD).copy(); L, r = P[0]/P[0].sum(), np.log(P[1:])
    if kind == 1:                                        # pattern repeated (each copy shorter, rates faster)
        m = rng.integers(2, 4); L = np.tile(L, m)/m; r = np.tile(r, (1, m)); r[:3] += np.log(m)
    while len(L) < K:
        k = rng.integers(len(L)); u = rng.uniform(.2, .8); L = np.insert(L, k, L[k]*u); L[k+1] *= 1 - u; r = np.insert(r, k, r[:, k], axis=1)
    L, r = L[:K], r[:, :K]
    if kind == 2: L = rng.dirichlet(np.ones(K)*.5) + 1e-4; r = rng.uniform(-5, 5, (4, K))
    return L/L.sum(), r

def starts(rng, n, K, noise):
    out = [pattern(rng, K, k % 4 if k % 4 < 3 else 0) for k in range(n)]
    L = np.array([np.log(o[0]) for o in out]); r = np.array([o[1] for o in out])
    f = np.where(np.arange(n) % 8 == 0, 0, noise); return L + f[:, None]*rng.normal(size=L.shape), r + f[:, None, None]*rng.normal(size=r.shape)

def report(tag, best, bp, rates):
    k = int(np.argmax(best)); q = {a: v[k] for a, v in bp.items()}; r = [np.asarray(x) for x in rates(q)]
    print(f'{tag}: best R = {best[k]:.4g}, elasticity = {float(R(*r)[1]):.4g}', flush=True); return r

def ratio_search(rhos, K, seed, vary='bgwh', n=256, iters=1500):
    M = jnp.array([[float(c in vary)] for c in 'bgwh'])      # 0: this rate is constant in age
    rng = np.random.default_rng(seed); L, r = starts(rng, n, K, .7); warm = None
    for rho in rhos:
        def rates(p):
            u = M*jax.nn.sigmoid(p['u'])*jnp.log(rho); x = jnp.exp(p['base'][:, None] + u[:3])
            return jax.nn.softmax(p['L']), x[0], x[1], x[2], jnp.exp(u[3])
        lo = np.maximum(r.min(2), r.max(2) - np.log(rho)); u = np.clip((r - lo[:, :, None])/np.log(rho), .02, .98)
        p = dict(L=jnp.array(L), base=jnp.array(lo[:, :3]), u=jnp.array(np.log(u/(1 - u))))
        if warm is not None:
            top = np.argsort(-warm[0])[:16]; rep = {a: np.repeat(np.asarray(v)[top], 8, 0) for a, v in warm[1].items()}
            p = {a: jnp.concatenate([jnp.array(rep[a] + .3*rng.normal(size=rep[a].shape)*((np.arange(128) % 8) > 0).reshape((-1,) + (1,)*(rep[a].ndim - 1))), p[a][:n - 128]]) for a in p}
        best, bp = jax.jit(lambda p: ascend(p, rates, iters))(p); best = np.asarray(best); warm = (best, bp)
        x = report(f'ratio {rho:g}, varying {vary}, {K} stages, seed {seed}', best, bp, rates); last = x
    return last

# ranges per year: (life span, force, g, w, h).  First two as in the author's table; used by boxes.py and smooth.py
BOX = {'narrow': (60, (.01, 10), (.5, 6), (.2, 1), (1, 10)), 'wide': (60, (.01, 10), (.5, 12), (.05, 4), (1, 20)),
       'resp': (80, (.02, 10), (18, 180), (.1, 2), (1, 10)), 'resp-wide': (80, (.01, 50), (9, 365), (.03, 6), (1, 50))}

if __name__ == '__main__':
    np.set_printoptions(precision=4, linewidth=180, suppress=True); a = sys.argv
    x = ratio_search([float(v) for v in a[2].split(',')], int(a[3]), int(a[4]), a[5] if len(a) > 5 else 'bgwh')
    for n, v in zip(('len', 'force', 'g', 'w', 'h'), x): print('   ', n, v)
