"""Box search with SMOOTH age profiles: log-rates are Gaussian-smoothed (sd in years) step profiles, cells of 0.25 y
up to age 15, constant afterwards.  Ranges as in weiten.py, widened by f.   usage: glatt_suche.py box f sd [seed]"""
import sys
import numpy as np, jax, jax.numpy as jnp
import suche
from weiten import BOX, box
from beispiele import EX
from kohorte import cohort
name, f, sd = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
T, lo, hi = box(name, f); d = .25; m = 60; n = 32
x = np.arange(m)*d; G = np.exp(-.5*((x[:, None]-x[None])/max(sd, 1e-3))**2); G = jnp.array(G/G.sum(1, keepdims=True))
da = jnp.array([d/T]*m+[1-m*d/T]); lat0 = []
rng = np.random.default_rng(seed)
for k in range(n):                                   # starts: rounded examples (shifted, stretched) in log units + noise
    Ls, *r = EX['zweifach geweitet' if k % 2 else 'breite Malariaspannen']; st = rng.uniform(1, 4) if k > 3 else 1.
    L = np.array(Ls)*st; L[0] = rng.uniform(.5, 4.2); j = np.minimum(np.searchsorted(np.cumsum(L), x+d/2), len(L)-1)
    j = np.append(j, len(L)-1); y = np.log(np.array(r, float)[:, j]); y[:3] += np.log(T); y[0] += np.log(rng.uniform(.5, 2))
    y[3] += np.log(np.array(lo))[3]-y[3].min(); l0, h0 = np.log(np.array(lo))[:, None], np.log(np.array(hi))[:, None]
    u = np.clip((y-l0)/(h0-l0), .02, .98); lat0.append(np.log(u/(1-u))+(.3*rng.normal(size=u.shape) if k > 7 else 0))
p0 = dict(shape=jnp.array(np.array(lat0)))
def obj(p):
    u = jax.nn.sigmoid(p['shape'])                    # smoothing acts on log-rates inside the box
    u = jnp.concatenate([u[:, :m]@G.T, u[:, m:]], 1); r = jnp.exp(jnp.log(lo)[:, None]+jnp.log(hi/lo)[:, None]*u)
    return suche.value(da, *r), r
vg = jax.jit(jax.vmap(jax.value_and_grad(lambda p: obj(p)[0][0])))
p, mo, v = p0['shape'], 0., 0.; best = -9; arg = None
its = 110
for it in range(its):
    val, g = vg(dict(shape=p)); g = jnp.nan_to_num(g['shape']); g = g/(jnp.sqrt((g**2).sum((1, 2), keepdims=True))+1e-300)
    val = np.where(np.isfinite(val), val, -9); k = val.argmax()
    if it == 0: first = val.max()
    if val[k] > best: best = val[k]; arg = p[k]
    mo = .9*mo+.1*g; v = .97*v+.03*g*g; p = p+.25*(1-it/its)*mo/(jnp.sqrt(v)+1e-6)
(_, (el, prev, rel)), r = obj(dict(shape=arg)); r = np.array(r)
_, I = cohort(1., np.array(da), *r[:3]); chk = r[3]@I[:, 3]/(r[3]@I[:, 1])
print(f'{name} f={f:g} sd={sd:g} y: start {first:.3f} -> max R={best:.4g} elasticity={float(el):.3g} (scipy {chk:.3g}) mean_i={float(prev):.3g} Phi/Phi0={float(rel):.3g}')
