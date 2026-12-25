"""How small can the age differences be?  b and H take values in [1, K] times a base value, n age steps,
life span 75 years, infection lasting 1 to 2 weeks.  Lowers K step by step and minimises
Re P(iy)/|P(iy)| for the short-infection limit (BEWEIS.md, section 3); negative means instability.
Each result is then checked in the full SIRS model.  Local search: the thresholds are upper estimates.
Usage: search_contrast.py n w K1,K2,...   Needs jax."""
import sys
import jax
import jax.numpy as jnp
import numpy as np
from scipy.optimize import minimize
from steps import eigenvalue, char, r0

jax.config.update("jax_enable_x64", True)
OM, EMIN, EMAX = 75., 1 / 52, 1 / 26


def P(z, d, lam, H, w):
    """lam * P(z) of the short-infection limit, divided by its value of int H lam s; and R0."""
    s, p, out, S, R = 1., 0j, 0j, 0., 0.
    for k in range(d.shape[0]):
        m, D = lam[k] + w, d[k]
        si = w / m
        ds, q = s - si, m + z
        e1, e2 = jnp.exp(-m * D), jnp.exp(-q * D)
        c1, c2 = lam[k] * si / q, lam[k] * ds / z
        out += H[k] * lam[k] * ((p - c1 - c2) * (1 - e2) / q + c1 * D + c2 * (1 - e1) / m)
        S += H[k] * lam[k] * (si * D + ds * (1 - e1) / m)
        R += H[k] * lam[k] * D
        p, s = (p - c1 - c2) * e2 + c1 + c2 * e1, si + ds * e1
    return out / S, R / S


n, w, Ks = int(sys.argv[1]), float(sys.argv[2]), [float(x) for x in sys.argv[3].split(",")]


def unpack(x, K):
    dd = jnp.exp(x[:n - 1])
    lam = jnp.exp(x[3 * n - 1]) * K ** jax.nn.sigmoid(x[n - 1:2 * n - 1])
    return jnp.append(dd, OM - dd.sum()), lam, K ** jax.nn.sigmoid(x[2 * n - 1:3 * n - 1]), jnp.exp(x[3 * n])


def cost(x, K):
    d, lam, H, y = unpack(x, K)
    p, _ = P(1j * y, d, lam, H, w)
    eps = -p.imag / y
    pen = jnp.maximum(0, EMIN - eps) ** 2 + jnp.maximum(0, eps - EMAX) ** 2
    return p.real / jnp.abs(p) + 1e4 * pen + jnp.maximum(0, d[:-1].sum() - .8 * OM) ** 2


vg = jax.jit(jax.value_and_grad(cost))
rng, X = np.random.default_rng(0), None
np.set_printoptions(precision=3, suppress=True, linewidth=150)
for K in Ks:
    best = None
    for t in range(10 if X is None else 3):
        if X is None:
            x = np.zeros(3 * n + 1)
            x[:n - 1] = np.log(1.4 * min(1, (.2 / w) ** .5)) + rng.normal(size=n - 1) * .6
            x[n - 1:3 * n - 1] = rng.normal(size=2 * n) * 2
            x[2 * n - 2] = x[3 * n - 2] = -3
            x[3 * n - 1] = np.log(w * .3) + rng.normal() * .5
            x[3 * n] = np.log(2.3 * (w / .2) ** .5) + rng.normal() * .3
        else:
            x = X + rng.normal(size=3 * n + 1) * .2 * (t > 0)
        r = minimize(lambda v: tuple(np.asarray(q, float) for q in vg(v, K)), x, jac=True,
                     method="L-BFGS-B", options=dict(maxiter=300))
        if np.isfinite(r.fun) and (best is None or r.fun < best.fun):
            best = r
    X = best.x
    d, lam, H, y = unpack(X, K)
    p, _ = P(1j * y, d, lam, H, w)
    g = float(-y / p.imag)
    a = (np.array(d), np.array(lam), np.full(n, g), np.full(n, w), np.array(H))
    z, ok = eigenvalue(1j * float(y), *a)
    ok = ok and abs(char(z, *a)) < 1e-8
    print(f"n={n} immunity {1 / w:g} y, K={K:g}: full model z = {z.real:+.4f} {z.imag:+.3f}i {'ok' if ok else 'FAILED'}",
          f"R0={r0(*a):.2f} infection {365 / g:.1f} days | d", a[0], "J*b", a[1], "H", a[4], flush=True)
    if best.fun > 0:
        break
