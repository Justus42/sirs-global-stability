"""Search for a city that can amplify an incoming wave of infection (needs jax).

A city is driven by a periodic contact pattern phi(t) (phi = 1 in equilibrium).  If a storage function exists for the city,
then I = mean[h(phi) - h(e)] >= 0 on every periodic orbit, e = a/a*, only the first stage infects (the worst case).
I < 0 for one city would allow growing waves around a ring of equal cities.  Backward Euler keeps every convex storage function valid.
Minimised is I/size over phi, the step sizes and the rates (L-BFGS, random starts).
Usage: search.py MODE SECONDS SEED, MODE = chain4 | chain2 (controls, K stages of immunity, no vaccination) | short | early
  short: kappa < gamma, hypothesis (d) violated through delta, 5 delta > 6 nu
  early: kappa > gamma, hypothesis (a) of impfung-netz violated
"""
import sys
import time
import jax
import jax.numpy as jnp
import numpy as np
from scipy.optimize import minimize

jax.config.update("jax_enable_x64", True)
N = 160


def h1(d):
    return jnp.where(jnp.abs(d) < 1e-3, d * d / 2 - d**3 / 3 + d**4 / 4, d - jnp.log1p(jnp.maximum(d, -1 + 1e-300)))


def orbit(step, n, phi, dt):
    """periodic orbit of a recursion whose step is affine in the state: Z holds matrix columns and the inhomogeneous column"""
    Zt, _ = jax.lax.scan(lambda Z, x: (step(Z, x, jnp.zeros(n + 1).at[n].set(1.0))[0], 0.0), jnp.eye(n, n + 1), (phi, dt))
    z0 = jnp.linalg.solve(jnp.eye(n) - Zt[:, :n], Zt[:, n])
    return jax.lax.scan(lambda z, x: step(z, x, 1.0), z0, (phi, dt))[1]


def city(phi, dt, rates):
    al, ka, ga, de, nu, P = rates
    r, A, xs = al + ka, nu + de, 1 / (1 + P)
    J = A * (1 - xs) / (1 + de * (1 / r + al / (r * ga)))
    a, y = J / r, al * J / (r * ga)

    def step(Z, x, one):
        f, k = x
        s, e, v = Z
        c1, c2 = 1 / (1 + k * r), 1 / (1 + k * ga)
        s = (xs * s - k * de * (a * c1 * e + y * c2 * (v + k * ga * c1 * e)) + k * A * one) / (
            xs + k * (A * xs + J * f + de * (a + y * c2 * k * ga) * c1 * k * r * f))
        e = c1 * (e + k * r * f * s)
        Z = jnp.stack([s, e, c2 * (v + k * ga * e)])
        return Z, (Z[0], Z[1])

    return orbit(step, 3, phi, dt)


def chain(K):
    def orb(phi, dt, rates):
        r, d, P = rates
        xs = 1 / (1 + P)
        J = (1 - xs) / (1 / r + K / d)
        a, z = J / r, J / d

        def step(Z, x, one):
            f, k = x
            c1, c = 1 / (1 + k * r), 1 / (1 + k * d)
            p, q = [c1 * Z[0]], [c1 * k * r * f]                    # new state = p + q s
            for j in range(K):
                p.append(c * (Z[j + 1] + k * d * p[-1]))
                q.append(c * k * d * q[-1])
            s = (one - a * p[0] - z * sum(p[1:])) / (xs + a * q[0] + z * sum(q[1:]))
            Z = jnp.stack([i + j * s for i, j in zip(p, q)])
            return Z, (s, Z[0])

        return orbit(step, K + 1, phi, dt)
    return orb


def between(lo, hi, t):
    return lo + (hi - lo) * jax.nn.sigmoid(t)


def rates_chain(x):
    return jnp.array([1.0, jnp.exp(between(-7, 2, x[0])), jnp.exp(between(-3, 7, x[1]))])


def rates_short(x, L=5):
    ga, P = jnp.exp(between(-L, L, x[0])), jnp.exp(between(-3, L, x[1]))
    ka = ga * between(0, 0.99, x[2])
    G = (1 + ka) * ga / (1 + ga)
    de = G * jnp.minimum(1 + ka, ga) / (ga - ka) * jnp.exp(between(0, L, x[3]))
    return jnp.array([1.0, ka, ga, de, de * 5 / 6 * jnp.exp(between(-L, 0, x[4])), P])


def rates_early(x, L=5):
    ga, P = jnp.exp(between(-L, L, x[0])), jnp.exp(between(-3, L, x[1]))
    ka, de = ga + jnp.exp(between(-L, L, x[2])), jnp.exp(between(-L, L, x[3]))
    G = (1 + ka) * ga / (1 + ga)
    nu = de * (ka - G) / (G + de) * jnp.exp(between(-L, 0, x[4]))
    return jnp.array([1.0, ka, ga, de, nu, P])


def search(orb, rates, nx, seconds, seed):
    rng = np.random.default_rng(seed)

    def parts(z):
        psi, dt, q = z[:N], jnp.exp(z[N:2 * N]), rates(z[2 * N:])
        s, e = orb(jnp.exp(psi), dt, q)
        w = dt / dt.sum()
        I = (w * (h1(jnp.expm1(psi)) - h1(e - 1))).sum()
        g, P = (w * psi**2).sum(), q[-1]
        return I / (g / (1 + g) * P / (1 + P) + 1e-14), (I, q, s.min(), s.max())

    vg = jax.jit(jax.value_and_grad(lambda z: parts(z)[0]))

    def fun(z):
        v, g = vg(z)
        v, g = float(v), np.array(g)
        return (v, g) if np.isfinite(v) and np.isfinite(g).all() else (1e3, 0 * z)

    out, t0 = [], time.time()
    th = 2 * np.pi * (np.arange(N) + 0.5) / N
    while time.time() - t0 < seconds:
        amp, T = np.exp(rng.uniform(np.log(0.5), np.log(8))), np.exp(rng.uniform(-1, 6))
        psi = amp * (np.cos(th) + rng.uniform(0, 0.6) * np.cos(2 * th + rng.uniform(0, 6.3))) - rng.uniform(0, amp)
        z = np.r_[psi, np.log(T / N) + rng.uniform(0, 1.5) * np.cos(th + rng.uniform(0, 6.3)), rng.normal(size=nx) * 1.5]
        r = minimize(fun, z, jac=True, method="L-BFGS-B", options=dict(maxiter=200, maxcor=20),
                     bounds=[(-25, 25)] * N + [(-14, 6)] * N + [(-9, 9)] * nx)
        out.append((r.fun, r.x))
    out.sort(key=lambda t: t[0])
    print(f"runs {len(out)}, with I < 0: {sum(f < 0 for f, _ in out)}")
    for f, z in out[:4]:
        _, (I, q, lo, hi) = parts(z)
        print(f"  I/size {f:+.2e}  I {float(I):+.2e}  rates {np.array2string(np.array(q), precision=3)}  s in [{float(lo):.3g}, {float(hi):.3g}]")


if __name__ == "__main__":
    mode, seconds, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
    print(f"{mode}, {seconds:.0f} s, seed {seed}")
    if mode.startswith("chain"):
        search(chain(int(mode[5:])), rates_chain, 2, seconds, seed)
    else:
        search(city, {"short": rates_short, "early": rates_early}[mode], 5, seconds, seed)
