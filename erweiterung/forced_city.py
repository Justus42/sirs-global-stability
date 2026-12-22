"""Does one SEIRS city smooth its input?  J(y) <= J(f) for every periodic force of infection f > 0?

City:  e' = x f - s e,  y' = s e - g y,  z' = g y - d z,  x = 1 - e - y - z   (g = 1 by choice of time unit)
Gap:   J(q) = ln(mean q) - mean(ln q) >= 0, zero only for constant q.
If J(y) <= J(f) holds with equality only for constant f, networks converge (SATZ.md).
The search maximises J(y)/J(f) over f, the period and the rates (gradient ascent, JAX).
f is constant on N equal steps; each step is solved by a matrix exponential, the periodic state by a linear solve.
Usage: python forced_city.py [model] [starts] [seed] [floor];  model = seirs | sirs (control: < 1) | stages20 (control: > 1)
"""
import sys
import jax
import jax.numpy as jnp
import numpy as np

jax.config.update("jax_enable_x64", True)
N = 64


def generator(model, rates):
    """x' = A0 x + f A1 x on the non-susceptible stages, last entry is the constant 1; index of y."""
    if model == "sirs":
        r, iy = [1.0, rates[1]], 0
    elif model == "seirs":
        r, iy = [rates[0], 1.0, rates[1]], 1
    else:
        k = int(model[6:])
        r, iy = [1.0] + [rates[1]] * k, 0
    m = len(r)
    A0 = jnp.zeros((m + 1, m + 1))
    for i in range(m):
        A0 = A0.at[i, i].add(-r[i])
        if i:
            A0 = A0.at[i, i - 1].add(r[i - 1])
    A1 = jnp.zeros((m + 1, m + 1)).at[0, :m].set(-1.0).at[0, m].set(1.0)
    return A0, A1, iy


def expm(A, squarings=9):
    """Taylor of degree 8 with a fixed number of squarings; fast under vmap, exact enough for |A| < 100."""
    A = A / 2 ** squarings
    S = term = jnp.eye(A.shape[0])
    for k in range(1, 9):
        term = term @ A / k
        S = S + term
    for _ in range(squarings):
        S = S @ S
    return S


def orbit(par, model):
    """par = ln(sigma), ln(delta), ln(period), ln f on the grid. Returns f and y at the grid points."""
    A0, A1, iy = generator(model, jnp.exp(par[:2]))
    T, f = jnp.exp(par[2]), jnp.exp(par[3:])
    P = jax.vmap(lambda q: expm((A0 + q * A1) * T / N))(f)
    m = A0.shape[0] - 1
    _, cum = jax.lax.scan(lambda S, p: (p @ S, p @ S), jnp.eye(m + 1), P)
    M = cum[-1]
    x0 = jnp.linalg.solve(jnp.eye(m) - M[:m, :m], M[:m, m])
    X = jnp.einsum("tij,j->ti", cum, jnp.append(x0, 1.0))
    return f, X, iy


def gaps(par, model):
    f, X, iy = orbit(par, model)
    y = X[:, iy]
    mid = 0.5 * (y + jnp.roll(y, 1))                    # y between grid points, second order
    J = lambda q: jnp.log(jnp.mean(q)) - jnp.mean(jnp.log(q))
    return J(mid), J(f)


def loss(par, model, floor):
    """The ratio tends to 1 for weak slow forcing, so the mean of ln f is held above ln(floor)."""
    a, b = gaps(par, model)
    # penalty keeps f away from the constant function (ratio 0/0) and the rates in a sane box
    box = jnp.sum(jnp.maximum(jnp.abs(par[:3] - jnp.array([0, 0, 1.0])) - 4.0, 0) ** 2)
    box += jnp.maximum(jnp.log(floor) - jnp.mean(par[3:]), 0) ** 2
    return -a / b + box + 1e-3 * jnp.maximum(-jnp.log(b / 1e-3), 0) ** 2


def run(model, starts, seed, floor, steps=800):
    rng = np.random.default_rng(seed)
    t = np.arange(N) / N
    p0 = []
    for _ in range(starts):
        amp = np.exp(rng.uniform(-1.5, 1.5))
        w = sum(rng.normal() / k * np.cos(2 * np.pi * k * (t + rng.uniform())) for k in range(1, 4))
        p0.append(np.concatenate([rng.uniform(-3, 3, 2), [rng.uniform(-1, 4)], np.log(floor) + rng.uniform(0, 3) + amp * w]))
    p = jnp.array(p0)

    @jax.jit
    def step(p, m, v, k):
        l, g = jax.vmap(jax.value_and_grad(lambda q: loss(q, model, floor)))(p)
        g = jnp.where(jnp.isfinite(g), g, 0.0)
        m = 0.9 * m + 0.1 * g
        v = 0.999 * v + 0.001 * g * g
        return p - 0.03 * (m / (1 - 0.9 ** k)) / (jnp.sqrt(v / (1 - 0.999 ** k)) + 1e-10), m, v, l
    m = v = jnp.zeros_like(p)
    for k in range(1, steps + 1):
        p, m, v, l = step(p, m, v, k)
    a, b = jax.vmap(lambda q: gaps(q, model))(p)
    return np.array(p), np.array(a), np.array(b)


if __name__ == "__main__":
    model = sys.argv[1] if len(sys.argv) > 1 else "seirs"
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 48
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    floor = float(sys.argv[4]) if len(sys.argv) > 4 else 0.3
    p, a, b = run(model, starts, seed, floor)
    r = a / b
    o = np.argsort(-r)
    print(f"{model}: {starts} starts, seed {seed}, floor {floor}; largest J(y)/J(f) = {np.nanmax(r):.5f}")
    for i in o[:6]:
        s, d, T = np.exp(p[i, :3])
        print(f"  ratio {r[i]:.5f}  J(y) {a[i]:.3g}  J(f) {b[i]:.3g}  sigma {s:.4g} delta {d:.4g} period {T:.4g} "
              f"f in [{np.exp(p[i,3:].min()):.3g}, {np.exp(p[i,3:].max()):.3g}]")
