"""States of the two-city model and the search for states with V' > 0."""
import numpy as np

H_MAX = 35


def decode(q):
    """q = (log y_1, log y_2, logit of z_i/(1-y_i)) -> (y, z, x), each without cancellation."""
    y = np.exp(np.minimum(q[:, :2], -1e-12))
    u = -np.expm1(np.minimum(q[:, :2], -1e-12))
    return y, u / (1 + np.exp(-q[:, 2:])), u / (1 + np.exp(q[:, 2:]))


def encode(y, z):
    h = np.clip(z / (1 - y), 1e-15, 1 - 1e-15)
    return np.hstack([np.log(y), np.log(h) - np.log1p(-h)])


def clip(q):
    q[..., :2] = np.clip(q[..., :2], -45, -1e-9)
    q[..., 2:] = np.clip(q[..., 2:], -H_MAX, H_MAX)
    return q


def unit(rows):
    return rows / np.maximum(np.linalg.norm(rows, axis=1, keepdims=True), 1e-300)


def sample_states(S, rng, m):
    """Seven families: broad, both cities near y=0, all scales around s*, moderate,
    one city near a corner, slow manifold (y aligned with its Perron direction), outbreaks."""
    k = m // 7
    star = encode(S.y[None], S.z[None])[0]
    lg = lambda s=1.5: rng.logistic(size=(k, 2)) * s
    broad = np.hstack([-rng.exponential(3.0, (k, 2)), lg()])
    ratio = star[:2] + rng.normal(size=(k, 2)) * 1.5 - rng.uniform(0, 28, (k, 1))
    small = np.hstack([ratio, star[2:] + rng.normal(size=(k, 2)) * 10 ** rng.uniform(-2, .7, (k, 1))])
    local = star + rng.normal(size=(k, 4)) * 10 ** rng.uniform(-5, .7, (k, 1))
    mid = np.hstack([star[:2] + rng.normal(size=(k, 2)) * 2, lg()])
    q = star + rng.normal(size=(k, 4)) * 10 ** rng.uniform(-2, .5, (k, 1))
    corner = rng.random((k, 2)) < .5
    y = S.y * 10 ** -rng.uniform(.5, 12, (k, 2))
    x = np.minimum(y * 10 ** rng.uniform(-3, 3, (k, 2)), .99)
    h = np.where(rng.random((k, 2)) < .7, np.log((1 - y - x).clip(1e-3)) - np.log(x), lg(3.))
    one = np.hstack([np.where(corner, np.log(y), q[:, :2]), np.where(corner, h, q[:, 2:])])
    return clip(np.vstack([broad, small, local, mid, one, slow_states(S, rng, k), outbreak(S, rng, k)]))


def perron(S, x):
    """Positive direction v of the infected part for given x: (diag(x) W - diag(g)) v = lam v."""
    M = x[:, :, None] * S.W - np.diag(S.g)
    D = (M[:, 0, 0] - M[:, 1, 1]) / 2
    root = np.sqrt(D * D + M[:, 0, 1] * M[:, 1, 0])
    lam = (M[:, 0, 0] + M[:, 1, 1]) / 2 + root
    v = np.stack([np.where(D > 0, D + root, M[:, 0, 1]),
                  np.where(D > 0, M[:, 1, 0], root - D)], 1)
    return v / np.maximum(v.sum(1, keepdims=True), 1e-300), lam


def slow_states(S, rng, k):
    near = rng.random((k, 1)) < .5
    x = np.where(near, S.x * np.exp(rng.normal(size=(k, 2)) * 10 ** rng.uniform(-3, 0, (k, 1))),
                 rng.random((k, 2))).clip(1e-9, 1 - 1e-6)
    v, _ = perron(S, x)
    v = np.maximum(v, 1e-12) * np.exp(rng.normal(size=(k, 2)) * 10 ** rng.uniform(-3, 0, (k, 1)))
    size = S.y.sum() * np.exp(rng.normal(size=k) * rng.choice([.3, 2, 8], k))
    y = np.minimum(v * size[:, None], .999 * (1 - x))
    return clip(encode(np.maximum(y, 1e-19), 1 - x - y))


def outbreak(S, rng, k):
    """States with y of order one and hardly any immune or susceptible people."""
    f = rng.dirichlet([.4, .4, .4], (k, 2)).clip(1e-12)
    return clip(np.hstack([np.log(f[..., 1]), np.log(f[..., 2]) - np.log(f[..., 0])]))


def climb(f, q, rng, rounds=40, tries=12, step=None):
    val = f(q)
    step = np.full(len(q), .3) if step is None else step
    idx = np.arange(len(q))
    for _ in range(rounds):
        sp = 10 ** -rng.uniform(0, 3, (len(q), tries, 4)) * step[:, None, None]
        prop = clip(q[:, None] + rng.normal(size=sp.shape) * sp)
        v = f(prop.reshape(-1, 4)).reshape(len(q), tries)
        b = v.argmax(1)
        up = v[idx, b] > val
        q[up], val[up] = prop[idx, b][up], v[idx, b][up]
        step = step * np.where(up, 1.6, .6)
    return q, val


def attack(S, w, rng, m=14000, top=70, rounds=30, known=None):
    f = lambda q: unit(S.phi(*decode(q))) @ w
    fam = np.array_split(sample_states(S, rng, m), 7)
    if known is not None and len(known):
        fam.append(known)
    pick = [p[np.argsort(-f(p))[: max(4, top // 7)]] for p in fam]
    q = np.vstack(pick)
    star = encode(S.y[None], S.z[None])[0]
    return climb(f, q, rng, rounds, step=np.clip(.3 * np.linalg.norm(q - star, axis=1), 1e-6, 1))
