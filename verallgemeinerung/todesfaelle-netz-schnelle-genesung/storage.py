"""One city in the original rates: storage function U and its derivative along the flow (SATZ.md, sections 4 and 5).

x' = Lam-(mu+nu)x+dl z-J, a' = J-r a, y' = al a-rho y, z' = ka a+ga y+nu x-ez z.   Units: J* = 1, l = x*.
All filters are evaluated as affine functions of the state; that this is possible is itself checked (`defect`)."""
import numpy as np

log = np.log
h = lambda q: q - 1 - log(q)


def random_city(rng, kind, wide=3.0, nu_max=2.0):
    """kind 'I', 'II' (nu = 0 or eta = 0), or 'C' (lifelong immunity)"""
    L = lambda w=wide: np.exp(rng.uniform(-w, w))
    while True:
        c = dict(mu=L() * np.exp(-rng.uniform(0, 4)), al=L(), ka=L(), ga=L(), dl=L(),
                 da=L() if rng.random() < .7 else 0., dy=L() if rng.random() < .7 else 0., et=0., nu=0., l=L(6))
        if rng.random() < .5:
            c['et'] = L()
        elif kind != 'I' and rng.random() < .7:
            c['nu'] = L(nu_max + 1)
        if c['da'] + c['dy'] + c['et'] == 0:
            c['da'] = L()
        if kind == 'C':
            c['dl'] = 0.
        c = complete(c)
        if kind == 'C':
            return c
        fast = c['ka'] * (c['rh'] - c['ph']) > c['al'] * c['ga'] * (1 + 1e-6)
        one = c['ka'] * (c['eh'] - c['ph']) >= c['al'] * c['ga']
        if fast and one == (kind == 'I'):
            c['kind'] = kind
            return prepare(c)


def complete(c):
    mu, al, ka, ga, dl, da, dy, et, nu, l = (c[k] for k in ('mu', 'al', 'ka', 'ga', 'dl', 'da', 'dy', 'et', 'nu', 'l'))
    c.update(rh=al + ka + da, ph=ga + dy, eh=dl + et, kind='C')
    r, rho, ez = c['rh'] + mu, c['ph'] + mu, c['eh'] + mu
    a, y = 1 / r, al / (r * rho)
    z = (ka * a + ga * y + nu * l) / ez
    c.update(r=r, rho=rho, ez=ez, eq=np.array([l, a, y, z]), Lam=(mu + nu) * l - dl * z + 1)
    c['A'] = np.array([[-(mu + nu), 0, 0, dl], [0, -r, 0, 0], [0, al, -rho, 0], [nu, ka, ga, -ez]])
    c['b'] = np.array([-1., 1, 0, 0])
    return c


def filt(c, rate, target):
    """affine function w.state+k with (w.state+k)' = rate*(target-(w.state+k)); target = (vector, value at eq)"""
    w = np.linalg.solve(c['A'].T + rate * np.eye(4), rate * target)
    c['defect'] = max(c.get('defect', 0), abs(w @ c['b']) / np.abs(w).max())
    return w


def prepare(c):
    mu, al, ka, ga, dl, nu, l, r = (c[k] for k in ('mu', 'al', 'ka', 'ga', 'dl', 'nu', 'l', 'r'))
    R, P, E = c['rh'], c['ph'], c['eh']
    ex, ea = np.array([1 / l, 0, 0, 0]), np.array([0, r, 0, 0])
    if c['kind'] == 'II':
        N = np.poly([-E, -R, -P]) - dl * np.array([0, 0, ka, ka * P + al * ga])
        roots = np.sort(-np.roots(N).real)
        c['order'] = 0 < roots[0] < P < roots[1] < R < roots[2] and roots[0] < E <= roots[1] * (1 + 1e-9)
        b = np.array([roots[i] * (R - roots[i]) * (P - roots[i]) / np.prod([roots[j] - roots[i] for j in range(3) if j != i])
                      for i in range(3)])
        A0 = dl * (ka * P + al * ga)
        ci = [b[i] * (roots[i] - E) * (roots[i] - roots[0]) / roots[i] for i in (1, 2)]
        c['w'] = np.array([ci[0] * roots[2], ci[1] * roots[1]]) / A0
        c['k'] = l * A0 / np.array([roots[2], roots[1]])
        m, li = roots[0], roots[1:]
        k = c['k']
        c['beta'] = np.where(k <= li, li / k, (m + li - m * li / k) / k)
        c.update(roots=roots, bi=b, lam=roots + mu, W=np.array([filt(c, q + mu, ex) for q in roots]))
    else:
        eps = 1 / (r * l)
        q = R * np.poly([-P, -E]) - dl * np.array([0, ka, ka * P + al * ga])
        n = np.sort(-np.roots(q).real)
        c['order'] = 0 < n[0] < P < n[1] <= E * (1 + 1e-9)
        m = np.array([n[0] * (P - n[0]) * (E - n[0]) / (n[1] - n[0]), n[1] * (P - n[1]) * (E - n[1]) / (n[0] - n[1])])
        lam = n + mu
        c.update(eps=eps, m=m, lam=lam, W=np.array([filt(c, q_, ex + eps * ea) for q_ in lam]))
    return c


def sigma_K(xi, q):
    chi2 = np.where(xi >= 1, 1 / xi, (1 - .5 * log(np.minimum(xi, 1))) ** 2)
    return (1 - chi2) / q


def int_sigma_K(xi, q):
    small = 1.5 * (xi * log(xi) - xi + 1) - .25 * xi * log(xi) ** 2
    return np.where(xi >= 1, h(xi), small) / q


def bound(c, st, J):
    """right side of (1) in SATZ.md: h(1/s)+(1-1/s)D+h(j/e)  with x'+J = 1-D"""
    s, e = st[:, 0] / c['eq'][0], st[:, 1] / c['eq'][1]
    xd = (st @ c['A'].T)[:, 0] + c['Lam'] - J
    return h(1 / s) + (1 - 1 / s) * (1 - xd - J) + h(J / e)


def storage(c, st, J, vp=None, off=()):
    """returns U, U', margins (must be > 0), frozen flag. off: names of terms left out (controls)"""
    l, r, mu, nu = c['l'], c['r'], c['mu'], c['nu']
    s, e = st[:, 0] / c['eq'][0], st[:, 1] / c['eq'][1]
    zero = np.zeros(len(st))
    if c['kind'] == 'C':
        return zero, zero, np.ones(len(st)), zero > 1
    d = st - c['eq']
    if c['kind'] == 'II':
        X = 1 + d @ c['W'].T
        lam, lh = c['lam'], c['roots']
        dX = lam * (s[:, None] - X)
        Y, dY = (lh * X + mu) / lam, lh * dX / lam
        U, dU, marg = zero.copy(), zero.copy(), X.min(1)
        for i in (0, 1):
            li, m, k, be, w = lh[i + 1], lh[0], c['k'][i], c['beta'][i], c['w'][i]
            q, dd = max(1, be), 1 + be
            xi, dxi = 1 + k * (Y[:, 0] - Y[:, i + 1]) / (li - m), k * (dY[:, 0] - dY[:, i + 1]) / (li - m)
            M = (li * Y[:, i + 1] - m * Y[:, 0]) / (li - m) + be * xi
            dM = (li * dY[:, i + 1] - m * dY[:, 0]) / (li - m) + be * dxi
            marg = np.minimum(marg, np.minimum(xi, (M - s) / M))
            xi, M = np.maximum(xi, 1e-300), np.maximum(M, 1e-300)
            if 'sigma' not in off:
                U += w * int_sigma_K(xi, q) / k
                dU += w * sigma_K(xi, q) * dxi / k
            if 'M' not in off:
                U += w * k / (li * m) * dd * h(M / dd)
                dU += w * k / (li * m) * (1 - dd / M) * dM
        if nu > 0 and 'vacc' not in off:
            Xp = np.maximum(X, 1e-300)
            U += nu * l * (c['bi'] / lam ** 2 * h(Xp)).sum(1)
            dU += nu * l * (c['bi'] / lam ** 2 * (1 - 1 / Xp) * dX).sum(1)
        return U, dU, marg, zero > 1
    eps, lam = c['eps'], c['lam']
    sg = s + eps * e
    X = 1 + eps + d @ c['W'].T
    dX = lam * (sg[:, None] - X)
    xd = (st @ c['A'].T)[:, 0] + c['Lam'] - J
    de, dsg = r * (J - e), (xd + J - e) / l
    t0 = eps + vp
    frozen = sg < t0
    column = lambda t, q: q if t.ndim == 1 else q[:, None]
    H = lambda t: 1 / (np.maximum(t, column(t, t0)) - eps) - 1
    calH = lambda t: np.where(t >= column(t, t0), -h(np.maximum(t, column(t, t0)) - eps),
                              -h(column(t, vp)) + (t - column(t, t0)) * (1 / column(t, vp) - 1))
    tau = np.maximum(sg, t0)
    so, s1 = tau - eps * e, tau - eps
    # P = int_1^e (1/(tau-eps v)-1)(1-1/v) dv
    P = -log(so / s1) / eps - (log(e) - log(so / s1)) / tau - h(e)
    Pe = (1 / so - 1) * (1 - 1 / e)
    Z = e * s1 / so                    # Theta = int_1^e (1-1/v)/(tau-eps v)^2 dv = (h(Z))/tau^2 ... see identities.py
    Th = np.where(frozen, 0, h(Z) / tau ** 2)
    U = -l * h(s)
    dU = -(1 - 1 / s) * xd
    if 'P' not in off:
        U, dU = U + P / r, dU + (Pe * de - Th * dsg) / r
    if 'H' not in off:
        f = 1 / (c['rh'] * eps)
        co = c['m'] / lam ** 2
        U = U - f * (calH(sg) + (co * calH(X)).sum(1))
        dU = dU - f * (H(sg) * dsg + (co * H(X) * dX).sum(1))
    return U, dU, X.min(1), frozen
