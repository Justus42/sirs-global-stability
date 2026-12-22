"""Attack on the inequality that PR 56, section 7 leaves open, parametrised by the ORIGINAL rates.
python open_ineq.py inside seed | outside seed (nu > ga, control) | link seed (does it bound V' from below as claimed?)"""
import sys
import numpy as np
from net import sairs

h = lambda r: r - 1 - np.log(r)


def setup(q, inside):
    """q rows: free numbers -> al, ka, ga, mu, nu, de, xs with ka < nu, (S), and nu <= ga iff inside."""
    s = lambda t: 1 / (1 + np.exp(-t))
    al = np.ones(len(q))
    nu, de = np.exp(q[:, 0]), np.exp(q[:, 1])
    ka = nu * s(q[:, 2]) * (q[:, 2] > -4)
    mu = np.exp(q[:, 3]) * (q[:, 3] > -4)
    ga = nu * (1 + np.exp(q[:, 4]) * (q[:, 4] > -6)) if inside else nu * s(q[:, 4])
    ok = (nu - ka) * (mu + de + nu) <= al * (mu + nu)
    return al, ka, ga, mu, nu, de, s(q[:, 5]), ok


def terms(par, st):
    al, ka, ga, mu, nu, de, xs = par
    A = mu + nu + de
    vr = 1 - (nu - ka) / al
    dh = de / vr
    m, e = np.maximum(A - dh, 0), dh - de
    gh, ah = ga + mu - m, vr * al
    y1 = ah / (gh + m)
    z1 = gh * y1 / (dh + m)
    a = (1 - xs) / (1 + y1 + z1)
    y, z = a * y1, a * z1
    S = np.exp(st)
    S = S / S.sum(1, keepdims=True)
    s, ep, v, u = S[:, 0] / xs, S[:, 1] / a, S[:, 2] / y, S[:, 3] / z
    M, D = a + y, dh * z
    Q, B = D + e * a, (ah + m + e) * a
    t = [m * (h(1 / s) + xs * h(s)), D * (np.log(s) - u + u / s), e * a * (np.log(s) - ep + ep / s),
         Q * M * (1 - 1 / u) * (u - v), Q * a * (1 - 1 / v) * (v - ep), B * h(1 + a / M * (ep / v - 1))]
    return sum(t), sum(abs(k) for k in t), (vr, dh, m, e, gh, ah, a, y, z, S, D, Q, B, M)


def attack(seed, inside, starts=400, pop=3000, rounds=120):
    rng = np.random.default_rng(seed)
    low, hits = np.inf, 0
    for _ in range(starts):
        q = rng.normal(0, 3, (pop, 6))
        eqst = rng.normal(0, 1, (pop, 4)) * rng.choice([.1, 1, 4, 10], (pop, 1))
        Z = np.c_[q, eqst]

        def val(Z):
            *par, ok = setup(Z[:, :6], inside)
            with np.errstate(all="ignore"):
                v, sc, rest = terms(par, Z[:, 6:])
                r = v / sc
            good = ok & np.isfinite(r) & (rest[4] > 0) & (sc > 1e-7 * rest[12]) & (np.abs(Z[:, :6]) < 12).all(1) & (np.abs(Z[:, 6:]) < 20).all(1)
            return np.where(good, r, 9.)
        f = val(Z)
        for i in range(rounds):
            k = np.argsort(f)[:100]
            Y = np.repeat(Z[k], 10, 0)
            Y = Y + rng.normal(size=Y.shape) * rng.choice([1, .2, .03, .003], (len(Y), 1)) * (rng.random(Y.shape) < .5)
            g = val(Y)
            Z, f = np.r_[Z[k], Y], np.r_[f[k], g]
        low = min(low, f.min())
        hits += f.min() < -1e-8
    print(f"open inequality, {'nu <= ga' if inside else 'nu > ga (control)'}, seed {seed}: {starts} directed searches over rates and state, "
          f"negative in {hits}, smallest value/scale {low:.2e}")


def link(seed, cases=300):
    """V' of the function described in section 7, from the original model (one city), against minus the left-hand side."""
    rng = np.random.default_rng(seed)
    used, worst = 0, -np.inf
    while used < cases:
        *par, ok = setup(rng.normal(0, 1.5, (1, 6)), True)
        if not ok[0]:
            continue
        al, ka, ga, mu, nu, de, xs = par
        lhs, sc, (vr, dh, m, e, gh, ah, a, y, z, S, D, Q, B, M) = terms([np.repeat(t, 2000) for t in par], rng.normal(0, 1, (2000, 4)) * rng.choice([.3, 2, 6], (2000, 1)) +
                                                                          0)
        if a.min() <= 0:
            continue
        X = (mu + de) / (mu + nu + de)
        # infection from both stages, random split, W fixed by the equilibrium J* = (al+ka+mu) a*
        sp = rng.random()
        WA, WI = sp * B[:1] / (xs * a[0]) / X, (1 - sp) * B[:1] / (xs * y[0] / vr[0]) / X
        N = sairs(al, ka, ga, mu, nu, de, WA[:, None], WI[:, None])
        dx, dI = N.rhs(S[:, :1] * X, np.c_[S[:, 1], S[:, 2] / vr] * X)
        ds, da, dyh = dx[:, 0] / X, dI[:, 0] / X, dI[:, 1] / X * vr
        dz = -ds - da - dyh
        th, r = a / M, ah + m + e
        G = lambda q, qs, dq: (1 - qs / q) * dq
        ep, v = S[:, 1] / a, S[:, 2] / y
        dep, dv = da / a, dyh / y
        mix = (1 - th) * v + th * ep
        infl = (1 - sp) * B                                                    # weight of G(y) from step 1
        parts = np.c_[G(S[:, 0], xs, ds), G(S[:, 1], a, da), infl / ((gh + m) * y) * G(S[:, 2], y, dyh),
                      Q * M / ((dh + m) * z) * G(S[:, 3], z, dz), Q * a / ((gh + m) * y) * G(S[:, 2], y, dyh),
                      B / ((1 - th) * r) * (((1 - th) * dv + th * dep) / mix - (1 - th) * dv / v - th * dep / ep)]
        worst = max(worst, ((parts.sum(1) + lhs) / (np.abs(parts).sum(1) + np.abs(lhs))).max())
        used += 1
    print(f"link seed {seed}: {used} rate sets, largest (V' + left-hand side)/scale {worst:.1e}  (<= 0 means V' <= -left-hand side)")


mode, seed = sys.argv[1], int(sys.argv[2])
link(seed) if mode == "link" else attack(seed, mode == "inside")
