"""Hint, floating point.  How large must the case fatality alpha/(alpha+gamma+d) of the worse affected group be, so that
two groups (proportional mixing) show (a) several endemic equilibria for some R0, (b) an unstable endemic
equilibrium at R0 > 1?
Free: case fatality of each group (at most the bound), group numbers R_1 in [1, 20], R_2 in [0.05, 1], size of the groups.
Case `same`: both groups have life expectancy 70 years, the given infectious period and duration of immunity.
Case `differ`: life expectancies 20 to 80 years; infectious periods and immunity up to a factor 3 around the given values.
Cross-entropy search inside a bisection over the bound: the values are upper estimates of the true thresholds.
Usage: fatality_threshold.py <infectious period in days> same|differ [seed]"""
import sys
import numpy as np

np.seterr(all="ignore")
DAYS, CASE = float(sys.argv[1]), sys.argv[2]
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
TOP = 7.0                                              # log odds of the largest fatality tried, 99.9 %


def setup(w, bound, years, equal):
    n = len(w)
    if CASE == "same":
        life, per, imm = np.full((n, 2), 70.0), np.full((n, 2), DAYS / 365), np.full((n, 2), float(years))
    else:
        life = 20 * 4 ** w[:, 5:7]
        per = DAYS / 365 * 3 ** (2 * w[:, 7:9] - 1)
        imm = years * 3 ** (2 * w[:, 9:11] - 1)
    d, g, xi = 1 / life, 1 / per, 1 / imm
    lo = bound * 1e-3
    f = lo * (bound / lo) ** w[:, :2]
    if equal:
        f = np.repeat(f[:, :1], 2, 1)
    al = f / (1 - f) * (g + d)
    a, q = al / d, g / (d + xi)
    c = 1 + a + q
    th = np.stack([20 ** w[:, 2], 0.05 ** w[:, 3]], 1)
    phi = 10 ** (-7 + 7 * w[:, 4])[:, None]
    T = th * (1 + a * phi) / (1 + c * th * phi) - 1
    m2 = -T[:, 0] / T[:, 1]
    m = np.stack([np.ones_like(m2), m2], 1)
    return d, g, xi, al, a, q, c, th, phi, m, (m2 > 1e-4) & (m2 < 1e4)


def score_multi(w, *arg):
    d, g, xi, al, a, q, c, th, phi, m, ok = setup(w, *arg)
    y = m * th / (1 + c * th * phi) ** 2
    up, down = (y * a).sum(1), (y * c * th).sum(1)
    return np.where(ok, (up - down) / (up + down), -2)  # > 0: H increases at this root, so there is another root


def score_wave(w, *arg):
    d, g, xi, al, a, q, c, th, phi, m, ok = setup(w, *arg)
    n = len(w)
    r = g + d + al
    t = th * r
    lam = t * phi
    I = m / (r / lam + c)
    S = r * I / lam
    M = (S + I + q * I).sum(1)[:, None, None]
    J = np.zeros((n, 6, 6))
    B = (t * S)[:, :, None] / M * np.ones((1, 1, 2))
    p = phi[:, :, None]
    dg = lambda v: np.eye(2)[None] * v[:, :, None]
    J[:, 2:4, :2] = dg(lam) - p * B
    J[:, 2:4, 2:4] = (1 - p) * B - dg(r)
    J[:, 2:4, 4:] = -p * B
    J[:, :2] = -J[:, 2:4]
    J[:, :2, 2:4] -= dg(r)
    J[:, :2, :2] -= dg(d)
    J[:, :2, 4:] += dg(xi)
    J[:, 4:, 2:4] = dg(g)
    J[:, 4:, 4:] = -dg(d + xi)
    J[~np.isfinite(J)] = 0
    s = np.linalg.eigvals(J).real.max(1) / d.min(1)
    R0 = (m * th).sum(1) / m.sum(1)
    return np.where(ok & (R0 > 1), s, -10 - np.clip(1 - R0, 0, 9))


def feasible(score, *arg, pop=2500, keep=80, rounds=20, restarts=3):
    dim = 5 if CASE == "same" else 11
    for _ in range(restarts):
        w = rng.uniform(0, 1, (4 * pop, dim))
        for _ in range(rounds):
            s = np.nan_to_num(score(w, *arg), nan=-99)
            if s.max() > 1e-6:
                return True
            top = w[np.argsort(-s)[:keep]]
            other = top[rng.integers(0, keep, (2, pop))]
            w = np.clip(top[rng.integers(0, keep, pop)] + 0.7 * (other[0] - other[1]) + rng.normal(0, 0.02, (pop, dim)), 0, 1)
    return False


def threshold(score, years, equal):
    if CASE == "same" and equal:
        return "excluded (Theorem 6)"
    lo, hi = -7.0, TOP
    if not feasible(score, 1 / (1 + np.exp(-hi)), years, equal):
        return "none up to 99.9%"
    for _ in range(7):
        mid = (lo + hi) / 2
        if feasible(score, 1 / (1 + np.exp(-mid)), years, equal):
            hi = mid
        else:
            lo = mid
    v = 100 / (1 + np.exp(-hi))
    return f"{v:.0f}%" if v >= 10 else f"{v:.2g}%"


if __name__ == "__main__":
    print(f"[{CASE}] infectious period {DAYS:g} days")
    print("  immunity: several equilibria, free / equal fatality; instability at R0 > 1, free / equal fatality")
    for years in (0.5, 2, 10, 50):
        out = [threshold(sc, years, eq) for sc in (score_multi, score_wave) for eq in (False, True)]
        if CASE == "same":
            d, g = 1 / 70, 365 / DAYS
            odds = d * (1 + g / (d + 1 / years)) / (g + d)
            out.append(f"[several equilibria excluded below {100 * odds / (1 + odds):.2g}%, Theorem 5]")
        print(f"  {years:g} years:", " / ".join(out[:2]) + ";  " + " / ".join(out[2:4]), *out[4:], flush=True)
