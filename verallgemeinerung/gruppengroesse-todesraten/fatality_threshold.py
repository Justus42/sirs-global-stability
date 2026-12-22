"""Hint, floating point.  How large must the case fatality alpha/(alpha+gamma+d) of the worse affected group be, so that
two groups (proportional mixing) show (a) several endemic equilibria for some R0, (b) an unstable endemic
equilibrium at R0 > 1?
Free: case fatality of each group (at most the bound), group numbers R_1 in [1, 20], R_2 in [0.05, 1], size of the groups.
Case `same`: both groups have life expectancy 70 years, the given recovery time 1/gamma and duration of immunity.
Case `differ`: life expectancies 20 to 80 years; 1/gamma and immunity up to a factor 3 around the given values.
Random hill climbs, then the point found is followed to lower bounds: the values are upper estimates of the true thresholds.
Usage: fatality_threshold.py <1/gamma in days> same|differ [seed]"""
import sys
from multiprocessing import Pool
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


def score_wave(w, *arg, least=1.0):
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
    # Two groups, R0 > 1: there is only one endemic equilibrium, so instability means a complex pair with positive
    # real part.  Scoring the largest real part instead gets stuck on slow real eigenvalues near -d.
    ev = np.linalg.eigvals(J)
    s = np.where(ev.imag > 1e-12 * np.abs(ev), ev.real / np.maximum(ev.imag, 1e-300), -9).max(1)
    R0 = (m * th).sum(1) / m.sum(1)
    return np.where(ok & (R0 > least), np.clip(s, -9, None), -10 - np.clip(least - R0, 0, 9))


def score_wave_105(w, *arg):
    return score_wave(w, *arg, least=1.05)


def climb(score, w, sigma, rounds, *arg):
    """Independent random hill climbs, one per row of w, each with its own step size; stops at the first positive score.
    Independent on purpose: the region with waves is small, and a mixing population leaves it for a wide local optimum."""
    s = np.nan_to_num(score(w, *arg), nan=-99)
    sg = np.full(len(w), sigma)
    for _ in range(rounds):
        if s.max() > 1e-6:
            break
        v = np.clip(w + sg[:, None] * rng.normal(size=w.shape) * (rng.random(w.shape) < 0.4), 0, 1)
        t = np.nan_to_num(score(v, *arg), nan=-99)
        up = t > s
        w, s = np.where(up[:, None], v, w), np.maximum(s, t)
        sg = np.clip(np.where(up, sg * 1.5, sg * 0.9), 1e-4, 0.4)
    return w[s.argmax()], s.max() > 1e-6


def threshold(score, years, equal, starts=4):
    """Tries increasing bounds until a point is found, then follows this point to lower bounds in shrinking steps."""
    if CASE == "same" and equal:
        return "excluded (Theorem 6)"
    level = lambda x: 1 / (1 + np.exp(-x))
    dim = 5 if CASE == "same" else 11
    found = []
    for _ in range(starts):
        for x in (-4.0, -3.0, -2.0, -1.0, 0.0, 1.5, 3.5, TOP):
            w, ok = climb(score, rng.uniform(0, 1, (1000, dim)), 0.2, 150, level(x), years, equal)
            if ok:
                break
        else:
            continue
        step = 0.3
        while step > 0.01:
            near = np.clip(w + 0.05 * rng.normal(size=(200, dim)) * (rng.random((200, dim)) < 0.4), 0, 1)
            near[0] = w
            v, ok = climb(score, near, 0.03, 120, level(x - step), years, equal)
            if ok:
                w, x = v, x - step
            else:
                step /= 2
        found.append(100 * level(x))
    if not found:
        return "none up to 99.9%"
    return f"{min(found):.3g}% [{len(found)} of {starts} starts, worst {max(found):.3g}%]"


def line(years):
    global rng
    rng = np.random.default_rng([int(sys.argv[3]) if len(sys.argv) > 3 else 1, int(10 * years)])
    out = [threshold(sc, years, eq) for sc in (score_multi, score_wave, score_wave_105) for eq in (False, True)]
    text = f"  {years:g} years: " + ";  ".join(" / ".join(out[k:k + 2]) for k in (0, 2, 4))
    if CASE == "same":
        d, g = 1 / 70, 365 / DAYS
        odds = d * (1 + g / (d + 1 / years)) / (g + d)
        text += f"  [several equilibria excluded below {100 * odds / (1 + odds):.2g}%, Theorem 5]"
    return text


if __name__ == "__main__":
    print(f"[{CASE}] 1/gamma = {DAYS:g} days")
    print("  immunity: several equilibria; instability at R0 > 1; instability at R0 > 1.05; each: free / equal fatality")
    with Pool(4) as pool:
        for text in pool.imap(line, (0.5, 2, 10, 50)):
            print(text, flush=True)
