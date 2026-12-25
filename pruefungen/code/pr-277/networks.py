"""Time runs against statements 1 and 2 (floating point, own scheme): networks with age, non-separable contacts and moving.

One step = one age class: infection pulse, moving (same matrix for S, I, R), recovery/waning.  These are the instantaneous
events for which Lemma 1 holds as well, so M(t) = max |ln Q/Q*| over the last life span must never rise, up to rounding.
Contacts: band in |a - a'| plus few hot spots, half of all city pairs cut, a ring kept.  R0 is set exactly by scaling.
Half of the cases have g = 2w everywhere.  Three starts: nearly everybody infected, one age class with 1e-9 infected,
and a start in which one city begins at a high and the others at a low level.
Control: example 5 (two equal cities, w = 0) must end in different states."""
from multiprocessing import Pool
import numpy as np

NA = 60


def simulate(birth, beta, g, w, mv, i0, spans, immune=None):
    """birth[k], beta[k,a,l,a'], per step: g, w (rate * step) [k,a], mv[a,k,l] share moving l -> k.  Returns force history."""
    K = len(birth)
    S = i0.shape[0]
    eg, ew = np.exp(-g), np.exp(-w)
    d = np.where(np.abs(g - w) < 1e-9, 1, g - w)
    h = np.where(np.abs(g - w) < 1e-9, g * eg, g * (ew - eg) / d)
    N = np.zeros((K, NA)); x = birth.copy()
    for a in range(NA):
        N[:, a] = x; x = mv[a] @ x
    i = i0 * N; r = np.zeros_like(i) if immune is None else immune * N; s = N - i - r
    B = beta.reshape(K * NA, K * NA).T
    hist = np.empty((spans * NA, S, K * NA))
    mvT = np.transpose(mv, (1, 2, 0))
    for t in range(spans * NA):
        lam = i.reshape(S, -1) @ B
        hist[t] = lam
        new = s * -np.expm1(-lam.reshape(S, K, NA))
        s = s - new; i = i + new
        s, i, r = (np.einsum("kla,zla->zka", mvT, y) for y in (s, i, r))
        s, i, r = s + i * (1 - eg - h) + r * (1 - ew), i * eg, i * h + r * ew
        for y, b in ((s, birth), (i, 0), (r, 0)):
            y[:, :, 1:] = y[:, :, :-1].copy(); y[:, :, 0] = b
    return hist, N


def r0(birth, beta, g, mv, N):
    K = len(birth); lam = np.ones((K, NA)); q = 1
    for _ in range(300):
        i = np.zeros((K, NA)); x = np.zeros(K)
        for a in range(NA):
            i[:, a] = x                                    # present at the start of the step, before infection
            x = np.exp(-g[:, a]) * (mv[a] @ (x + lam[:, a] * N[:, a]))
        new = (beta.reshape(K * NA, K * NA) @ i.reshape(-1)).reshape(K, NA)
        q = new.sum() / lam.sum(); lam = new / q
    return q


def random_case(job):
    seed, ratio, target = job
    rng = np.random.default_rng(seed)
    K = int(rng.integers(2, 5))
    cls = lambda lo, hi: np.exp(rng.uniform(np.log(lo), np.log(hi), (K, 6)))[:, np.arange(NA) * 6 // NA]
    g = cls(1, 200) / NA
    w = g / ratio * (1 if seed % 2 else np.exp(rng.uniform(0, 2, (K, 6)))[:, np.arange(NA) * 6 // NA])
    mv = np.zeros((NA, K, K))
    for c in range(6):
        out = np.exp(rng.normal(-3, 2, (K, K))) / NA * 10 * rng.integers(0, 2)
        np.fill_diagonal(out, 0)
        m = np.eye(K) + out; m = m / m.sum(0)              # column l: where people of city l go
        mv[c * NA // 6:(c + 1) * NA // 6] = m
    a = np.arange(NA)
    band = np.exp(-((a[:, None] - a[None]) / (NA * rng.uniform(0.02, 0.3)))**2)
    beta = np.zeros((K, NA, K, NA))
    for k in range(K):
        for l in range(K):
            if k == l or l == (k + 1) % K or rng.random() < 0.5:
                hot = np.zeros((NA, NA))
                for _ in range(3):
                    p, q = rng.integers(0, NA - 8, 2); hot[p:p + 8, q:q + 8] += np.exp(rng.normal(1, 1.5))
                beta[k, :, l] = np.exp(rng.normal(0, 1.5)) * (0.01 + rng.random() * band + hot)
    birth = np.exp(rng.normal(0, 1, K))
    N = np.zeros((K, NA)); x = birth.copy()
    for q in range(NA):
        N[:, q] = x; x = mv[q] @ x
    beta *= target / r0(birth, beta, g, mv, N)
    i0 = np.zeros((3, K, NA)); i0[0] = 0.95; i0[1, 0, NA // 6:NA // 3] = 1e-9; i0[2, 0] = 0.5; i0[2, 1:] = 1e-6
    spans = 60 if target > 1.2 or target < 1 else 150
    h, N = simulate(birth, beta, g, w, mv, i0, spans)
    last = h[-1]
    if target <= 1:
        return seed, K, ratio, target, None, None, float(last.max() / h[NA].max())
    ref = np.log(last[0])
    x = np.abs(np.log(np.maximum(h[2 * NA:], 1e-300)) - ref).max(2)
    M = np.array([x[t:t + NA].max(0) for t in range(0, len(x) - NA, 5)])
    return seed, K, ratio, target, float(np.diff(M, axis=0).max()), float(np.abs(np.log(last) - ref).max()), None


def example5():
    """Control.  Pulses once per quarter year; starts 1 % beside the symmetric state, tilted either way."""
    global NA
    keep, NA = NA, 75 * 4
    na, age, one = NA, np.arange(NA) / 4, np.ones(2)
    f = 1.5 / np.expm1(1.5)                                # infected at the start of a step / mean over the step
    beta = np.zeros((2, na, 2, na))
    for k in range(2):
        beta[k, :, k] = 0.23 / 16 / f; beta[k, :, 1 - k] = 4.8 / 16 / f * (age >= 40)
    i0, r0_ = np.zeros((2, 2, na)), np.zeros((2, 2, na))
    for z in range(2):
        for k in range(2):
            J = 0.0753 * (1.01 if z == k else 0.99)
            i0[z, k] = f * J / 6 * np.exp(-J * age) * (age > 0); r0_[z, k] = 1 - np.exp(-J * age) - i0[z, k]
    r0_ = np.maximum(r0_, 0)
    h, _ = simulate(one, beta, np.full((2, na), 1.5), np.zeros((2, na)), np.repeat(np.eye(2)[None], na, 0), i0, 16, r0_)
    NA = keep
    return (h[-1][:, [0, na]] * 4).round(4).tolist()


if __name__ == "__main__":
    jobs = [(s, 2.0, t) for s, t in enumerate([1.05, 1.5, 2, 3, 5, 8, 15, 30] * 5)]
    jobs += [(100 + s, 2.0, t) for s, t in enumerate([0.9, 1.0] * 4)]
    with Pool(4) as pool:
        res = pool.map(random_case, jobs, chunksize=1)
    up = [r for r in res if r[3] > 1]
    print("g <= 2w, R0 > 1:", len(up), "networks x 3 starts")
    print("  largest rise of M:", f"{max(r[4] for r in up):.1e}", "  largest distance between the three ends |ln Q/Q'|:",
          {t: f"{max(r[5] for r in up if r[3] == t):.1e}" for t in sorted({r[3] for r in up})})
    for r in res:
        if r[3] <= 1:
            print(f"g <= 2w, R0 = {r[3]}: force at the end / after one life span = {r[6]:.2e}")
    print("control, example 5 (g = 6, w = 0), start tilted to A / to B: forces per year (A, B) at the end:", example5())
