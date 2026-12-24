"""Random test of the inequalities K >= 0 and Phi >= 0 in SATZ.md, sections 5 and 6, with controls.  Usage: kernel.py SEED"""
import sys
import numpy as np

np.seterr(all="ignore")
rng = np.random.default_rng(int(sys.argv[1]))


def kernel(be, q, s, M, change=None):
    chi = np.where(q >= 1, q**-0.5, 1 - 0.5 * np.log(q))
    if change == "chi = 1/sqrt(zeta) everywhere":
        chi = q**-0.5
    d, qq = 1 + be, np.maximum(1, be)
    if change == "1/q replaced by 1":
        qq = np.ones_like(be)
    B = s - M + be * q
    parts = [np.log(s), q / s, -q, (1 - chi**2) / qq * B, (d / M - 1) * B / qq, -(d / M - 1) * (q - 1)]
    if change == "without W":
        parts = parts[:4]
    if change == "without sigma":
        parts = parts[:3] + parts[4:]
    return sum(parts), sum(np.abs(p) for p in parts)


def phi(be, q, s, M, change=None):
    d, qq = 1 + be, np.maximum(1, be)
    if change == "Phi, 1/q replaced by 1":
        qq = np.ones_like(be)
    T = np.where(be <= 1, 2 * s - (1 - be) * q - M, (1 + 1 / be) * s - M / be)
    if change == "Phi, T of beta <= 1 everywhere":
        T = 2 * s - (1 - be) * q - M
    parts = [q / s, -q, s, -1, (1 - 1 / q) * s / qq, -(1 - 1 / q) * M / qq, (1 - 1 / q) * be * q / qq, d / M * T, -T]
    return sum(parts), sum(np.abs(p) for p in parts)


for change in (None, "chi = 1/sqrt(zeta) everywhere", "1/q replaced by 1", "without W", "without sigma", "M < s allowed",
               "Phi", "Phi, 1/q replaced by 1", "Phi, T of beta <= 1 everywhere", "Phi, M < s allowed"):
    tested = bad = 0
    worst = 1.0
    for _ in range(12 if change in (None, "Phi") else 2):
        n = 1000000
        be = np.exp(rng.uniform(-8, 8, n))
        q = np.exp(np.where(rng.random(n) < 0.5, rng.uniform(-14, 10, n), rng.normal(0, 0.5, n)))
        s = np.exp(rng.choice([0.03, 0.5, 3, 10], n) * rng.normal(size=n))
        M = s * (1 + np.exp(rng.uniform(-10, 10, n)) * (rng.random(n) < 0.85))
        near = (1 + be) * np.exp(0.3 * rng.normal(size=n))
        M = np.where(rng.random(n) < 0.4, near if change and "M < s" in change else np.maximum(s, near), M)
        f, scale = (phi if change and change.startswith("Phi") else kernel)(be, q, s, M, change)
        tested += n
        bad += (f < -1e-11 * scale).sum()
        worst = min(worst, (f / scale).min())
    print(f"{change or 'as in SATZ.md':32s} states {tested}  violations {bad}  min F/scale {worst:.1e}", flush=True)
