"""Two small questions on pull request 10. Floating point, a hint.

1  W_11 = 0 or W_22 = 0 excludes condition B. Does the function V itself still work there for some weights?
2  Rank one with equal gamma, every rate multiplied by exp(q u), u uniform in [-1, 1]: how often does B0, B hold?
"""
import numpy as np

import r2_coupled_attack as at
import r2_coverage as cov

rng = np.random.default_rng(11)
S = at.draw(rng, 300, "zero")
print("1  W_ii = 0, some weights without a violating grid state:", int(cov.form(S).sum()), "of 300")
S = at.draw(rng, 300, "free")
print("   same draw with all W_ij > 0:", int(cov.form(S).sum()), "of 300")
for dist in ("moderate", "wide", "slow"):
    W, g, d = cov.rates(rng, dist, 1000)
    W[1, 1], g[1] = W[0, 1] * W[1, 0] / W[0, 0], g[0]
    k = np.where((W[0, 0] + W[1, 1]) / g[0] > 1.2)[0][:200]
    out = []
    for q in (0, 1e-4, 1e-3, 1e-2, 1e-1):
        Wq = W[..., k] * np.exp(q * rng.uniform(-1, 1, (2, 2, len(k))))
        gq = g[:, k] * np.exp(q * rng.uniform(-1, 1, (2, len(k))))
        T = at.system(Wq, *cov.equilibrium(Wq, gq, d[:, k]))
        out.append(f"q={q:g}: B0 {at.holds_B0(T)[0].mean():.0%} B {(cov.best_B(T, rng, 60, 30, 3) > 1e-9).mean():.0%}")
    print("2 ", dist, len(k), "systems;", "; ".join(out), flush=True)
