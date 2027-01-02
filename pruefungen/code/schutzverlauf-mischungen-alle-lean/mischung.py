"""Floating point only, a hint and not a proof. Random mixtures (lifelong protection and deaths included), R0 up to 60,
infectivity as a window of time, started by a short outbreak. Time unit: about the length of the infectious stage.
Control: protection in 30 equal steps (almost a fixed time), which the theorem does not cover, must keep oscillating."""
import numpy as np
rng = np.random.default_rng(20270101)
h, steps, N, n = 0.02, 200_000, 24, 4

def run(c, m, w, g, R0, a0, a1, stages=1):
    """w, g: cases x types, each type passes `stages` equal steps with total mean 1/g."""
    k = len(c); K = m + c
    n0, n1 = np.rint(a0 / h).astype(int), np.rint(a1 / h).astype(int)
    beta = R0 / (h * (n1 - n0)); L = n1.max() + 2; J = np.zeros((L, k)); idx = np.arange(k)
    y = np.full(k, 0.0); z = np.zeros((k, w.shape[1], stages)); win = np.zeros(k); out = np.zeros((steps, k))
    leave = np.exp(-(stages * g + m[:, None]) * h); frac = np.where(g > 0, stages * g / (stages * g + m[:, None]), 0)
    for t in range(steps):
        S = 1 - y - z.sum((1, 2)); out[t] = S
        win = np.maximum(win + J[(t - n0) % L, idx] - J[(t - n1) % L, idx], 0)
        new = -S * np.expm1(-h * beta * win * h) + (0.01 * h if t * h < 1 else 0)
        J[t % L] = new / h
        gone = y * (1 - np.exp(-K * h)) * c / K
        y = y * np.exp(-K * h) + new
        if stages == 1:
            z[:, :, 0] = z[:, :, 0] * leave + w * gone[:, None]
        else:
            o = z * (1 - leave)[:, :, None]; z = z - o; z[:, :, 0] += w * gone[:, None]; z[:, :, 1:] += (o * frac[:, :, None])[:, :, :-1]
    # equilibrium of the scheme itself: 1 - S = D * x, S * (1 - exp(-R0 * x)) = x, by bisection in x (new infections per step)
    D = 1 / (1 - np.exp(-K * h)) + (w * (c / K)[:, None] / (1 - leave) * (1 if stages == 1 else np.nan)).sum(1)
    lo, hi = np.full(k, 1e-12), 1 / D
    for _ in range(80):
        mid = (lo + hi) / 2; up = -(1 - D * mid) * np.expm1(-R0 * mid) > mid
        lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
    last = out[-steps // 10:]
    return (last.max(0) - last.min(0)) * R0, last.mean(0) * R0, (1 - D * lo) * R0, out.min()

c = np.ones(N); m = rng.choice([0.002, 0.01, 0.05], N)
w = rng.dirichlet(np.ones(n + 1), N)[:, :n]; g = np.exp(rng.uniform(np.log(0.01), np.log(3), (N, n)))
g[:, 0] = 0                                                  # lifelong protection or death
w[::3, 0] *= 0.02                                             # often rare
R0 = np.exp(rng.uniform(np.log(1.5), np.log(60), N)); a0 = rng.uniform(0.1, 3, N); a1 = a0 + rng.uniform(0.2, 1.5, N)
T = 1 / (c + m) + (c[:, None] / (c + m)[:, None] * w / (g + m[:, None])).sum(1)
longest = (1 / (c + m) + 1 / m) / T
amp, mean, eq, low = run(c, m, w, g, R0, a0, a1)
print("case   R0  (longest/mean-1)(R0-1)  swing of R0*S in the last tenth   mean of R0*S   equilibrium of the scheme")
for i in range(N): print(f"{i:3d} {R0[i]:6.2f} {(longest[i] - 1) * (R0[i] - 1):12.1f} {amp[i]:20.2e} {mean[i]:20.4f} {eq[i]:18.4f}")
print(f"all settled: {((amp < 1e-3) & (abs(mean - eq) < 1e-3)).all()}; earlier condition violated in {((longest - 1) * (R0 - 1) > 9).sum()}, R0 > 10 in {(R0 > 10).sum()} cases; smallest S {low:.1e}")
amp, mean, _, _ = run(np.ones(2), np.zeros(2), np.ones((2, 1)), np.full((2, 1), 0.1), np.array([2., 3.]), np.array([.1, .1]), np.array([1.1, 1.1]), 30)
print("control, 30 steps: swings", amp, "-> keeps oscillating:", (amp > 0.1).all())
