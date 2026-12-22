"""One city, three stages, beta=152, gamma=133: many starts, own fixed-step RK4 in logarithms of all shares."""
import numpy as np


def run(beta, gamma, d, starts, t_end, h):
    m = len(d)
    d = np.asarray(d, float)
    ys = (1 - gamma / beta) / (1 + gamma * np.sum(1 / d))

    def rhs(q):                                        # columns ln y, z1..zm
        y, z = np.exp(q[:, 0]), q[:, 1:]
        flow = z * d
        return np.column_stack([beta * (1 - y - z.sum(1)) - gamma, gamma * y - flow[:, 0], flow[:, :-1] - flow[:, 1:]])
    q = starts.copy()
    steps = int(round(t_end / h))
    windows = [(0.25, 0.35), (0.6, 0.7), (0.9, 1.0)]
    lo, hi = np.full((3, len(q)), np.inf), np.full((3, len(q)), -np.inf)
    for k in range(steps):
        a = rhs(q); b = rhs(q + h / 2 * a); c = rhs(q + h / 2 * b); e = rhs(q + h * c)
        q = q + h / 6 * (a + 2 * b + 2 * c + e)
        for w, (u, v) in enumerate(windows):
            if u * steps <= k < v * steps:
                lo[w] = np.minimum(lo[w], q[:, 0]); hi[w] = np.maximum(hi[w], q[:, 0])
    for w, (u, v) in enumerate(windows):
        print(f"  t in [{u*t_end:.0f}, {v*t_end:.0f}]: min y/y* over starts {np.exp(lo[w].min())/ys:.3f}..{np.exp(lo[w].max())/ys:.3f}, "
              f"max y/y* {np.exp(hi[w].min())/ys:.3f}..{np.exp(hi[w].max())/ys:.3f}")


rng = np.random.default_rng(3)
a = np.exp(rng.normal(0, 1.5, (24, 5))); a /= a.sum(1, keepdims=True)
start = np.column_stack([np.log(a[:, 1]), a[:, 2:]])
start[0] = [np.log(0.01), 0, 0, 0]
start[1] = [np.log(1.2 / 3200), 133 / 3200, 133 / 3200, 133 / 3200]
start[2] = [np.log(1.02 / 3200), 133 / 3200, 133 / 3200, 133 / 3200]
for h in (0.01, 0.005):
    print(f"three stages, 24 starts, step {h}")
    run(152., 133., [1, 1, 1], start, 1500 if h == 0.01 else 750, h)
print("two stages with the same mean immune time, 24 starts")
run(152., 133., [2 / 3, 2 / 3], start[:, :3], 600, 0.01)
