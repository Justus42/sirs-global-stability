"""One city, simulation: three stages (unstable example) against two stages with the same mean durations."""
import numpy as np
from scipy.integrate import solve_ivp


def run(beta, gamma, d, t_end, y0):
    m = len(d)

    def rhs(t, s):                                      # s = (ln y, z1, ..., zm)
        y, z = np.exp(s[0]), s[1:]
        flow = d * z
        return np.r_[beta * (1 - y - z.sum()) - gamma, np.r_[gamma * y, flow[:-1]] - flow]

    r = solve_ivp(rhs, (0, t_end), np.r_[np.log(y0), np.zeros(m)], method="LSODA", rtol=1e-9, atol=1e-12,
                  max_step=0.05, t_eval=np.linspace(0, t_end, 200001))
    ystar = (1 - gamma / beta) / (1 + gamma * (1 / d).sum())
    for a, b in [(0.1, 0.2), (0.5, 0.6), (0.9, 1.0)]:
        part = r.y[0][(r.t >= a * t_end) & (r.t <= b * t_end)]
        print("    t in [%g, %g]: y/y* between %.4g and %.4g" % (a * t_end, b * t_end, *np.exp([part.min(), part.max()]) / ystar))


if __name__ == "__main__":
    for beta, gamma in [(152.0, 133.0), (1050.0, 1000.0)]:
        for d in (np.ones(3), np.full(2, 2 / 3)):
            print(f"beta={beta:g} gamma={gamma:g} stages={len(d)} rate={d[0]:.4g}, start x=0.99 y=0.01")
            run(beta, gamma, d, 1000.0, 0.01)
