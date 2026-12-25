"""Theorem 1 (protection clock starts at infection): random rates with H exp(-w a) non-increasing.
Checks along simulated solutions that V never increases and that J ends at J*.  Floating point."""
import numpy as np

rng = np.random.default_rng(1)
om, m = 8., 100
n, dt = int(om * m), 1 / m
a = (np.arange(n) + .5) * dt
G = lambda x: x - 1 - np.log(x)


def run(case):
    k = np.minimum((a / om * 8).astype(int), 7)
    b = np.exp(rng.normal(size=8) * 1.2)[k]                     # susceptibility: arbitrary
    w, g = np.exp(rng.uniform(-3, 1)), np.exp(rng.uniform(0, 3))
    H = (np.exp(-np.cumsum(rng.exponential(size=8) * .4)))[k] * np.exp(w * a)
    if case == "control":                                       # condition violated
        H = np.where((a > 1) & (a < 2), 30., 1.); b = np.where(a < 1, 30., 1.); w, g = .02, 40.
    Pi, acc = np.empty(n), 0.
    for q in range(n - 1, -1, -1):                              # Pi' = g Pi - H, Pi(om) = 0
        acc = acc * np.exp(-g * dt) + H[q] * (1 - np.exp(-g * dt)) / g
        Pi[q] = acc
    h = H * dt
    J = rng.uniform(.3, 2) if case != "control" else .05

    def adv(s, i, lam):
        s1 = (s * (1 - (lam + w) * dt / 2) + w * dt) / (1 + (lam + w) * dt / 2)
        return s1, (i * (1 - g * dt / 2) + dt * lam * (s + s1) / 2) / (1 + g * dt / 2)
    ss, ii, x, y = np.empty(n), np.empty(n), 1., 0.
    for q in range(n):
        x, y = adv(x, y, J * b[q]); ss[q], ii[q] = x, y
    h = h * J / (h @ ii)
    r0 = (b * Pi).sum() / (b * Pi * ss).sum()
    s, i = np.full(n, .97), np.full(n, .02)
    P = Pold = h @ i
    V, T = [], 200 if case != "control" else 100
    for t in range(int(T * m)):
        s, i = adv(np.r_[1., s[:-1]], np.r_[0., i[:-1]], max(1.5 * P - .5 * Pold, 0) * b)
        Pold, P = P, h @ i
        if t > om * m and t % 5 == 0:
            V.append(dt * np.sum(Pi * (ss * G(s / ss) + ii * G(i / ii))))
    V = np.array(V)
    return r0, w, g, np.max(np.diff(V)) / V[0], V[-1] / V[0], P / J


if __name__ == "__main__":
    print("case, R0, w, g, largest increase of V / V0, final V / V0, final J / J*")
    for c in range(12):
        print(c, *("%.4g" % x for x in run(c)))
    print("control", *("%.4g" % x for x in run("control")))
