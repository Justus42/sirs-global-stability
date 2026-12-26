"""Time courses from starts that assumption 4.1(iii) of the paper allows (everybody is either fully susceptible or infected at
time 0). Floating point illustration only. Position x = time since recovery (negative: still infected), moved by one cell per step."""
import sys
import numpy as np


def run(f, amp, Gam, b, L, I0, start, T, dt):
    """f(w): density of the infected time, amp: infectivity c exp(-kappa age), Gam: susceptibility after recovery,
    start(w): density of the remaining infected time at time 0 for a person infected at age 0..1"""
    x = -L + dt * (np.arange(round((L + b) / dt)) + .5); neg = x < 0; w = -x[neg]
    fw = np.where(neg, f(-x), 0); fw /= fw.sum() * dt; G = np.where(x > 0, Gam(np.maximum(x, 0)), 0.)
    c, kap = amp; r0 = np.where(neg, start(-x), 0); r0 /= r0.sum() * dt
    rho = I0 * r0; psi = c * rho * np.exp(-kap * .5); dec = np.exp(-kap * dt); P = 1 - I0
    out = []
    for n in range(round(T / dt)):
        F = psi[neg].sum() * dt; S = P + (G * rho).sum() * dt; out.append((n * dt, S, F))
        rho1 = np.empty_like(rho); q = rho * np.exp(-G * F * dt); rho1[1:] = q[:-1]; rho1[0] = 0
        psi1 = np.empty_like(psi); psi1[1:] = psi[:-1] * dec; psi1[0] = 0
        new = 1 - P * np.exp(-F * dt) - q.sum() * dt      # everybody infected in this step
        P = P * np.exp(-F * dt) + q[-1] * dt
        rho1 += new * fw; psi1 += c * new * fw; rho, psi = rho1, psi1
    return np.array(out)


def example(name, I0, T, dt=.02):
    e = np.exp
    if name == "A": return fixed(I0, T, .01)
    if name == "D":
        return run(lambda w: e(-w), (2., 0.), lambda x: 0 * x, 10, 20, I0, lambda w: e(-w), T, dt)
    c = 2 / (1 - e(-10) / 2); g = lambda x: (lambda y: y**3 * (10 - 15 * y + 6 * y * y))(np.minimum(x / 8, 1))
    # infection age uniform on [0,1], so the remaining time is eta minus that
    st = lambda w: np.where(w > 10, e(-(w - 10).clip(0)) * (1 - e(-1)), np.where(w > 9, 1 - e(-(w - 9).clip(0)), 0.))
    return run(lambda w: np.where(w > 10, e(-(w - 10).clip(0)), 0), (c, 1.), g, 8, 28, I0, st, T, dt)


def fixed(I0, T, dt):
    k1, k6, n = round(1 / dt), round(6 / dt), round(T / dt)
    B = np.zeros(n + k6); B[k6 - k1:k6] = I0; C = np.concatenate([[0], np.cumsum(B) * dt]); out = []
    for i in range(k6, n + k6):
        b = B[i - 1] if i > k6 else 0.
        for _ in range(3):
            S = 1 - (C[i] - C[i - k6]) - (b - B[i - k6]) * dt / 2; F = 2 * (C[i] - C[i - k1] + (b - B[i - k1]) * dt / 2); b = S * F
        B[i] = b; C[i + 1] = C[i] + b * dt; out.append(((i - k6) * dt, S, F))
    return np.array(out)


EQ = {"A": 1 / 6, "D": 1 / 11, "B": 0.0669966194}
if __name__ == "__main__":
    print("range of the force of infection F over the last 60 time units, equilibrium value for comparison")
    for nm, T in (("A", 400), ("D", 900), ("B", 700)):
        for I0 in (.01, .5):
            for dt in ((.02, .01) if nm != "A" else (.01,)):
                o = example(nm, I0, T, dt); z = o[o[:, 0] > T - 60, 2]
                print("%s  I(0)=%.2f dt=%.2f  F between %.4f and %.4f   F* = %.4f" % (nm, I0, dt, z.min(), z.max(), EQ[nm]), flush=True)
