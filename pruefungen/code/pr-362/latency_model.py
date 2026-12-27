"""Independent checks for corollary 3 (births and deaths). Floating point.

1. Model (5.1) of Nakata et al. 2014 (S. 237), typed in from the paper, eta = 0, B = 1: discrete delay in
   infectivity only. Rates outside the paper's Theorems 4.3 and 4.6. Compared with s = 1 - Pmu*j.
   Start with F(0) = 0 (everyone infected just now) and with S(0) = 0.
2. SEIRS with mortality: sign of the inverse transform on both sides of e1^2 - 4 e2 = 4 e3/mu.
"""
import numpy as np


def run(gam, dl, R0, tau, E0, R_0, dt=0.0005, end=40.0):
    lag, n = round(tau / dt), round(end / dt)
    c = 1 + gam
    beta = R0 * c * np.exp(c * tau)
    keep = np.exp(-c * tau)
    # E0: infected at time 0 (infection age 0), R_0: recovered at time 0
    S, E, I, R = 1 - E0 - R_0, E0, 0.0, R_0
    s, j = np.empty(n + 1), np.empty(n + 1)
    for t in range(n + 1):
        if t == lag:                                   # the initial cohort becomes infectious
            E, I = E - E0 * keep, I + E0 * keep
        s[t], j[t] = S, beta * S * I
        out = j[t - lag] * keep if t >= lag else 0.0
        S, E, I, R = (S + dt * (1 - S - j[t] + dl * R), E + dt * (j[t] - out - c * E),
                      I + dt * (out - c * I), R + dt * (gam * (I + E) - (1 + dl) * R))
    a = dt * np.arange(n + 1)
    P = np.exp(-a) * (gam * np.exp(-dl * a) - dl * np.exp(-gam * a)) / (gam - dl)
    start = E0 * P + R_0 * np.exp(-(1 + dl) * a)
    gap = max(abs(s[t] - (1 - start[t] - dt * j[:t + 1][::-1] @ P[:t + 1])) for t in range(0, n, n // 40))
    return s, gap


print("1. model (5.1), eta = 0")
print("   gamma delta  R0   tau  start             delta_hat  S at end  1/R0    gap to s = 1 - Pmu*j")
for gam, dl, R0, tau in ((20, 1, 5, 0.1), (20, 2, 3, 0.3), (50, 5, 8, 0.05), (5, 1, 4, 1.0)):
    hat = 1 / (R0 / (1 + 1 / gam) - 1)
    assert dl > hat and dl <= gam - 1                  # neither Theorem 4.3 nor 4.6 applies
    for name, E0, R_0 in (("F(0)=0", 0.1, 0.0), ("F(0)=0, S(0)=0", 0.1, 0.9)):
        s, gap = run(gam, dl, R0, tau, E0, R_0)
        print(f"   {gam:5} {dl:5} {R0:3} {tau:5}  {name:16s}  {hat:8.3f}  {s[-1]:8.4f}  {1/R0:.4f}  {gap:.1e}")

print("2. SEIRS 3, 1, 1/10: smallest value of the inverse transform of 1/(y^2+e1 y+e2+e3/mu), scaled")
e1, e2, e3 = 4.1, 3.4, 0.3
print(f"   threshold mu = {4 * e3 / (e1**2 - 4 * e2):.4f}")
t = np.linspace(0, 400, 400001)
for mu in (0.02, 0.3, 0.37, 0.38, 0.5):
    d = np.sqrt(complex(e1**2 - 4 * (e2 + e3 / mu)))
    g = (np.sinh(d * t / 2) / (d / 2)).real if d.real and d.real * 400 < 1400 else (np.sin(d.imag * t / 2) / (d.imag / 2))
    print(f"   mu = {mu}: {'negative somewhere' if g.min() < -1e-12 else 'never negative'}")
