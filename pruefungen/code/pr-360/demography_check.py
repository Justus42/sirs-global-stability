"""Reviewer's check for pull request 360, section 4: births and deaths as a shorter protection time.

1. exact/numeric: psi_mu = psi(z+mu)/(1+mu psi(z+mu)); signs of its derivatives (Bernstein property).
2. floating point: two coupled cities with different death rates, cohort bookkeeping with births,
   deaths and loss of protection (no use of P_mu), started with S(0) = 0 in city 1, population
   sizes off 1, and no infectiousness at time 0 (latency).  Compared with S = 1 - P_mu*J + decaying terms.
"""
import mpmath as mp
import numpy as np
from scipy.stats import gamma

mp.mp.dps = 40


def psi_from(lap):                       # lap(z) = E exp(-z zeta)
    return lambda z: (1 - lap(z)) / (z * lap(z))


laws = {
    "SIRS 1, 1/10": lambda z: 1 / ((1 + z) * (1 + 10 * z)),
    "Gamma 1.5": lambda z: (1 + z) ** mp.mpf(-1.5),
    "Gamma 2": lambda z: (1 + z) ** mp.mpf(-2),
    "SEIRS 3, 1, 1/10": lambda z: 1 / ((1 + z / 3) * (1 + z) * (1 + 10 * z)),
}


def worst(f):
    """Smallest (-1)^(n-1) f^(n), n = 1..12, relative, over some z > 0; >= 0 for a Bernstein function."""
    w = mp.inf
    for z in (mp.mpf(1) / 100, mp.mpf(1) / 3, 1, 4, 20):
        c = mp.taylor(f, z, 12)
        for n in range(1, 13):
            w = min(w, mp.sign(c[n]) * (-1) ** (n - 1) if abs(c[n]) > mp.mpf(10) ** -25 else 0)
    return int(w)


print("1. law, mu: psi formula error, then: signs of a Bernstein function? (1 or 0 yes, -1 no)")
for name, lap in laws.items():
    psi = psi_from(lap)
    P = lambda z: (1 - lap(z)) / z
    out = "   %-18s mu = 0: %2d" % (name, worst(psi))
    for mu in (mp.mpf("0.02"), mp.mpf("0.3"), mp.mpf("0.5")):
        killed = lambda z: P(z + mu) / (1 - z * P(z + mu))
        form = lambda z: psi(z + mu) / (1 + mu * psi(z + mu))
        err = max(abs(killed(z) - form(z)) for z in (mp.mpf(".1"), 1, 7))
        out += "   mu = %s: err %s, %2d" % (mp.nstr(mu, 2), mp.nstr(err, 1), worst(form))
    print(out)
e1, e2, e3 = 4.1, 3.4, 0.3
print("   SEIRS 3, 1, 1/10: (C) for min(zeta, Exp(mu)) iff mu >= 4 e3/(e1^2-4 e2) = %.4f" % (4 * e3 / (e1 ** 2 - 4 * e2)))

print("2. two cities, zeta Gamma(1.5), mean 6 and 15, mu = 0.05 and 0.02, latency")
dt, Tend = 0.01, 400
n = int(Tend / dt)
A = int(150 / dt)
age = (np.arange(A) + .5) * dt
mu = np.array([.05, .02])
sf = [gamma.sf(np.arange(A + 1) * dt, 1.5, scale=m / 1.5) for m in (6, 15)]
stay = [np.where(s[:-1] > 1e-290, s[1:] / np.maximum(s[:-1], 1e-290), 0) for s in sf]
surv = np.exp(-mu * dt)
# infectiousness of someone alive and infected a ago, bounded by const*P(zeta>a), zero before age 1
win = ((age > 1) & (age < 3)).astype(float)
raw = [win * np.exp(-mu[j] * age) * sf[j][:-1] for j in (0, 1)]
W = np.array([[1.4, .1], [.3, 2.2]])
lam = [[W[i, j] * raw[j] / (raw[j].sum() * dt) for j in (0, 1)] for i in (0, 1)]
R = W
R0 = max(abs(np.linalg.eigvals(R)))
kern = [[W[i, j] / (raw[j].sum() * dt) * win for j in (0, 1)] for i in (0, 1)]
C = np.zeros((2, A))                    # mass alive and protected by infection age
C[0, 0] = 1.2                           # everybody in city 1 just infected, population 1.2
N0 = np.array([1.2, 0.7])
S = np.array([0.0, 0.7])
start = C.copy()
J = np.zeros((2, n))
hist = np.zeros((2, n))
for t in range(n):
    hist[:, t] = S
    F = np.array([sum(kern[i][j][:400] @ C[j, :400] for j in (0, 1)) for i in (0, 1)])
    new = S * (1 - np.exp(-F * dt))
    J[:, t] = new / dt
    for j in (0, 1):
        lost = C[j] * (1 - stay[j]) * surv[j]
        nxt = C[j] * stay[j] * surv[j]
        C[j, 1:] = nxt[:-1]
        C[j, 0] = new[j]
        S[j] = (S[j] - new[j]) * surv[j] + (1 - surv[j]) + lost.sum()
for j in (0, 1):
    Pm = np.exp(-mu[j] * np.arange(A + 1) * dt) * sf[j]
    err = 0
    for t in range(100, n, 997):
        m = min(t, A)
        conv = dt * (J[j, t - m:t][::-1] @ Pm[:m])
        first = 1.2 * Pm[t] if j == 0 and t <= A else 0
        err = max(err, abs(hist[j, t] - (1 - conv - first + (N0[j] - 1) * np.exp(-mu[j] * t * dt))))
    print("   city %d: largest |S - (1 - P_mu*J - start terms)| %.1e" % (j + 1, err))
# equilibrium from J_i = S_i (R J)_i, S_i = 1 - T_i J_i
Tm = [np.trapezoid(np.exp(-mu[j] * np.arange(A + 1) * dt) * sf[j], dx=dt) for j in (0, 1)]
x = np.array([.05, .05])
for _ in range(20000):
    x = .5 * x + .5 * (R @ x) / (1 + np.array(Tm) * (R @ x))
print("   R0 = %.3f, S(end) =" % R0, np.round(hist[:, -1], 4), " predicted equilibrium", np.round(1 - np.array(Tm) * x, 4))
print("   spread of S over the last 60 time units", np.ptp(hist[:, -6000:], axis=1))
