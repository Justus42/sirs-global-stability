"""Checks for the review of PR 287.  Exact where marked, otherwise floating point (no proof)."""
from fractions import Fraction as F
import numpy as np

# 1. exact: d/dJ [4u(1-u)e] = 4e(-401u + 402u^2), minimum over u at u = 401/804
m = 4 * (-F(401)**2 / (4 * 402))
print(f"terms with e: smallest value of 4(-401u+402u^2) is {float(m):.4f} >= -404 (exact): {m >= -404}")

# 2. exact: the 2x2 system for U = cN - Z in the lemma, at random rational points
rng = np.random.default_rng(287)
r = lambda: F(int(rng.integers(1, 200)), int(rng.integers(1, 50)))
ok = True
for _ in range(2000):
    c, lam, w, g, N, Z, s, i = (r() for _ in range(8))
    U = c * N - Z
    dN, dZ = -(lam + w) * N - w * Z + lam * s + w * i, lam * N - g * Z
    B = c * g - c * (1 + c) * w - (1 + c) * lam
    ok &= c * dN - dZ == B / c * (U + Z) + (c * w - g) * U + c * (lam * s + w * i) and dZ == lam / c * (U + Z) - g * Z
print("system for U and Z agrees at 2000 rational points (exact):", ok)

# 3. mosquitoes: disturbed start with other numbers of mosquitoes and humans
n = 20
N_ = 70 * n
age = (np.arange(N_) + .5) / n
b = np.where(age < 20, .05, 0) + np.where((age > 21) & (age < 22), 400., 0) + np.where((age > 24) & (age < 44), .05, 0)
g = 8. * (((age > 20) & (age < 21)) | ((age > 23) & (age < 24)))
w = 8. * ((age > 22) & (age < 23))
H = np.where((age > 22) & (age < 23), 1 / 40, 0) + np.where(age > 44, 4 / 26, 0)
eg, ew = np.exp(-g / n), np.exp(-w / n)
M = 1000.


def step(X, J):
    s, i, r_ = X
    a, c, d = s * -np.expm1(-b * J[:, None] / n), i * (1 - eg), r_ * (1 - ew)
    Y = np.array([s - a + d, i + a - c, r_ + c - d])
    Z = np.zeros_like(Y)
    Z[:, :, 1:] = Y[:, :, :-1]
    Z[0, :, 0] = 1
    return Z


def equilibrium(J):
    for _ in range(60):                         # J = psi(V(J)) in the discrete model
        X = np.zeros((3, 1, N_)); X[0] = 1
        for _ in range(N_ + 1):
            X = step(X, np.array([J]))
        v = float(X[1, 0] @ H / n)
        new = v / (1 + v / M)
        if abs(new - J) < 1e-13:
            break
        J = new
    return J, X


m = 24
for nm, J0, q, room in (("low", .0288, .46, .0088), ("high", 3.81, .41, .81)):
    Js, X = equilibrium(J0)
    for mu in (20., .1):
        tgt = rng.dirichlet([.2] * 3, size=(m, 14))[:, (age // 5).astype(int)].transpose(2, 0, 1)
        tgt = tgt * rng.uniform(.5, 1.5, size=(1, m, 14))[:, :, (age // 5).astype(int)]     # other numbers of humans
        D = tgt - X
        dist = abs(D).sum(0)
        rho = np.max([(dist[:, :N_ - k] * H[k:]).sum(1) / n for k in range(0, N_, 5)], axis=0)
        size = .9 * room * (1 - q)
        f = (.5 * size / rho)[:, None]
        Y = X + f * D
        rho1 = f[:, 0] * rho
        dN = rng.choice([-1, 1], m) * .4 * size / 4.1 * M
        phi = (4.025 + rho1) * abs(dN) / M
        J = Js + rng.uniform(-1, 1, m) * .5 * room
        bound = np.maximum(abs(J - Js), (rho1 + phi) / (1 - q))
        worst = abs(J - Js)
        for k in range(400 * n):
            V = Y[1] @ H / n
            nn = 1 + dN / M * np.exp(-mu * k / n)
            # J' = mu (V (nn - J/M) - J), V and nn frozen in the step
            lim, rate = V * nn / (1 + V / M), mu * (1 + V / M)
            Y = step(Y, J)
            J = lim + (J - lim) * np.exp(-rate / n)
            worst = np.maximum(worst, abs(J - Js))
        print(f"Theorem 4, {nm}, mu_v = {mu:g}: max |J-J*|/bound = {(worst/bound).max():.3f}, bound <= {bound.max():.4f} < {room}, |J-J*| after 400 years {abs(J-Js).max():.1e}")
