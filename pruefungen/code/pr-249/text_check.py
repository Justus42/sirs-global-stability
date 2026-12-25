"""Checks the formulas as they are PRINTED in BEWEIS.md (not the Lean code), with 40 digits.
Section 3: U and F1, F2. Section 4: U, U', K, Q. Box: S', B' and that solutions enter and stay."""
import random
import sys
import numpy as np
from mpmath import mp, mpf, log
from scipy.integrate import solve_ivp
mp.dps = 40
rng = random.Random(249)
r = lambda a=-2, b=1: mpf(10) ** rng.uniform(a, b)
G = lambda q, q0: q - q0 - q0 * log(q / q0)

def equilibrium(g, e, c, d):
    """Any X in (0,1) is allowed: the inflow at equilibrium is then f* = g Y / X."""
    X = mpf(rng.uniform(.02, .98)); T = 1 / (c + e) + c / ((c + e) * d)
    Y = (1 - X) / (1 + g * T); Z1 = g * Y / (c + e); return X, Y, Z1, c * Z1 / d

def state():
    p = [r(-3, 0) for _ in range(4)]; s = sum(p); return [q / s for q in p]

def early():
    worst = 0; control = 0; n = signs = 0
    while n < 2000:
        g, c, d = r(), r(), r(); e = d * (1 + (r() if rng.random() < .9 else 0))
        X, Y, Z1, Z2 = equilibrium(g, e, c, d); x, y, z1, z2 = state(); f = r()
        def U(x, y, z1, z2, factor=1):
            B = (c + d) / c * (z2 - Z2); P = x + y - Y; R = X - B
            return -X / (x + y) * (Y * log(y / Y) + P * log(x / P)) + G(P, X) + factor * e / (c + d) * G(R, X)
        S = z1 + z2 - Z1 - Z2; B = (c + d) / c * (z2 - Z2); P = X - S; R = X - B
        assert abs(P - (x + y - Y)) < mpf(10) ** -35
        if P <= 0 or R <= 0: continue
        n += 1; rho = e * z1 + d * z2
        v = (rho - x * f, x * f - g * y, g * y - (c + e) * z1, c * z1 - d * z2)
        h = min(x, y, z1, z2, P, R) * mpf(10) ** -12 / (1 + max(map(abs, v)))
        at = lambda t, k=1: U(x + t * v[0], y + t * v[1], z1 + t * v[2], z2 + t * v[3], k)
        num = (at(h) - at(-h)) / (2 * h)
        wrong = (at(h, mpf(1.01)) - at(-h, mpf(1.01))) / (2 * h)
        K = (y - Y) / ((x + y) * x) - Y / (x + y) ** 2 * log(y * P / (Y * x))
        gg = (e - d) * c / (c + d)
        Q = S / P * (e * S - gg * B) - e * (B / R) * (S - B)
        br = (y - Y) / P - (y - Y) / x + y * K
        text = X * f * (1 - Y / y) + g * (Y - y) - X * rho * K + X * g * br - Q
        worst = max(worst, abs(num - text) / (1 + abs(text)))
        control += abs(wrong - text) / (1 + abs(text)) > 1e-10
        assert K >= 0 and br <= 0 and Q > 0 and U(x, y, z1, z2) > 0
        Q2 = (e * X * (S - B) ** 2 / (P * R) + (e - gg) * S * B / P if S * B >= 0 else
              e * (S ** 2 / P + B ** 2 / R) + (gg / P + e / R) * abs(S * B))
        assert abs(Q - Q2) < mpf(10) ** -25 * (1 + Q); signs += S * B < 0
        assert abs(v[2] + v[3] - (g * (y - Y) - e * S + gg * B)) < mpf(10) ** -30
        assert v[2] + v[3] <= g * X - (g + e) * S + gg * B + mpf(10) ** -30
        assert abs((c + d) / c * v[3] - (c + d) * (S - B)) < mpf(10) ** -28 * (1 + abs(S - B) * (c + d))
    print(f"section 4: {n} states ({signs} with SB < 0), largest relative deviation of U' {float(worst):.1e}")
    print(f"control, weight of G(R) wrong by 1 %: noticed in {control} of {n} states")

def late():
    worst = 0
    for _ in range(2000):
        g, c, d = r(), r(), r(); e = d * mpf(rng.uniform(0, .999)) if rng.random() < .9 else mpf(0)
        X, Y, Z1, Z2 = equilibrium(g, e, c, d); x, y, z1, z2 = state(); f = r()
        M = Z1 + Z2; w = e * (c + d) / (d * (c + e))
        U = lambda x, y, z1, z2: (M / (Y + M) * G(x, X) + G(y, Y) + (1 - w) * (Y * Z1 / M) * G(z1, Z1)
                                  + Z1 * (d - e) / d * G(z2, Z2))
        v = (e * z1 + d * z2 - x * f, x * f - g * y, g * y - (c + e) * z1, c * z1 - d * z2)
        h = min(x, y, z1, z2) * mpf(10) ** -12 / (1 + max(map(abs, v)))
        at = lambda t: U(x + t * v[0], y + t * v[1], z1 + t * v[2], z2 + t * v[3])
        num = (at(h) - at(-h)) / (2 * h)
        s, u0, u1, u = x / X, y / Y, z1 / Z1, z2 / Z2; L = 1 + (s - 1) * (1 - y / (Y + M))
        F1 = log(L) - (1 - 1 / s) * (z1 + z2) / (Y + M)
        F2 = (log(L) - M / (Y + M) * (1 - 1 / s) * u + Z1 * (1 - 1 / u) * (u - u1)
              + Y * Z1 / M * (1 - 1 / u1) * (u1 - u0))
        assert L > 0 and F1 >= 0 and F2 > 0
        text = X * f * (1 - L / u0) + g * Y * (1 - u0 + log(L)) - g * Y * ((1 - w) * F2 + w * F1)
        worst = max(worst, abs(num - text) / (1 + abs(text)))
    print(f"section 3: 2000 states, largest relative deviation of U' {float(worst):.1e}, F1 >= 0, F2 > 0")

def box():
    """One to four cities, all with e >= d: does every solution enter S <= h, B <= k and stay?"""
    np_rng = np.random.default_rng(249); outside = entered = 0; worst = 0.0
    for _ in range(150):
        n = np_rng.integers(1, 5); q = lambda a=-1, b=1: 10 ** np_rng.uniform(a, b, n)
        g, c, d = q(), q(), q(); e = d * (1 + q())
        W = 10 ** np_rng.uniform(-1, 1, (n, n)); W *= np_rng.uniform(1.2, 6) / max(abs(np.linalg.eigvals(W / g)))
        T = 1 / (c + e) + c / ((c + e) * d); F = W @ np.ones(n)
        for _ in range(20000): F = W @ (F / (g + F * (1 + g * T)))
        Y = F / (g + F * (1 + g * T)); Z1 = g * Y / (c + e); Z2 = c * Z1 / d; X = 1 - Y - Z1 - Z2
        gg = (e - d) * c / (c + d); eta = (e - gg) / (4 * (g + e)); h = X * (1 - 2 * eta); k = X * (1 - eta)
        assert np.all(g * X < (g + e) * h - gg * k)
        def rhs(t, s):
            y, a, b = s.reshape(3, n); return np.concatenate([(1 - y - a - b) * (W @ y) - g * y, g * y - (c + e) * a, c * a - d * b])
        p = np_rng.dirichlet([.3, .1, .3, .6], n)
        s = solve_ivp(rhs, (0, 200 / min(d.min(), g.min(), 1)), np.concatenate([p[:, 1], p[:, 2], p[:, 3]]), method="LSODA", rtol=1e-9, atol=1e-13, max_step=5.)
        y, a, b = s.y.reshape(3, n, -1)
        m = np.maximum((a + b - (Z1 + Z2)[:, None]) / h[:, None], ((c + d) / c)[:, None] * (b - Z2[:, None]) / k[:, None]).max(0)
        outside += m[0] > 1; assert m[-1] <= 1; first = np.argmax(m <= 1); entered += m[0] > 1
        worst = max(worst, m[first:].max())
    print(f"box: 150 networks, {outside} starts outside, all inside at the end, largest value after entering {worst:.6f} (allowed 1)")

{"early": early, "late": late, "box": box}[sys.argv[1]]()
