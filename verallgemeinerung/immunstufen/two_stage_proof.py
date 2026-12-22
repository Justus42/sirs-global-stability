"""Two immunity stages: exact identities and numerical checks of every step of SATZ.md, section 3 (Satz 1).

Usage: python3 two_stage_proof.py [log2 of the sample size, default 21]
"""
import sys

import numpy as np
import sympy as sp


def identities():
    s, v, u, u1, X, Y, z, q, n, t, rho = sp.symbols("s v u u1 X Y zeta q n t rho", positive=True)
    M = 1 - X - Y
    Z1, Z2 = z * M, (1 - z) * M
    th, la = Y / (1 - X), M / (1 - X)
    k = 1 - t
    # derivative of U along the flow, with ds/dt etc. in units of gamma, phi = rho v
    phi = rho * v
    ds, dv = Y / X * (u - s * phi), s * phi - v
    du1, du = Y / Z1 * (v - u1), Y / Z2 * (u1 - u)
    dU = (la * X / Y * (1 - 1 / s) * ds + (1 - 1 / v) * dv
          + Z1**2 / M * (1 - 1 / u1) * du1 + Z1 * Z2 / Y * (1 - 1 / u) * du)
    diss = Z1 * (1 - 1 / u) * (u - u1) + Y * Z1 / M * (1 - 1 / u1) * (u1 - v)
    c = s + th * v * (1 - s)
    # dU - (phi - ln phi) + (v - ln v) = 1 + ln rho - rho c + la(1-1/s)u - diss
    lhs = dU - phi + v
    rhs = 1 - rho * c + la * (1 - 1 / s) * u - diss
    out = {"step 1, dU/dt": sp.simplify(lhs - rhs)}
    # step 2: E/N in the variables t, y, p
    y, p, lam, sig = sp.symbols("y p lambda sigma", positive=True)
    U1, UU, VV = p / lam, y / lam, t / (1 - lam)
    E = z * lam * (1 - 1 / UU) * (UU - U1) + z * (1 - lam) * (1 - 1 / U1) * (U1 - VV)
    out["step 2, E"] = sp.simplify(E - z * (y - 1 - t - 2 * p + p / lam + lam * (p / y + t / p)))
    # step 4: the weighted Cauchy identity
    out["step 4, Cauchy"] = sp.simplify(
        t + p**2 / y - (t + p) ** 2 / (t + y) - t * y / (t + y) * (1 - p / y) ** 2)
    # step 5: the cubic
    cubic = (n + t) * (t**2 * n**2 + k**3 * (1 - n)) - (1 - n) * n**2
    out["step 5, cubic"] = sp.expand(cubic - (n - k) ** 2 * ((1 + t**2) * n + k * t))
    return out


def L(q, t):
    """Integral of 1/(1-q tau) for tau from t to 1."""
    small = np.abs(q) < 1e-7
    qq = np.where(small, 1.0, q)
    return np.where(small, 1 - t + q * (1 - t * t) / 2, (np.log1p(-qq * t) - np.log1p(-qq)) / qq)


def steps(size, rng):
    ln = lambda width: np.exp(rng.normal(0, width, size))
    # step 5: the final two-variable inequality
    t, y, q = rng.random(size), ln(1.5), 1 - ln(1.5)
    five = y + t - 3 + 2 * np.sqrt(t + (1 - t) ** 2 / y) - (q * y + np.log1p(-q) - np.log1p(-q * t))
    # step 4: zeta = 1, q and 1-t-p of equal sign
    t, y, p = ln(1.2), ln(1.2), ln(1.2)
    q = np.where(t + p < 1, rng.random(size), 1 - ln(1.5) - 1)
    q = np.where((t + p >= 1) & (q >= 0), -q, q)
    four = y - 1 - t - 2 * p + 2 * np.sqrt(t + p * p / y) + (1 - (1 - q) * (t + p)) * (L(q, t) - y)
    # step 3: A = 1, value at zeta <= 1 against zeta = 1 (ratio B/(y-p) smallest at p = 1-t)
    t, y = rng.random(size), ln(1.2)
    k = 1 - t
    p = np.where(y > k, k * rng.random(size), k + ln(1.2))
    B = lambda p: y - 1 - t - 2 * p + 2 * np.sqrt(t + p * p / y)
    far = np.abs(y - k) > 1e-3
    three = (B(p) / np.abs(y - p) - B(k) / np.where(far, np.abs(y - k), 1))[far]
    return {"step 3": three, "step 4": four, "step 5": five}


def deficit(eq, state, dissipation=1.0):
    """The function F of SATZ.md; state has columns x, y, z1, z2."""
    X, Y, Z1, Z2 = eq
    th = Y / (1 - X)
    s, v, u1, u = (state / np.array(eq)).T
    M = Z1 + Z2
    return (np.log(1 + (s - 1) * (1 - th * v)) - (1 - th) * (1 - 1 / s) * u
            + dissipation * (Z1 * (1 - 1 / u) * (u - u1) + Y * Z1 / M * (1 - 1 / u1) * (u1 - v)))


def random_simplex(rng, size, spread):
    a = np.exp(rng.normal(0, spread, (size, 4)))
    return a / a.sum(1, keepdims=True)


def whole(rng, equilibria, states, dissipation):
    failures, worst = 0, np.inf
    for _ in range(equilibria):
        eq = random_simplex(rng, 1, 2.0)[0]
        far = random_simplex(rng, states, 2.0)
        near = eq * np.exp(rng.normal(0, 0.3, (states, 4)))
        near /= near.sum(1, keepdims=True)
        q = np.concatenate([far, near])
        val = deficit(eq, q, dissipation)
        size = np.sum((q / eq - 1) ** 2 / (1 + q / eq) ** 2, axis=1)
        rel = (val / size).min()
        worst = min(worst, rel)
        failures += rel < -1e-9
    return failures, worst


if __name__ == "__main__":
    size = 2 ** (int(sys.argv[1]) if len(sys.argv) > 1 else 21)
    rng = np.random.default_rng(20261222)
    for name, value in identities().items():
        print(f"{name}: difference {value}")
        assert value == 0
    for name, value in steps(size, rng).items():
        print(f"{name}: minimum over {len(value)} samples {value.min():.3e}")
    print("whole inequality F >= 0: failures %d of 1000 equilibria, smallest F/size %.3e" % whole(rng, 1000, 5000, 1.0))
    print("control, stage weights divided by 4: failures %d of 200 equilibria, smallest F/size %.3e"
          % whole(rng, 200, 5000, 0.25))
