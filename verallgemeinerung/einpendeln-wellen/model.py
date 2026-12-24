"""Network SIRS with vaccination, linearisation, and a one-city model with two infectious stages (SAIRS).

Network:  x' = de z - nu x - x f,  y' = x f - ga y,  z' = ga y + nu x - de z,  f = W y,  x + y + z = 1  (each city).
"""
import numpy as np
from scipy.integrate import solve_ivp


def equilibrium(W, ga, de, nu):
    """Endemic equilibrium (f, x, y, z), or None if there is none.  Newton from the upper side, see geschwindigkeit/model.py."""
    b, tau, K = 1 + nu / de, 1 / ga + 1 / de, W / ga
    if np.abs(np.linalg.eigvals(K / b)).max() <= 1:
        return None
    f = K @ (1 / tau)
    for _ in range(500):
        g = 1 / (b + tau * f)
        s = np.linalg.solve(np.eye(len(f)) - K * (b * g ** 2), f - K @ (f * g))
        f = f - s
        if np.abs(s / f).max() < 1e-13:
            break
    x = 1 / (b + tau * f)
    return f, x, x * f / ga, (x * f + nu * x) / de


def jacobian(W, ga, de, nu, eq):
    f, x, y, z = eq
    F, N = np.diag(f), np.diag(nu)          # coordinates (y, z), x = 1 - y - z
    return np.block([[x[:, None] * W - np.diag(ga) - F, -F], [np.diag(ga) - N, -np.diag(de) - N]])


def spectrum(W, ga, de, nu):
    eq = equilibrium(W, ga, de, nu)
    return None if eq is None else (eq, np.linalg.eigvals(jacobian(W, ga, de, nu, eq)))


class Sairs:
    """One city, two infectious stages: a -> y at rate al, recovery ka and ga, infectivity bA and bI, vaccination nu.
    Separate vaccine compartment v with its own loss rate dv."""

    def __init__(s, R0, al, ka, ga, de, nu=0., dv=None, share_a=.5):
        s.al, s.ka, s.ga, s.de, s.nu, s.dv = al, ka, ga, de, nu, de if dv is None else dv
        r, p = al + ka, al / (al + ka)
        s.bA, s.bI = share_a * R0 * r, (1 - share_a) * R0 * ga / p
        s.R0 = R0
        s.x = 1 / R0
        # incidence j = x f;  a = j / r, y = al a / ga, z = (ka a + ga y) / de = j / de, v = nu x / dv
        j = (1 - s.x - nu * s.x / s.dv) / (1 / r + al / (r * ga) + 1 / de)
        s.f = j / s.x
        s.eq = np.array([j / r, al * j / (r * ga), j / de, nu * s.x / s.dv])
        m1 = share_a / r + (1 - share_a) * (1 / r + 1 / ga)
        m2 = share_a * 2 / r ** 2 + (1 - share_a) * (2 / r ** 2 + 2 / ga ** 2 + 2 / (r * ga))
        s.G, s.cv2 = m1, m2 / m1 ** 2 - 1   # mean and squared coefficient of variation of the generation interval

    def rhs(s, t, u):
        la, ly, z, v = u
        a, y = np.exp(la), np.exp(ly)
        x = 1 - a - y - z - v
        return [x * (s.bA + s.bI * y / a) - s.al - s.ka, s.al * a / y - s.ga,
                s.ka * a + s.ga * y - s.de * z, s.nu * x - s.dv * v]

    def eig(s):
        a, y, z, v = s.eq
        F = s.f
        J = np.array([[s.x * s.bA - F - s.al - s.ka, s.x * s.bI - F, -F, -F], [s.al, -s.ga, 0, 0],
                      [s.ka, s.ga, -s.de, 0], [-s.nu, -s.nu, -s.nu, -s.nu - s.dv]])
        return np.linalg.eigvals(J)

    def run(s, T, i0=1e-6, start=None, n=40):
        u = [np.log(i0 / 2), np.log(i0 / 2), 0., 0.] if start is None else start
        dt = s.G / n * 4
        return solve_ivp(s.rhs, (0, T), u, "LSODA", rtol=1e-9, atol=1e-11, t_eval=np.arange(0, T, dt))


def sirs(R0, days, imm, nu=0., imm_v=None):
    """Plain SIRS written as SAIRS with two stages of equal infectivity and recovery rate (exponential infectious period)."""
    ga = 1 / days
    return Sairs(R0, ga, ga, ga, 1 / imm, nu, None if imm_v is None else 1 / imm_v, share_a=.5)
