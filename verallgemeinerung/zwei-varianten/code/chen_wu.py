"""Checks for literatur/2026-12-25_chen-wu-volltext.md (Chen and Wu 2026, 10.1007/s00285-026-02397-z).

Parts 1 and 2 use exact fractions and system (1.3) of the paper without migration of susceptibles.
Part 3 is floating point only.
"""
from fractions import Fraction as F

import numpy as np


def rhs(state, lam, d, beta, k, m_i, m_j, eps):
    """System (1.3) for symmetric patches; k = d + alpha + gamma, both strains with equal traits."""
    s1, i1, j1, s2, i2, j2 = state
    a = 1 - eps
    return (
        lam - beta * s1 * (i1 + j1) - d * s1,
        beta * s1 * i1 - (k + m_i) * i1 + m_i * a * i2,
        beta * s1 * j1 - (k + m_j) * j1 + m_j * a * j2,
        lam - beta * s2 * (i2 + j2) - d * s2,
        beta * s2 * i2 - (k + m_i) * i2 + m_i * a * i1,
        beta * s2 * j2 - (k + m_j) * j2 + m_j * a * j1,
    )


def continuum(name, m_i, m_j, eps):
    lam, d, beta, k = F(2), F(1), F(3), F(2)
    s = (k + m_i * eps) / beta
    total = (lam - d * s) / (beta * s)
    print(f"{name}: S = {s}, I + J = {total}, R0 = {beta * lam / d / (k + m_i * eps)}")
    for share in (F(1), F(3, 4), F(1, 2), F(1, 10)):
        i, j = share * total, (1 - share) * total
        assert rhs((s, i, j, s, i, j), lam, d, beta, k, m_i, m_j, eps) == (0,) * 6
        print(f"  equilibrium with I = {i}, J = {j} in each patch")


def example_d(births):
    """Eigenvalues with largest real part at the coexistence equilibrium of example D."""
    w = np.array([[3, 1, 1], [0, 2, 4], [3, 0, 1.0]])
    m = np.array([[2, 6, 0], [0, 5, 2], [1, 0, 0.0]])
    x, delta, one = np.array([1 / 6, 1 / 6, 1 / 3]), 0.01, np.eye(3)
    scale = 1 / 1200 if births else 1 / 1212
    u, v = scale * np.array([4, 6, 6.0]), scale * np.array([6, 4, 2.0])
    refill = delta * (1 - x) if births else delta * (1 - x - u - v)
    force = w @ u + m @ v
    residual = np.concatenate([refill - x * force, x * (w @ u) - u, x * (m @ v) - v])
    assert abs(residual).max() < 1e-14
    back = 0 * one if births else delta * one
    xw, xm = np.diag(x) @ w, np.diag(x) @ m
    jac = np.block([
        [-delta * one - np.diag(force), -xw - back, -xm - back],
        [np.diag(w @ u), xw - one, 0 * one],
        [np.diag(m @ v), 0 * one, xm - one],
    ])
    return sorted(np.linalg.eigvals(jac), key=lambda z: -z.real)[:2]


if __name__ == "__main__":
    continuum("1. Theorem 4, identical strains", F(1), F(1), F(1, 10))
    continuum("2. Theorem 1 case (2), equal traits, no travel loss, m^J = 2 m^I", F(1), F(2), F(0))
    print("3. Example D, waning immunity:           ", example_d(False))
    print("   Example D, births, lifelong immunity: ", example_d(True))
