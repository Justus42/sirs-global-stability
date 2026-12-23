"""Jacobian at the equilibrium with infection; loss of immunity in K stages (K = 1: the model)."""
import numpy as np


def jac(p, K):
    bA, bI, al, dA, dI, gam, nu, mu = p
    r, g, c = al + dA + mu, dI + mu, K * gam
    f = bA + bI * al / g
    S = r / f
    # immune stage j of K in terms of the inflow w = dA A + dI I + nu S
    q = np.array([(c / (c + mu)) ** j / (c + mu) for j in range(K)])
    # S + A (1 + al/g) + w sum(q) = 1
    A = (1 - S * (1 + nu * q.sum())) / (1 + al / g + (dA + dI * al / g) * q.sum())
    if A <= 0:
        return None
    I = al / g * A
    l = bA * A + bI * I
    n = 3 + K
    J = np.zeros((n, n))
    J[0, 0], J[0, 1], J[0, 2], J[0, n - 1] = -l - mu - nu, -bA * S, -bI * S, c
    J[1, 0], J[1, 1], J[1, 2] = l, bA * S - r, bI * S
    J[2, 1], J[2, 2] = al, -g
    J[3, 0], J[3, 1], J[3, 2] = nu, dA, dI
    for j in range(K):
        J[3 + j, 3 + j] -= c + mu
        if j:
            J[3 + j, 2 + j] += c
    return J
