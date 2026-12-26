"""Floating point only, no proof. Tudor's model with waning immunity (eps > 0), three equal
groups, rho = 3 (life span 1), only group 3 infectious, equal contacts. For which eps is the
endemic equilibrium unstable for some force of infection J and recovery rate g?
"""
import numpy as np


def leading(eps, g, J):
    A, b = np.zeros((6, 6)), np.zeros(6)
    for i in range(3):
        A[i, i], A[i, 3 + i], b[i] = -(J + 3 + eps), -eps, -eps
        A[3 + i, i], A[3 + i, 3 + i] = J, -(g + 3)
        if i:
            A[i, i - 1] = A[3 + i, 2 + i] = 3
    b[0] -= 3
    x = np.linalg.solve(A, b)                       # equilibrium for this J
    lam = J / x[5]
    for i in range(3):
        A[i, 5] -= lam * x[i]
        A[3 + i, 5] += lam * x[i]
    return np.linalg.eigvals(A).real.max()


print("control: eps = 0, g = 100, J = 8:", round(leading(0, 100, 8.0), 6), "(rigorous.py: 0.112124)")
for eps in (0, .01, .02, .03, .04, .05, .1, .2):
    m = max((leading(eps, g, J), g, J) for g in (30, 50, 100, 200, 400, 1000) for J in np.geomspace(.1, 100, 120))
    print(f"eps = {eps:4.2f} (protection {'for ever' if not eps else f'{1 / eps:.0f} life spans'}): "
          f"largest real part {m[0]:+.4f} at g = {m[1]}, J = {m[2]:.2f}")
