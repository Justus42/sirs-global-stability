"""Exact comparison of Tudor's model with two papers.

1. Kuniya 2018 (Mathematics 6(9), 147), system (X, Y, L, Lambda), is Tudor's model
   with n = 2 where only group 2 is infectious. Both sides are polynomials of degree
   at most 2 in the state; equality is tested exactly at random rational points.
2. Zhou, Wang, Xiao, Li 2019, condition (16) for k = n, fails at our equilibria.
   (In general: with births only into group 1 it reads -S_n * force >= 0.)
   Their model has no vaccination; Tudor's fits with d_k = mu_k + theta_k and
   recovery rate gamma_k - theta_k > 0.
3. Floating point only: scan of n = 2, only group 2 infectious.

Usage: python3 compare_literature.py
"""
import random
from fractions import Fraction as F

import numpy as np

from rigorous import example, positive_example
from tudor_model import Tudor

random.seed(1)
for _ in range(60):
    k, g, b, X, Y, L, A = [F(random.randint(1, 999), 100) for _ in range(7)]
    m = Tudor([F(1)] * 2, [k, F(0)], [F(0), k], [g, g], [[0, b / k ** 2]] * 2)
    dX, dY = 1 - (k + A) * X, X * A - (k + g) * Y
    dL, dA = b * X - (k + A) * L, b * Y + L * A - (k + g) * A
    assert m.rhs([k * X, k ** 2 * L / b, k * Y, k ** 2 * A / b]) == \
        [k * dX, k ** 2 * dL / b, k * dY, k ** 2 * dA / b]
print("Kuniya 2018 equals Tudor with n = 2, only group 2 infectious: exact at 60 random points")

for name, (m, x) in (("example 1", example()), ("example 2", positive_example())):
    v = (m.mu[2] + m.theta[2]) * m.N[2] * x[2] - m.rho[1] * m.N[1] * x[1]
    assert v < 0
    print(f"Zhou et al. (16), k = n, {name}: left side {float(v):.4f} < 0, condition violated")

worst = max(
    (np.linalg.eigvals(np.array(Tudor([1.0] * 2, [1.0, 0.0], [0.0, 1.0], [g] * 2,
                                      [[0, (1 + g) / (q ** 2 + q / (1 + g))]] * 2)
                                .jacobian([q, q * q, (1 - q) / (1 + g),
                                           ((1 / q - 1) * q * q + (1 - q) / (1 + g)) / (1 + g)]), float)).real.max(), q, g)
    for q in np.linspace(0.02, 0.98, 97) for g in np.logspace(-2, 4, 61))
print("n = 2 scan (floating point): largest real part %.2e at S_1 = %.2f, gamma = %.3g" % worst)
