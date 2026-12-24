"""Blyuss, Kyrychko 2012 (arXiv 1201.4587), fig. 4: exponential ("weak") kernel, phi = 10, births and deaths mu.
Is the endemic state ever unstable?  Eigenvalues of the equivalent three-dimensional ODE at random parameters."""
import numpy as np
r = np.random.default_rng(1); worst = -9; n = 0; phi = 10
while n < 10000:
    mu, g, a = 10 ** r.uniform(-3, .5), r.uniform(.01, 9.9), 10 ** r.uniform(-3, 2)
    if g + mu >= phi: continue
    S = (g + mu) / phi; I = mu * (1 - S) / (phi * S - g * a / (a + mu)); n += 1
    J = np.array([[-phi * I - mu, -phi * S, a], [phi * I, 0, 0], [0, g, -a - mu]])
    worst = max(worst, np.linalg.eigvals(J).real.max())
print(n, "random cases, largest real part", worst)
