"""Example in SATZ.md, section 2: A (R0 = 2) and C (R0 = 1.5) both infect B (R0 = 0.5), nothing goes back."""
import numpy as np
from limits import predict, simulate
W = np.array([[2, 0, 0], [.5, .5, .5], [0, 0, 1.5]]); g = np.ones(3); d = np.full(3, .1)      # order A, B, C
for B in ([1], [0], [2], [0, 2], [0, 1, 2]):
    y0 = np.zeros(3); y0[B] = .01; e = predict(W, g, d, B)[0]; u = simulate(W, g, d, y0, np.zeros(3), 3e3)
    print('infected at the start:', ''.join('ABC'[b] for b in B).ljust(4), 'limit of y in percent (A, B, C):', np.round(100 * e[:3], 2), ' simulation differs by', f'{abs(u - e).max():.0e}')
