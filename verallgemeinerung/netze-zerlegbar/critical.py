"""A part with R0 exactly 1 upstream: its infection fades only like 1/t, so the inflow is not summable.
Each further part with R0 exactly 1 in the chain makes it slower. With small delta the distance is below the solver error, so delta = 1."""
import numpy as np
from limits import predict, simulate
def chain(R, w):
    n = len(R); W = np.diag(np.array(R, float))
    for i in range(1, n): W[i, i - 1] = w
    return W
for R in ([1, 2], [1, 1], [1, 1, 1], [1, 1, 1.5, .6], [1, .5, 3]):
    n = len(R); W = chain(R, .5); g = np.ones(n); d = np.ones(n); y0 = np.zeros(n); y0[0] = .3
    e = predict(W, g, d, [0])[0]
    print(R, ' distance to the limit at t = 1e3, 1e4, 1e5:', *(f"{abs(simulate(W, g, d, y0, .2 * np.ones(n), T) - e).max():.1e}" for T in (1e3, 1e4, 1e5)))
