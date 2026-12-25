"""Lifelong immunity in city D (delta = 0) and stability in city K, which D infects. K alone has R0 = 0.5, so without D
the infection-free state of K is stable. With D fully susceptible (R0 = 3) an arbitrarily small spark gives an outbreak."""
import numpy as np
from scipy.integrate import solve_ivp
W = np.array([[3., 0.], [2., .5]]); g = np.ones(2); d = np.array([0., .1])      # cities D, K
def f(t, u): y, x = u[:2], u[2:]; J = x * (W @ y); return np.r_[J - g * y, d * (1 - x - y) - J]
print(f"lower bound for the peak in D from the first integral: {1 - (1 + np.log(3)) / 3:.3f}")
for name, immune in (('D fully susceptible', 0.), ('D 80 percent immune', .8)):
    for eps in (1e-4, 1e-6, 1e-8):
        s = solve_ivp(f, (0, 1000), [eps, 0, 1 - immune - eps, 1], method='LSODA', rtol=1e-10, atol=1e-16, max_step=.5)
        print(f"{name}, start {eps:.0e} in D: largest share infected in D {s.y[0].max():.1e}, in K {s.y[1].max():.1e}; at the end {s.y[:2, -1].max():.0e}")
