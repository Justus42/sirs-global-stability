"""Floating-point searches (hints). All recovery rates 1, all waning rates 1/T, both variants alike.
Two cities: reduced 6x6 matrix in relative coordinates; differential evolution for oscillatory instability of coexistence
equilibria that are stable without immunity. Positive control: example C must be found unstable."""
import numpy as np
from scipy.optimize import differential_evolution
def J6(a, b, al, be, d):
    K = len(a); J = np.zeros((K, 6, 6))
    for o, c in ((0, al), (2, be)):
        J[:, o, o] -= c[:, 0]; J[:, o, o+1] += c[:, 0]; J[:, o+1, o+1] -= c[:, 1]; J[:, o+1, o] += c[:, 1]
    for i in (0, 1):
        for o in (0, 2): J[:, o+i, i] -= a[:, i]; J[:, o+i, 2+i] -= b[:, i]; J[:, o+i, 4+i] -= 1
        J[:, 4+i, i] += a[:, i]; J[:, 4+i, 2+i] += b[:, i]; J[:, 4+i, 4+i] -= d
    return J
def score(z, T):  # log10(1/x-1) for 2 cities, log10(U/V) for 2 cities, log10(share of infections imported) for 2 cities x 2 variants
    z = np.atleast_2d(z); s = 10**z[:, :2]/(1+T); th = 1/(1+10**-z[:, 2:4]); a, b, al, be = th*s, (1-th)*s, 10**z[:, 4:6], 10**z[:, 6:8]
    e = np.linalg.eigvals(J6(a, b, al, be, 1/T)); c = np.where(abs(e.imag) > 1e-7*abs(e), e.real/abs(e), -1).max(1)
    stable_without = (a[:, 0]*b[:, 1]-a[:, 1]*b[:, 0])*(al[:, 1]*be[:, 0]-al[:, 0]*be[:, 1]) > 0
    return np.where(stable_without, c, -1)
if __name__ == '__main__':
    x = np.array([1/3, 2/3]); U = np.array([1/6, 1/18]); V = np.array([1/2, 5/18])
    al = [x[0]*.018*U[1]/U[0], x[1]*.01*U[0]/U[1]]; be = [x[0]*5.4*V[1]/V[0], x[1]*.002*V[0]/V[1]]
    print('control C', score(np.log10(np.r_[1/x-1, U/V, al, be]), 1000.))
    for T in (50, 100, 200, 300, 500, 1000):
        r = differential_evolution(lambda z: -score(z.T, float(T)), [(-3, 2)]*2+[(-4, 4)]*2+[(-6, 0)]*4, vectorized=True, updating='deferred', popsize=60, maxiter=400, tol=1e-13, seed=1, polish=False)
        print('T', T, 'best Re/|lambda|', round(-r.fun, 4), r.x.round(2))
