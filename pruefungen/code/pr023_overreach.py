"""PR 23, does the argument prove too much? Three relatives of the model with sustained oscillation.

A  k immune stages (rate k*delta each), one city and two coupled cities: Hopf bifurcation found from the linearisation.
B  the model itself (k=1) with W(t) = W0 (1 + a cos(om t)).
For the time after the transient: relative slack of (1)  (gamma g - G W g)/(gamma g)  and of (2)  (G W m - gamma m)/(gamma m),
the one-city inequality D = G<q/x>/<q> - 1 (q = inflow into x) and <third term> of H formed with q in the role of 1-w.
"""
import numpy as np
from scipy.integrate import solve_ivp

def chain(W, g, d, k, T, seed=0, mod=None, amp=False):
    n = len(g); a = k*d
    f = mod or (lambda t: 1.0)
    def rhs(t, u):
        Y = u[:n]; z = u[n:n+n*k].reshape(n, k); y = np.exp(Y); x = 1-y-z.sum(1); Wy = f(t)*(W@y)
        dz = -a[:, None]*z; dz[:, 0] += g*y; dz[:, 1:] += a[:, None]*z[:, :-1]
        q = z[:, -1]
        wq = 1-q/ (g/(g+d)) * k                               # =w of the text for k=1; analogue with same mean value otherwise
        return np.concatenate([x*Wy/y-g, dz.ravel(), np.log(x), Y, y, q, q/x, f(t)*(W@y),
                               wq*(x-wq)/(1-wq), (x-wq)/(1-wq)])
    rng = np.random.default_rng(seed)
    # start near equilibrium, so that a sustained oscillation is not an artefact of the start
    y = np.ones(n)
    for _ in range(100000): F = W@y; y = F/(g+F*(1+g/d))
    y0 = y*np.exp(.05*rng.normal(size=n)); z0 = np.repeat((g*y/a)[:, None], k, 1)
    q = np.concatenate([np.log(y0), z0.ravel(), np.zeros(8*n)])
    s = solve_ivp(rhs, (0, T), q, method='LSODA', rtol=1e-9, atol=1e-11, t_eval=np.linspace(0, T, 40001))
    Y = s.y[:n]; I = s.y[n+n*k:].reshape(8, n, -1); h = 20000
    Tm = s.t[-1]-s.t[h]; A = (I[:, :, -1]-I[:, :, h])/Tm
    G, gg, m = np.exp(A[0]), np.exp(A[1]), A[2]
    yy = np.exp(Y[:, h:])
    third = -(1-G)*(A[6]-G*A[7])
    return dict(ymin=yy.min(1), ymax=yy.max(1), late=np.ptp(yy[:, -5000:], 1)/np.ptp(yy[:, :5000], 1),
                slack1=1-G*(W@gg)/(g*gg), slack2=G*(W@m)/(g*m)-1, onecity=G*A[4]/A[3]-1, third=third, slack2_true=G*A[5]/(g*m)-1)

def hopf(R0, k, g=1.0):
    """largest real part of the linearisation, maximised over the immune duration; one city"""
    best = (-9, 0)
    for d in np.geomspace(.003, 30, 160):
        a = k*d; y = (1-1/R0)/(1+g/d); x = 1/R0; f = R0*g*y
        J = np.zeros((k+1, k+1)); J[0, 0] = -f; J[0, 1:] = -f        # u' = x W u - g u - f(u+sum z)
        J[1, 0] = g; J[1, 1] -= a
        for j in range(2, k+1): J[j, j-1] = a; J[j, j] = -a
        m = np.linalg.eigvals(J).real.max()
        best = max(best, (m, d))
    return best
def show(name, r):
    print(name)
    for key, v in r.items(): print(f"    {key:12s}", np.array2string(np.asarray(v), precision=4, suppress_small=False))
if __name__ == '__main__':
    print("Hopf scan, one city, gamma=1, over R0 in [1.02,50] and delta in [0.003,30]: largest real part")
    for k in (1, 2, 3, 4, 5, 6, 10):
        h = max((*hopf(R, k), R) for R in np.geomspace(1.02, 50, 60))
        print(f"  k={k:2d}: {h[0]:+.5f} at delta={h[1]:.3g}, R0={h[2]:.3g}")
    one = np.ones(1)
    show("A1  one city, W=1.6, gamma=1, delta=0.03, k=10", chain(np.array([[1.6]]), one, .03*one, 10, 6000))
    show("A1' same, k=1 (must settle)", chain(np.array([[1.6]]), one, .03*one, 1, 6000))
    W = np.array([[1.3, .4], [.2, 1.6]])
    show("A2  two cities, k=10", chain(W, np.array([1., 1.1]), np.array([.03, .035]), 10, 6000))
    show("B   one city, k=1, W(t)=3(1+0.3 cos t/2): slack2 uses mean W, slack2_true uses <W y>",
         chain(np.array([[3.]]), one, one*.1, 1, 3000, mod=lambda t: 1+.3*np.cos(t/2)))
