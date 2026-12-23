"""The wave of the limit model (eps = 0) as a fixed point of a map in 401 real unknowns. Floating point only.
Unknowns: X_j = ln v_j, Y_j = ln p_j (j = 0..199, one pair of cities each) and the period lam.
    X_j' = m (exp(-X_j) - exp(-X_{j-1} - Y_{j-1})),   Y_j' = c (exp(-Y_j) - exp(X_j))
Fixed point: the flow for the time lam/n equals the rotation j -> j-1.  Norm: max(|X|, |Y|/wy, |lam|).
usage: ring_map.py SOL.npz   (results/sol_200.npz of ../gegenbeispiel); writes wave.npz"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

n, m, c, wy = 200, 39.9, .5694, .05
i, pred = np.arange(n), (np.arange(n)-1) % n


def field(q):
    X, Y = q[:n], q[n:]
    return np.r_[m*(np.exp(-X)-np.exp(-(X+Y)[pred])), c*(np.exp(-Y)-np.exp(X))]


def jacobian(q):
    X, Y = q[:n], q[n:]
    g = m*np.exp(-(X+Y)[pred])
    J = np.zeros((2*n, 2*n))
    J[i, i] = -m*np.exp(-X)
    J[i, pred] += g
    J[i, n+pred] += g
    J[n+i, n+i] = -c*np.exp(-Y)
    J[n+i, i] = -c*np.exp(X)
    return J


def flow(q, lam):
    """end point, derivative with respect to the start, dense solution"""
    def rhs(t, y):
        return np.r_[field(y[:2*n]), (jacobian(y[:2*n])@y[2*n:].reshape(2*n, 2*n)).ravel()]
    s = solve_ivp(rhs, (0, lam/n), np.r_[q, np.eye(2*n).ravel()], method='DOP853', rtol=1e-11, atol=1e-13, dense_output=True)
    return s.y[:2*n, -1], s.y[2*n:, -1].reshape(2*n, 2*n), s.sol


if __name__ == '__main__':
    d = np.load(sys.argv[1])
    lam = float(d['lam'])
    k = np.arange(-(len(d['a'])//2), len(d['a'])//2+1)
    ev = lambda f: (np.exp(-2j*np.pi*np.outer(i/n, k))@f).real      # pair j is j/n periods late
    q = -np.log(np.r_[ev(d['a']), ev(d['P'])])
    end, V, sol = flow(q, lam)
    R = np.eye(2*n)[np.r_[pred, n+pred]]
    print('residual of the fixed point equation  %.1e' % np.abs(end-R@q).max())
    mult = np.linalg.eigvals(R.T@V)
    mult = mult[np.argsort(-np.abs(mult))][:4]
    print('growth per period (Floquet), absolute values:', np.round(np.abs(mult)**n, 4))
    D = np.zeros((2*n+1, 2*n+1))
    D[:2*n, :2*n], D[:2*n, 2*n], D[2*n, :2*n] = V-R, field(end)/n, field(q)/np.abs(field(q)).sum()
    A = np.linalg.inv(D)
    w = np.r_[np.ones(n), np.full(n, wy), 1]
    norm = lambda M, u: (np.abs(M)*u/u[:, None]).sum(1).max()
    print('norm of the inverse                   %.0f' % norm(A, w))
    print('entries of V above 1e-9 per column    %d' % (np.abs(V) > 1e-9).sum(0).max())
    u = w[:-1]
    rng, sampled = np.random.default_rng(0), 0
    for _ in range(8):
        dq = 1e-5*u*rng.choice([-1, 1], 2*n)
        sampled = max(sampled, norm(flow(q+dq, lam)[1]-V, u)/1e-5)
    ts = np.linspace(0, lam/n, 9)
    log_norm = second = big = 0
    for t in ts:
        y = sol(t)
        J, X, Y = jacobian(y[:2*n]), y[:n], y[n:2*n]
        dg = np.diag(J)
        log_norm = max(log_norm, ((np.abs(J)*u/u[:, None]).sum(1)-np.abs(dg)+dg).max())
        g = np.exp(-(X+Y)[pred])
        second = max(second, (m*(np.exp(-X)+g*(1+wy)**2)).max(), (c*(np.exp(-Y)*wy**2+np.exp(X))/wy).max())
        big = max(big, norm(y[2*n:].reshape(2*n, 2*n), u))
    growth = np.exp(log_norm*lam/n)
    print('Gronwall factor over one step         %.1f' % growth)
    print('change of V per unit distance: sampled %.1f, crude bound %.0f' % (sampled, lam/n*second*big**2*growth))
    np.savez('wave.npz', q=q, V=V, D=D, lam=lam)
