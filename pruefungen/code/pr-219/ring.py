"""Reviewer's own program for the ring of pairs (M_j, C_j), written from the model equations in SATZ.md section 2 only.
Floating point, no proof. City M_j is infected by C_{j-1} only, C_j by M_j only, first stage only, nobody vaccinated at birth.
Variables: for M the SIZE S = x+a+y+z and a, y, z; for C x and a (y, z of C do not act back). All relative to equilibrium.
Method: shooting. A solution whose state after T is the state moved by one pair is a zero of (state(T) - moved state(0)).
Newton with a fixed matrix from the reduced slow model (own derivation), the fast variables are iterated."""
import numpy as np, scipy.sparse as sp
from scipy.integrate import solve_ivp

class Ring:
    def __init__(s, M, C, WMC, WCM, n, FM=1., iterate=True):
        s.M, s.C, s.n = M, C, n
        s.rM = M['ka']+M['al']+M['mu']+M['da']; s.roM = M['ga']+M['mu']+M['dy']; s.eM = M['de']+M['mu']+M['eta']; s.rC = C['ka']+C['al']+C['mu']+C['da']
        assert C['nu'] == 0 and C['de'] == 0
        for _ in range(20000*iterate):                                   # equilibrium: x(F) with a = F x/r and the other city
            new = WMC*s.eqC(WCM*s.eqM(FM)[1])[1]
            if abs(new/FM-1) < 1e-15: break
            FM = (FM*new)**.5
        s.FM = FM; s.x, s.a, s.y, s.z = s.eqM(FM); s.S = s.x+s.a+s.y+s.z; s.FC = WCM*s.a; s.xC, s.aC = s.eqC(s.FC)
        s.WMC, s.WCM = WMC, WCM
    def eqM(s, F):
        M = s.M; a = F/s.rM; y = M['al']*a/s.roM; z = (M['nu']+M['ka']*a+M['ga']*y)/s.eM      # per susceptible
        x = M['mu']/(M['mu']*(1+a+y+z)+M['da']*a+M['dy']*y+M['eta']*z); return x, a*x, y*x, z*x  # balance of the size
    def eqC(s, F): x = s.C['mu']/(s.C['mu']+F); return x, F*x/s.rC
    # full model. state: S,a,y,z (n each), P,V (n each)
    def rhs(s, t, u):
        S, a, y, z, P, V = u.reshape(6, -1); M = s.M; X = (s.S*S-s.a*a-s.y*y-s.z*z); ph = np.roll(V, 1)
        return np.concatenate([(M['mu']*(1-s.S*S)-M['da']*s.a*a-M['dy']*s.y*y-M['eta']*s.z*z)/s.S, s.FM*ph*X/s.a-s.rM*a, M['al']*s.a/s.y*a-s.roM*y,
            (M['ka']*s.a*a+M['ga']*s.y*y+M['nu']*X)/s.z-s.eM*z, s.C['mu']/s.xC*(1-s.xC*P)-s.FC*a*P, s.rC*(a*P-V)])
    def jac(s, t, u):
        n = s.n; S, a, y, z, P, V = u.reshape(6, -1); M = s.M; X = (s.S*S-s.a*a-s.y*y-s.z*z); ph = np.roll(V, 1); I = sp.identity(n); D = sp.diags
        Rot = sp.csr_matrix((np.ones(n), (np.arange(n), (np.arange(n)-1) % n)), shape=(n, n)); g = s.FM*ph/s.a; v = M['nu']/s.z
        return sp.bmat([[-M['mu']*I, -M['da']*s.a/s.S*I, -M['dy']*s.y/s.S*I, -M['eta']*s.z/s.S*I, None, None],
            [D(g*s.S), D(-g*s.a-s.rM), D(-g*s.y), D(-g*s.z), None, D(s.FM*X/s.a)@Rot],
            [None, M['al']*s.a/s.y*I, -s.roM*I, None, None, None],
            [v*s.S*I, (M['ka']*s.a/s.z-v*s.a)*I, (M['ga']*s.y/s.z-v*s.y)*I, (-s.eM-v*s.z)*I, None, None],
            [None, D(-s.FC*P), None, None, D(-s.C['mu']-s.FC*a), None], [None, D(s.rC*P), None, None, D(s.rC*a), -s.rC*I]], format='csc')
    def flow(s, u, T, tol, every=None, method='Radau'):
        r = solve_ivp(s.rhs, (0, T), u, method=method, jac=s.jac, rtol=tol, atol=tol*1e-3, t_eval=every); assert r.success, r.message
        return r.y[:, -1] if every is None else r.y
    # reduced slow model: fast variables in balance for given S, P
    def frac(s, f):
        """per susceptible at pressure FM*f; derivative with respect to ln f"""
        M = s.M; a = s.FM*f/s.rM; q = 1+(M['ka']+M['ga']*M['al']/s.roM)/s.eM; ya = M['al']/s.roM; z = M['nu']/s.eM+(q-1)*a; N = 1+a+ya*a+z; dN = a*(1+ya+q-1)
        return a, ya*a, z, N, a, (q-1)*a, dN
    def fast(s, n_, P):
        lf = np.log(P*n_)
        for _ in range(200):
            a, y, z, N, *_r = s.frac(np.exp(lf)); new = np.roll(np.log(P*n_*s.S*a/N/s.a), 1)
            if np.abs(new-lf).max() < 1e-14: break
            lf = new
        return np.exp(new)
    def slow(s, X, jac=False):
        n = s.n; q, P = np.exp(X[:n]), np.exp(X[n:]); f = s.fast(q, P); a, y, z, N, da, dz, dN = s.frac(f); M = s.M; e = q*s.S*a/N/s.a; mC = s.C['mu']
        loss = (M['da']*a+M['dy']*y+M['eta']*z)/N
        h = np.concatenate([M['mu']/(s.S*q)-M['mu']-loss, mC/s.xC/P-mC-s.FC*e])
        if not jac: return h
        be = 1-dN/N                                              # d ln e / d ln f
        R = np.zeros((n, n)); R[np.arange(n), (np.arange(n)-1) % n] = 1; B = np.linalg.solve(np.eye(n)-R*be[None, :], np.hstack([R, R]))   # d ln f / d(ln n, ln P)
        dl = (M['da']*da+M['dy']*y+M['eta']*dz)/N-loss*dN/N; J = np.zeros((2*n, 2*n)); J[:n] = -dl[:, None]*B; J[np.arange(n), np.arange(n)] -= M['mu']/(s.S*q)
        J[n:] = -(s.FC*e*be)[:, None]*B; i = np.arange(n); J[n+i, i] -= s.FC*e; J[n+i, n+i] -= mC/s.xC/P; return h, J
    def slowflow(s, X, T, steps=60, var=True):
        V = np.eye(2*s.n); h = T/steps
        for _ in range(steps):
            if var:
                k1, J1 = s.slow(X, True); k2, J2 = s.slow(X+h/2*k1, True); k3, J3 = s.slow(X+h/2*k2, True); k4, J4 = s.slow(X+h*k3, True)
                K1 = J1@V; K2 = J2@(V+h/2*K1); K3 = J3@(V+h/2*K2); K4 = J4@(V+h*K3); V = V+h/6*(K1+2*K2+2*K3+K4)
            else: k1 = s.slow(X); k2 = s.slow(X+h/2*k1); k3 = s.slow(X+h/2*k2); k4 = s.slow(X+h*k3)
            X = X+h/6*(k1+2*k2+2*k3+k4)
        return X, V
    def matrix(s, X, T, steps=60):
        n = s.n; Y, V = s.slowflow(X, T, steps); i = np.arange(n); R = np.zeros((2*n, 2*n)); R[i, (i-1) % n] = 1; R[n+i, n+(i-1) % n] = 1
        h = s.slow(X); k = int(np.argmax(np.abs(h[:n]))); M = np.zeros((2*n+1, 2*n+1)); M[:-1, :-1] = V-R; M[:-1, -1] = s.slow(Y); M[-1, k] = 1; return M, V, R, Y, k
    def slownewton(s, X, T, it=12, tol=1e-12, say=True):
        X0 = X.copy()
        for i in range(it):
            M, V, R, Y, k = s.matrix(X, T); r = np.r_[Y-R@X, 0.]
            if say: print('  slow model: residual %.1e  T %.9f' % (np.abs(r).max(), T))
            if np.abs(r).max() < tol: break
            d = np.linalg.solve(M, -r); st = min(1, .3/np.abs(d).max()); X = X+st*d[:-1]; T += st*d[-1]
        return X, T, M, V, R, k
    def start(s, X):
        """full state on the slow model's balance"""
        n = s.n; q, P = np.exp(X[:n]), np.exp(X[n:]); f = s.fast(q, P); a, y, z, N, *_ = s.frac(f); x = q*s.S/N
        return np.concatenate([q, x*a/s.a, x*y/s.y, x*z/s.z, P, np.roll(f, -1)])
    def newton(s, u, T, A, k, tol, it=8, goal=1e-9, say=True):
        """zero of (state after T) - (state moved by one pair) for the FULL model; A = inverse of the slow matrix; k fixes the phase"""
        n = s.n; sl = np.r_[0:n, 4*n:5*n]
        for i in range(it):
            end = s.flow(u, T, tol); mv = np.roll(u.reshape(6, n), 1, axis=1).ravel(); r = np.log(end/mv)
            if say: print('  full model: largest relative difference to the moved start %.1e  T %.9f' % (np.abs(r).max(), T))
            if np.abs(r).max() < goal: break
            d = A@np.r_[r[sl], 0.]; new = np.roll(end.reshape(6, n), -1, axis=1).ravel(); new[sl] = u[sl]*np.exp(-d[:-1]); u = new; T -= d[-1]
        return u, T, np.abs(r).max()
