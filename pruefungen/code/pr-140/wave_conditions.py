"""Own computation of the wave of the limit model and of all numbers in (Z1) to (Z6). Not rigorous.

Own method: Taylor series in time (order 24, 64 steps, 80-bit floats for the wave), Newton for the ring map.
The starting guess is wave_start.npy; only it is taken from the pull request. The piecewise Taylor
polynomials are the curves Xbar and Vbar; their defects are evaluated between the nodes."""
import numpy as np, sys
n = 200; m, c = np.longdouble(399)/2000, np.longdouble(2847)/10**6
ld = np.longdouble; ORD, H = 24, 64; pr = (np.arange(n) - 1) % n
w = np.r_[np.ones(n), np.full(n, .05)]; mf, cf = float(m), float(c)
opn = lambda A, wo, wi: float(np.max((np.abs(A)@wi)/wo))          # norm max |x_i|/w_i -> itself
nrm = lambda x: float(np.max(np.abs(x)/w[:, None] if x.ndim > 1 else np.abs(x)/w))

def expser(f):                                                    # coefficients of exp(f)
    E = np.zeros_like(f); E[0] = np.exp(f[0])
    for k in range(1, len(f)): E[k] = sum(j*f[j]*E[k-j] for j in range(1, k+1))/k
    return E
def h(X):
    a, b = X[:n], X[n:]; return np.r_[m*(np.exp(-a) - np.exp(-a[pr] - b[pr])), c*(np.exp(-b) - np.exp(a))]
def series(X, tau):                                               # Taylor coefficients of a, b and three exponentials
    a = np.zeros((ORD+1, n), ld); b = a.copy(); a[0], b[0] = X[:n], X[n:]
    E1, E2, E3, E4 = (np.zeros((ORD+1, n), ld) for _ in range(4))
    E1[0], E2[0], E3[0], E4[0] = np.exp(-a[0]), np.exp(-(a[0]+b[0])), np.exp(-b[0]), np.exp(a[0])
    for k in range(ORD):
        a[k+1] = tau*m*(E1[k] - E2[k][pr])/(k+1); b[k+1] = tau*c*(E3[k] - E4[k])/(k+1)
        for E, f in ((E1, -a), (E2, -a-b), (E3, -b), (E4, a)):
            E[k+1] = sum(j*f[j]*E[k+1-j] for j in range(1, k+2))/(k+1)
    return a, b, E1, E2, E3, E4
def Jv(e1, e2, e3, e4, V):                                        # Dh * V, e = the four exponentials
    A, B = V[:n], V[n:]
    return np.vstack([-mf*e1[:, None]*A + mf*e2[pr][:, None]*(A[pr] + B[pr]), -cf*e3[:, None]*B - cf*e4[:, None]*A]).astype(float)
def Dh(X):
    a, b = X[:n].astype(float), X[n:].astype(float); return Jv(np.exp(-a), np.exp(-a-b), np.exp(-b), np.exp(a), np.eye(2*n))
def period(X, tau, check=0):
    X = X.astype(ld); V = np.eye(2*n); dt = ld(1)/H; st = dict(ez=[9, 0], eP=[9, 0], V=0, lam=-9, Dh=0, h=0, dX=0, dV=0)
    for _ in range(H):
        a, b, *E = series(X, tau); co = np.hstack([a, b]); C = [V]; Ef = [e.astype(float) for e in E]
        for k in range(14):
            C.append(sum(Jv(*(e[j] for e in Ef), C[k-j]) for j in range(k+1))*float(tau)/(k+1))
        for q in range(check + 1 if check else 0):                 # both ends of the step included
            t = dt*q/check
            x = sum(co[k]*t**k for k in range(ORD+1)); dx = sum(k*co[k]*t**(k-1) for k in range(1, ORD+1))
            v = sum(C[k]*float(t)**k for k in range(15)); dv = sum(k*C[k]*float(t)**(k-1) for k in range(1, 15))
            J = Dh(x); T = float(tau)*J; d = np.diag(T).copy(); off = np.abs(T); np.fill_diagonal(off, 0)
            z, P = np.exp(x[:n]), np.exp(x[n:])
            st['ez'] = [min(st['ez'][0], float(z.min())), max(st['ez'][1], float(z.max()))]
            st['eP'] = [min(st['eP'][0], float(P.min())), max(st['eP'][1], float(P.max()))]
            for key, val in (('V', opn(v, w, w)), ('lam', float(np.max(d + (off@w)/w))), ('Dh', opn(J, w, w)), ('h', nrm(h(x))),
                             ('dX', nrm(dx - tau*h(x))), ('dV', opn(dv - T@v, w, w))): st[key] = max(st[key], val)
        X = sum(co[k]*dt**k for k in range(ORD+1)); V = sum(C[k]*float(dt)**k for k in range(15))
    return X, V, st
R = lambda X: np.r_[X[:n][pr], X[n:][pr]]
Rm = np.zeros((2*n, 2*n)); Rm[np.arange(n), pr] = 1; Rm[n + np.arange(n), n + pr] = 1

if __name__ == '__main__':
    q = np.load(sys.argv[1]).astype(ld); X, tau = q[:2*n], ld(q[2*n]) if len(q) > 2*n else ld('1.0000468')
    X0 = X.copy(); l = h(X).astype(float)
    for it in range(6):
        X1, V, _ = period(X, tau); res = X1 - R(X); print('Newton', it, 'tau', float(tau), 'closing error', nrm(res))
        if nrm(res) < 1e-15: break
        M = np.block([[V - Rm, h(X1).astype(float)[:, None]], [l[None], np.zeros((1, 1))]])
        d = np.linalg.solve(M, np.r_[res, l@(X - X0)].astype(float)); X = X - d[:-1]; tau = tau - ld(d[-1])
    X1, V, st = period(X, tau, 16)
    print('largest values at', 16*H + 1, 'times, both ends included:', {k: v if isinstance(v, list) else float(f'{v:.6g}') for k, v in st.items()})
    ww = np.r_[w, 1]; hX = h(X1).astype(float); g0 = h(X).astype(float); i = int(np.argmin(X[:n]))
    print('Z6 spread of ln zeta(0):', float(np.ptp(X[:n])))
    for name, l in (('h(X(0))', g0), ('100 h', 100*g0), ('h/|h|^2', g0/(g0@g0)), ('0.01 h', .01*g0), ('unit vector at the front', np.eye(2*n)[int(np.argmax(np.abs(g0[:n])))]),
                    ('unit vector at a_199'  , np.eye(2*n)[199]), ('unit vector at the smallest zeta', np.eye(2*n)[i]), ('1000 * unit vector at the front', 1000*np.eye(2*n)[int(np.argmax(np.abs(g0[:n])))]), ('all ones on a', np.r_[np.ones(n), np.zeros(n)])):
        M = np.block([[V - Rm, hX[:, None]], [l[None], np.zeros((1, 1))]]); A = np.linalg.inv(M)
        print(f'  l = {name}: |A| = {opn(A, ww, ww):.1f}, |1 - AM| = {opn(np.eye(2*n+1) - np.round(A, 6)@M, ww, ww):.1e} (A rounded to 6 decimals)')
    np.savez('/tmp/wave140.npz', X=X.astype(float), tau=float(tau), V=V, h1=hX)
