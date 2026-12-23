"""Floating-point test of Lemmas 2 to 4 in BEWEIS.md. The lemmas are for K >= 1e32; the fast system shows the
same behaviour long before that, so K = 1e5 and 1e6 are simulated. Printed: largest value / bound."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.sparse import coo_matrix
n, m, c = 200, .1995, .002847; i = np.arange(n); pr = (i - 1) % n
q = np.load(sys.argv[1]); a0, b0 = q[:n], q[n:]
rng = np.random.default_rng(3); sg = lambda: rng.uniform(-1, 1, n)
def run(K, tau, u, P, f, grid):
    F = K*K/(2*m); y, w, g, k = f
    v = u + w; V = P*v + g; U = V + k; p = (y + u)/V[pr]
    def rhs(s, S):
        p, v, u, P, V, U = S.reshape(6, n); ph = V[pr]
        return tau*np.r_[K*(1-p) - F*(p*ph-1) + (F-1)*(u-1), K*(p*ph-v), K*(v-u),
                         (1-P)/K - (c+1/K)*(P*v-1) + (U-1)/K, K*(P*v-V), K*(V-U)]
    def jac(s, S):
        p, v, u, P, V, U = S.reshape(6, n); ph = V[pr]; r = []
        def a(b, d, x, col=i): r.append((b*n+i, d*n+col, tau*x*np.ones(n)))
        a(0,0,-K-F*ph); a(0,4,-F*p,pr); a(0,2,F-1); a(1,0,K*ph); a(1,4,K*p,pr); a(1,1,-K); a(2,1,K); a(2,2,-K)
        a(3,3,-1/K-(c+1/K)*v); a(3,1,-(c+1/K)*P); a(3,5,1/K); a(4,3,K*v); a(4,1,K*P); a(4,4,-K); a(5,4,K); a(5,5,-K)
        R, C, X = (np.concatenate(t) for t in zip(*r)); return coo_matrix((X, (R, C)), (6*n, 6*n)).tocsc()
    S = solve_ivp(rhs, (0, 1), np.r_[p, v, u, P, V, U], method='Radau', jac=jac, t_eval=grid, rtol=1e-10, atol=1e-14)
    p, v, u, P, V, U = S.y.reshape(6, n, -1); ph = V[pr]
    y, w, g, k = p*ph - u, v - u, V - P*v, U - V
    z = m/K*p + v/2 + (.5 - m/K**2)*u; z_ = z[pr]; P_ = P[pr]
    rz = m*(z/(P_*z_) - p) + m/K*(1 - v); rP = c*P*(z - v) + (1 - P - P*v + U)/K
    return dict(u=u, P=P, y=y, w=w, g=g, k=k, zu=z-u, rz=rz, rP=rP)
val = dict(y=20, w=15, g=50, k=60, zu=13, rz=5000, rP=1)
dif = dict(y=2000, w=1100, g=3700, k=4000, zu=800, rz=8e5, rP=4)
for K in map(float, sys.argv[2:]):
    e, kap = 1/K, K**-.5; grid = np.unique(np.r_[0, np.geomspace(e/100, 1, 60), np.linspace(0, 1, 40)]); Q = kap*(1-grid) + e
    f = [b*e*np.sign(sg()) for b in (20, 15, 50, 60)]                       # worst allowed start
    A = run(K, 1.00005, np.exp(a0), np.exp(b0), f, grid)
    D = 1e-3; fl = [np.clip(x + b*kap*D*sg()*.01, -B*e, B*e) for x, b, B in zip(f, (2000, 1100, 3700, 4000), (20, 15, 50, 60))]
    B = run(K, 1.00005 + D, np.exp(a0 + D*np.sign(sg())), np.exp(b0 + .05*D*np.sign(sg())), fl, grid)
    De = np.maximum(max(np.abs(A[x] - B[x]).max() for x in 'uP'), D)
    print(f'K={K:.0e}  values', {x: round(float(np.abs(A[x]).max()/(b*e)), 3) for x, b in val.items()},
          ' differences', {x: round(float((np.abs(A[x]-B[x])/(b*Q*De)).max()), 4) for x, b in dif.items()}, flush=True)
