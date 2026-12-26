"""Third reader's checks for step 1D (example D: infectivity 2 during eta ~ Exp(1), immune exactly 10 more, R0 = 2).
1. Exactly two unstable roots: argument principle with a derivative bound, plus an exact look at the imaginary axis.
2. Formulas (4), (5) for the value of a person, tested against finite differences of the nonlinear model."""
import numpy as np
a = 1/11                                       # F* = (R0-1)/(1+10)
q = lambda z: z + a + a*(1-np.exp(-10*z))/z    # = (1+z)(z+F*)chi, no zero for |z| >= 1, Re z >= 0
L = 1 + 50*a                                   # |q'| <= 1 + a*int_0^10 t dt for Re z >= 0
N = 20001; y = np.linspace(-1, 1, N); x = np.linspace(0, 1, N); y0 = np.where(y == 0, 1e-12, y)
p = np.concatenate([x-1j, 1+1j*y, x[::-1]+1j, 1j*y0[::-1]]); v = q(p); h = 2/(N-1)
print("1. min|q| on the boundary %.4f, L*h %.5f (must be smaller)" % (abs(v).min(), L*h))
print("   zeros in [0,1] x [-1,1]: %.6f" % (np.angle(np.roll(v, -1)/v).sum()/(2*np.pi)))
Y = np.sqrt(2*a-a*a); print("   imaginary axis needs y^2 = 21/121 and sin(10y) = -y: sin(10y) = %.4f, -y = %.4f" % (np.sin(10*Y), -Y))

def run(F0, S0, h):
    """Renewal equations F = F0 + 2 int e^(-s) n(t-s), S = S0 - int P(zeta>s) n(t-s), n = S F, trapezoidal."""
    N = len(F0); t = h*np.arange(N); l = 2*np.exp(-t); s = np.where(t < 10, 1., np.exp(-np.clip(t-10, 0, None)))
    n = np.zeros(N); F = F0.copy(); S = S0.copy(); n[0] = F[0]*S[0]; lr, sr = l[::-1], s[::-1]
    for k in range(1, N):
        w = n[:k].copy(); w[0] *= .5; f = F0[k]+h*(lr[N-1-k:N-1]@w); g = S0[k]-h*(sr[N-1-k:N-1]@w); u = n[k-1]
        for _ in range(25): u = (f+h/2*l[0]*u)*(g-h/2*s[0]*u)
        n[k] = u; F[k] = f+h/2*l[0]*u; S[k] = g-h/2*s[0]*u
    return F, S, n
h = .01; T = 30; t = h*np.arange(int(T/h)+1); tr = lambda y: h*(y.sum()-.5*(y[0]+y[-1]))
step = lambda c: np.where(t < c-h/4, 1., np.where(t < c+h/4, .5, 0.))
I0 = .4; F0 = 2*I0*np.exp(-t)*(1+t)/1.; S0 = 1-I0*np.where(t < 10, 1., np.exp(-np.clip(t-10, 0, None))*(1+np.clip(t-10, 0, None)))
F, S, n = run(F0, S0, h)
phi = np.exp(-(t-18)**2/8)                     # test quantity J = int phi n
def cum(y): c = np.concatenate([[0], np.cumsum((y[1:]+y[:-1])/2)*h]); return c
# u(t) = value of a newly infected person, U = phi + u; solved backwards by iteration, nothing counts after T
u = np.zeros_like(t); K = int(10/h); M = len(t); e = np.exp(-t)
def back(U):
    A, B = F*U, 2*S*U                          # E over w ~ Exp(1): int_t^(t+w) B = int e^-s B(t+s), int_t^(t+10+w) A = int P(zeta>s) A(t+s)
    sv = np.where(t < 10, 1., np.exp(-np.clip(t-10, 0, None))); out = np.zeros(M)
    for k in range(M):
        m = M-k; f1 = e[:m]*B[k:]-sv[:m]*A[k:]; out[k] = h*(f1.sum()-.5*(f1[0]+f1[-1]))
    return out
for _ in range(80):
    new = back(phi+u); d = abs(new-u).max(); u = new
    if d < 1e-11: break
U = phi+u; CA, CB = cum(F*U), cum(2*S*U)
print("2. iteration rest %.1e. Value of a person with remaining duration w, compared with a susceptible one:" % d)
eps = 1e-5
for w in (0., .5, 2., 5., 9.):
    k = int(round(w/h)); pred = CB[k]-CA[min(k+K, M-1)]
    J = [tr(phi*run(F0+s*2*eps*(step(w) if w else 0*t), S0-s*eps*step(10+w), h)[2]) for s in (1, -1)]
    print("   w = %.1f: formula %.5f   finite difference %.5f" % (w, pred, (J[0]-J[1])/(2*eps)))
