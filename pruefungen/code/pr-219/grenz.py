"""Section 7c of SATZ.md, checked numerically with explicit rates of the family used there: 200 pairs, m = 399/2000, c = 2847/10^6,
rates from b and K exactly as in the text. First the slow model for b = 1e-6 .. 2e-5, then the full model for finite K. usage: grenz.py wave_start.npy
Also: the contraction constant of Newton's map for the limit model from the bounds that Lean proves (exact fractions)."""
import sys, numpy as np
from fractions import Fraction as Q
from ring import Ring
# bounds of the structure `Certificate` and of `linearise`, `taylor` in Lean; radius rho of the ball, tube t
rho = Q(5, 10**8); t = 5*rho; e13 = Q(1, 10**13)
b1 = rho*(Q(54, 10)*t+12*t*t)*2+Q(1001, 1000)*12*t*t+Q(1, 10**5)*rho+rho*Q(54, 10)*e13+e13
print('exact: tube', float(5*b1+Q(41, 10)*rho), '<', float(t), 5*b1+Q(41, 10)*rho < t, '; ball into itself:', float(rho/5+3600*(5*b1+e13)), '<', float(rho), rho/5+3600*(5*b1+e13) < rho)
d = 5; b2 = rho*(Q(54, 10)*d+12*t*d)+Q(1001, 1000)*12*t*d+Q(54, 10)*t+12*t*t+Q(1, 10**5)+Q(54, 10)*e13
print('exact: distance factor', float(5*b2+Q(41, 10)), '< 5', 5*b2+Q(41, 10) < 5, '; contraction factor', float(Q(1, 5)+3600*5*b2), '< 1', Q(1, 5)+3600*5*b2 < 1)
m, c, n = .1995, .002847, 200
def net(b, K):
    L, n1, D0 = 1/b, 1/b**2, 1/b**3; th = (n1+L)/(D0+n1+(D0+1)*L); eta = (m-b)/th
    M = dict(mu=b, nu=n1*K, ka=K, al=1., ga=K, de=D0*K, da=0., dy=0., eta=eta); C = dict(mu=b, nu=0., ka=K, al=1., ga=K, de=0., da=0., dy=0., eta=0.)
    g = Ring(M, C, 1., 1., n, iterate=False); xM, aM, *_ = g.eqM(L*K); xC, aC = g.eqC(c); return Ring(M, C, L*K/aC, c/aM, n, FM=L*K)
if __name__ == '__main__':
    w = np.load(sys.argv[1]); X = w[:2*n].copy(); T = 1.0000468
    for b in (1e-6, 1e-5, 1.5e-5, 2e-5):
        R = net(b, 1e6); X, T, Mat, V, Rot, k = R.slownewton(X, T, say=False); A = np.linalg.inv(Mat); r = np.abs(R.slowflow(X, T, var=False)[0]-Rot@X).max()
        print('b = %g: slow wave, residual %.0e, T %.6f, size of M %.4f .. %.4f, norm of the inverse %.0f, R0 %.3g' % (b, r, T, np.exp(X[:n].min()), np.exp(X[:n].max()), np.abs(A).sum(1).max(), np.sqrt(R.eqM(0)[0]*R.eqC(0)[0]*R.WMC*R.WCM/(R.rM*R.rC))), flush=True)
        if b in (1e-5, 2e-5):
            for K in (1e4, 1e6):
                R = net(b, K); u, T2, res = R.newton(R.start(X), T, A, k, 1e-8, it=8, goal=1e-8, say=False)
                print('   full model, K = %g: residual %.0e, T %.6f, infected in M %.4f .. %.4f, x: %s' % (K, res, T2, u[n:2*n].min(), u[n:2*n].max(), bool((R.S*u[:n]-R.a*u[n:2*n]-R.y*u[2*n:3*n]-R.z*u[3*n:4*n] > 0).all())), flush=True)
