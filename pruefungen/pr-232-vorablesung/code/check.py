"""Reviewer's program (written without using the author's scripts). Exact rational arithmetic throughout.
1. the equations of lean/SIRS/FatalNetwork/Statement.lean, coded literally, for the ring of 2n cities;
   equilibrium, R0, and the change of coordinates of BEWEIS.md (2.1)-(2.5), (5.1), (5.2) by the chain rule;
2. every numerical inequality of sections 3, 4, 5, 7 from the ranges alone;
3. attack: extreme and random points of the boxes, true field, sign at the walls.  Controls must fail."""
import sys, random
from fractions import Fraction as F
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
m, c = F(399, 2000), F(2847, 10**6)
bad = []
def ok(name, cond, note=''):
    if not cond: bad.append(name)
    print(('ok   ' if cond else 'FAIL ') + name, note)

class Net:
    def __init__(s, n, K, nu=None):
        s.n, s.K = n, K; N = 2*n                       # city j < n: M_j, city n + j: C_j
        one = [F(1)]*N
        s.mu = [1/K]*N; s.ka = [K - 1/K]*N; s.ga = [K - 1/K]*N; s.al = one
        s.nu = [K**4 if nu is None else nu]*n + [F(0)]*n; s.dZ = [m*K**2]*n + [F(0)]*n
        s.de = [(K-1)*(K**4 + K**2 - 1) - m*K**2 - 1/K]*n + [F(0)]*n
        s.w = [K**3*(1 + c*K)/c]*n + [c*K*(1 + m*K)/(K-1)]*n
        s.src = [n + (j-1) % n for j in range(n)] + list(range(n))   # the only city that infects i
    def field(s, x, a, y, z):
        N = 2*s.n; J = [x[i]*s.w[i]*(a[s.src[i]] + y[s.src[i]]) for i in range(N)]
        return ([s.mu[i] - s.mu[i]*x[i] + s.de[i]*z[i] - s.nu[i]*x[i] - J[i] for i in range(N)],
                [J[i] - (s.al[i] + s.ka[i] + s.mu[i])*a[i] for i in range(N)],
                [s.al[i]*a[i] - (s.ga[i] + s.mu[i])*y[i] for i in range(N)],
                [s.ka[i]*a[i] + s.ga[i]*y[i] + s.nu[i]*x[i] - (s.de[i] + s.mu[i] + s.dZ[i])*z[i] for i in range(N)])
    def eq(s):
        K, n = s.K, s.n; S = 1/(1 + m*K)
        bM, bC = S*(1 - 1/K), c/(1 + c*K)/K
        x = [S*(K-1)/K**2]*n + [1/(1 + c*K)]*n; b = [bM]*n + [bC]*n
        z = [S/K**2]*n + [(K - 1/K)*bC*K]*n
        return x, [K*q/(K+1) for q in b], [q/(K+1) for q in b], z

def coords(net, st):
    """(v,P,Y,G,Z,zeta) and their time derivatives by the chain rule from the true field."""
    n, K = net.n, net.K; xs, as_, ys, zs = net.eq(); x, a, y, z = st; dx, da, dy, dz = net.field(*st)
    R = range(n); bs = [as_[i] + ys[i] for i in range(2*n)]
    v = [(a[j]+y[j])/bs[j] for j in R]; dv = [(da[j]+dy[j])/bs[j] for j in R]
    p = [x[j]/xs[j] for j in R]; dp = [dx[j]/xs[j] for j in R]
    u = [z[j]/zs[j] for j in R]; du = [dz[j]/zs[j] for j in R]
    P = [x[n+j]/xs[n+j] for j in R]; dP = [dx[n+j]/xs[n+j] for j in R]
    V = [(a[n+j]+y[n+j])/bs[n+j] for j in R]; dV = [(da[n+j]+dy[n+j])/bs[n+j] for j in R]
    q = [p[j] + (u[j]-p[j])/K for j in R]; dq = [dp[j] + (du[j]-dp[j])/K for j in R]
    Ss = 1/(1+m*K)
    o = dict(v=v, P=P, u=u, p=p, q=q, V=V,
             Y=[K*(V[j-1]*q[j]-v[j]) for j in R], G=[K*(V[j]-P[j]*v[j]) for j in R], Z=[K*(u[j]-q[j]) for j in R],
             ze=[(x[j]+a[j]+y[j]+z[j])/Ss for j in R])
    d = dict(v=dv, P=dP, Y=[K*(dV[j-1]*q[j]+V[j-1]*dq[j]-dv[j]) for j in R],
             G=[K*(dV[j]-dP[j]*v[j]-P[j]*dv[j]) for j in R], Z=[K*(du[j]-dq[j]) for j in R],
             ze=[(dx[j]+da[j]+dy[j]+dz[j])/Ss for j in R])
    return o, d

def state(net, v, P, Y, G, Z, lam=None):
    """BEWEIS.md section 2: the state from the coordinates; a : y split by lam."""
    n, K = net.n, net.K; xs, as_, ys, zs = net.eq(); R = range(n)
    V = [P[j]*v[j] + G[j]/K for j in R]; q = [(v[j]+Y[j]/K)/V[j-1] for j in R]
    u = [q[j]+Z[j]/K for j in R]; p = [q[j]-Z[j]/(K*(K-1)) for j in R]
    lam = lam or [F(1)]*(2*n); bs = [as_[i]+ys[i] for i in range(2*n)]
    b = [v[j]*bs[j] for j in R] + [V[j]*bs[n+j] for j in R]
    return ([p[j]*xs[j] for j in R]+[P[j]*xs[n+j] for j in R], [lam[i]*b[i] for i in range(2*n)],
            [(1-lam[i])*b[i] for i in range(2*n)], [u[j]*zs[j] for j in R]+[F(0)]*n)

def formulas(net, o, noGq=False):
    """right-hand sides claimed in (2.1)-(2.5); G, Y, Z divided by K"""
    n, K = net.n, net.K; out = {k: [] for k in ('v', 'P', 'Y', 'G', 'Z', 'ze')}
    for j in range(n):
        v, P, Y, G, Z, u, p, q, ze = (o[k][j] for k in ('v', 'P', 'Y', 'G', 'Z', 'u', 'p', 'q', 'ze'))
        phi, Gm = o['V'][j-1], o['G'][j-1]
        W = Y - phi*Z/(K-1); f = c*(1-P*v)+(1-P)/K; H = m*(1-u)+(1-ze)/K-(1-1/K)*W
        out['v'].append(W); out['P'].append(f); out['ze'].append(m*(1-u)+(1-ze)/K)
        out['Y'].append(K*phi*H-W-(0 if noGq else Gm*q)); out['G'].append(-G-v*f-P*W)
        out['Z'].append(-(K**4+K**2-1)*Z+(K**2-1)*(K-1)*(v-p)-K*H)
    return out

print('# 1 model')
K = F(10**32); S = F(10**16)
net = Net(200, K)
ok('rates nonnegative, first kind strictly', min(net.de[0], net.nu[0], net.dZ[0], net.ka[0], net.mu[0], net.w[0], net.w[200]) > 0)
ok('equilibrium of all 1600 equations is exact, all entries positive', all(t == 0 for part in net.field(*net.eq()) for t in part)
   and all(t > 0 for part in net.eq() for t in part))
e = net.de[0]+net.mu[0]+net.dZ[0]; x0 = net.mu[0]*e/(net.mu[0]*e+net.nu[0]*(net.mu[0]+net.dZ[0]))
g = 1/(1+K) + 1/((1+K)*K)                              # WA/(..) + WI*alpha/(..) per unit rate
R2 = x0*net.w[0]*g*net.w[200]*g
ok('R0^2 = product around one pair > 1', R2 > 1, f'R0 = {float(R2)**.5:.6g}')
ok('disease-free value x0 solves x\' = z\' = 0', (lambda z0: 1/K-(1/K+net.nu[0])*x0+net.de[0]*z0)(net.nu[0]*x0/e) == 0)
rnd = lambda lo, hi: lo + (hi-lo)*F(random.randrange(10**9+1), 10**9)
def check(net, t, noGq=False):
    n = net.n
    st = state(net, [rnd(F(75,1000),F(16,10)) for _ in range(n)], [rnd(F(9,10),F(11,10)) for _ in range(n)],
               *[[rnd(-F(b), F(b)) for _ in range(n)] for b in (5, 6, 1)], [rnd(F(0), F(1)) for _ in range(2*n)])
    o, d = coords(net, st); fo = formulas(net, o, noGq); k = net.K
    r = all(d[a][j] == fo[a][j]*(k if a in 'YGZ' else 1) for a in ('v', 'P', 'Y', 'G', 'Z', 'ze') for j in range(n))
    for j in range(n):                                 # section 5
        E = o['q'][j]-o['v'][j]; Em = o['q'][j-1]-o['v'][j-1]; D0 = o['P'][j-1]*o['ze'][j-1]
        N = o['Y'][j]-E+o['q'][j]*(o['P'][j-1]*Em-o['G'][j-1]); ze = o['ze'][j]; P = o['P'][j]
        r &= ze == o['v'][j]+E/k and o['q'][j]*D0 == ze+N/k
        r &= d['ze'][j] == m*(1-ze/D0)+(-m*(N/D0+o['Z'][j])+1-ze)/k and d['P'][j] == c*(1-P*ze)+(c*P*E+1-P)/k
    return r
ok('(2.1)-(2.5), (5.1), (5.2) from the true field, n = 200, K = 10^32, arbitrary split a : y', check(net, 1))
ok('the same for 40 random K and n = 5', all(check(Net(5, F(random.randrange(5, 10**6), random.randrange(1, 4))), 1) for _ in range(40)))
ok('control: without the term G_ q', not check(net, 1, True)); ok('control: nu doubled', not check(Net(5, F(1000), F(2*10**12)), 1))

print('# 2 inequalities from the ranges')
vl, vh, Pl, Ph = F(75,1000), F(8,5), F(9,10), F(11,10); tl, th = F(9,10), F(11,10)
pl, ph = Pl*vl-6/K, Ph*vh+6/K; ok('phi in [0.067, 1.77]', pl >= F(67,1000) and ph <= F(177,100)); pl, ph = F(67,1000), F(177,100)
qh = (vh+5/K)/pl; ql = (vl-5/K)/ph; ok('0 < q < 23.9', ql > 0 and qh < F(239,10))
Wb = 5+ph/(K-1); ok('W', Wb <= 5+F(1,10**6)); Eb = max(qh-vl, vh); ok('E', Eb <= 24)
fb = max(c*(1-Pl*vl)+F(1,10)/K, c*(Ph*vh-1)+F(1,10)/K); ok('f', fb <= F(3,1000))
umax, umin = qh+1/K, ql-1/K; zmin, zmax = vl-24/K, vh+24/K
Hmax = m*(1-umin)+(1-zmin)/K+Wb; Hmin = m*(1-umax)+(1-zmax)/K-Wb; Hb = max(Hmax, -Hmin); ok('H', Hb <= F(98,10), float(Hb))
Wlo = 5-ph/(K-1)
h5 = m*(1-umin)+(1-zmin)/K-(1-1/K)*Wlo; ok('Y = 5: H < -4', h5 < -4, float(h5)); ok('Y = 5: inward', K*pl*h5+Wb+6*qh < 0)
h5 = m*(1-umax)+(1-zmax)/K+(1-1/K)*Wlo; ok('Y = -5: H > 0.38', h5 > F(38,100), float(h5)); ok('Y = -5: inward', K*pl*h5-Wb-6*qh > 0)
ok('G = 6', vh*fb+Ph*Wb < 6, float(vh*fb+Ph*Wb)); A4 = K**4+K**2-1; A3 = (K**2-1)*(K-1)
ok('Z = 1', A4 > A3*(24+1/K)+K*Hb)
ok('p, u, V > 0 at the start', ql-1/K > 0 and Pl*vl-6/K > 0)
# differences, unit Delta; terms with Q use Q >= 1, terms with Q/K use Q <= 2S
def q(A): return 2*S*A/K                               # |A Q Delta|/K
ok('Q <= 2S, 10^8 Q/K <= 10^-6', S+1 <= 2*S and q(10**8) <= F(1,10**6))
dph = Ph+vh+q(2500); ok('dphi', dph <= F(28,10), float(dph)); dq = (1+q(2000)+qh*dph)/pl; ok('dq', dq <= 1050, float(dq))
dE = dq+1; dz = 1+dE/K; df = c*(Ph*1+vh*1)+1/K; ok('dE, df', dE <= 1051 and df <= F(9,1000), float(df))
tiny = ph*q(2)*2+2*dph/K                               # d(phi Z)/(K-1)
dHw = m*(dq+q(2))+dz/K+q(2000)+tiny-2000; ok('dH at the Y wall <= -1700 Q', dHw <= -1700, float(dHw))
s = pl*dHw+Hb*dph; ok('d(phi H) <= -80 Q', s <= -80, float(s))
bY2 = ph*Hb+(Wb+6*qh)/K; ok('|bY| <= 18K', bY2 <= 18, float(bY2))
t = tl*(s+(2000+tiny+2500*qh+6*dq)/K)+bY2; ok('Y wall <= -50 K Q', t <= -50, float(t)); ok('Y wall beats the slope', K*K*t < -2000*S)
s = -2500+vh*df+fb+Ph*(2000+tiny)+Wb; b2 = 6+vh*fb+Ph*Wb; ok('dbG', s <= -294, float(s)); ok('bG', b2 <= 12, float(b2))
ok('G wall <= -1', tl*s+b2 <= -1, float(tl*s+b2)); ok('G wall beats the slope', K*(tl*s+b2) < -2500*S)
print('     text, section 4: 0.9*140 > 125 + 1 is', F(9,10)*140 > 126, '(both sides 126)')
s = tl*(-2*A4+A3*(1+dq+q(2))+K*(m*(dq+1)+dz+2000+tiny))+A4+A3*(24+1/K)+K*Hb; ok('Z wall <= -0.7 A4 Q', s <= -F(7,10)*A4, float(s/A4)); ok('Z wall beats the slope', K*s < -2*S)
Dl = Pl*zmin; ok('D0', Dl >= pl)
Nb = 5+Eb+qh*(Ph*Eb+6); ok('N', Nb <= 810, float(Nb)); rz = m*(Nb/Dl+1)+max(1-zmin, zmax-1); ok('rho zeta', rz <= 2500, float(rz)); ok('rho P', c*Ph*Eb+F(1,10) <= 1)
dD = Ph*dz+zmax; dN = 2000+dE+dq*(Ph*Eb+6)+qh*(Ph*dE+Eb+2500); ok('dN', dN <= 130000 and dD <= F(28,10), float(dN))
dND = (dN+Nb/Dl*dD)/Dl; drz = m*(dND+2)+dz; drP = c*(Ph*dE+Eb)+1; ok('d rho', drz <= 500000 and dND <= 2500000 and drP <= 5, float(drz))
ok('(5.3)', 2*Eb/vl/K <= F(1,10**20) and max(rz/zmin, 20/Pl) <= 10**5)
ok('(5.4)', 2*(dE/vl+Eb/vl**2)*2*S/K <= F(1,10**8) and max(drz/zmin+rz*dz/zmin**2, 20*(drP/Pl+1/Pl**2)) <= 12*10**6, float(drz/zmin+rz*dz/zmin**2))
# section 7
rho = F(5, 10**8); t = d = F(25, 10**8); D = rho
lin = lambda t, d, D: rho*(F(54,10)*d+12*t*d)+F(1001,1000)*12*t*d+D*(F(54,10)*t+12*t*t)+D/10**5+F(54,10)*D/10**13
ok('b in step 1', lin(t, d, D) < F(15,10**13), float(lin(t, d, D))); tau = 1+F(1,10**4)+rho
ok('disturbance in step 1', tau*10**5/K+F(1,10**13) <= F(2,10**13)); e1 = 5*(F(1,10**20)+F(15,10**13)+F(2,10**13)); ok('(7.1)', e1 <= F(9,10**12))
ok('tube is not left', F(41,10)*rho+e1 < t)
ex = 1+2*t; ok('v and P strictly inside', F(8,100)/ex-24/K > vl and F(155,100)*ex+24/K < vh and F(92,100)/ex > Pl and F(108,100)*ex < Ph)
lin2 = lin(t, F(5), F(1)); ok('b in step 2', lin2 < F(28,10**6), float(lin2))
a0 = F(13*10**6)*20/K; ok('a0 bounds the disturbance', tau*12*10**6*20/K+10**5/K <= a0); ok('its integral', a0*(S/2+1) <= F(2,10**7))
e2 = 5*(F(2,10**7)+F(28,10**6)+F(2,10**7)); ok('(7.2)', e2 <= F(143,10**6)); ok('5D and 20D are not reached', F(41,10)+e2 < 5 and vh*(F(42,10)+F(1,10**5)) < 20)
ok('start of step 2', S*1 <= 20*(S+1) and 1+F(2,10**7) < 5 and vh*(1+F(1,10**6)) < 20)
s = rho/5+3600*(e1+F(1,10**20)+F(1,10**13)); ok('Phi maps into Omega', s <= F(44,10**9) and s < rho, float(s))
s = F(1,5)+3600*(e2+F(2,10**7)); ok('contraction 3/4', s <= F(3,4) and 20/S < F(3,4), float(s))
ok('closing of the certificate in logarithms', F(5,10**15)/F(8,100)*(1+F(1,10**3)) <= F(1,10**13) and 20*F(4,10**15)/F(92,100)*(1+F(1,10**3)) <= F(1,10**13))
ok('not all v equal', (1-2*rho)*F(101,100) > 1+2*rho)

print('# 3 attack with the true field, n = 5, K = 10^32')
n = 5; net = Net(n, K); box = (5, 6, 1); L = F(1)
pick = lambda lo, hi: random.choice([lo, hi, rnd(lo, hi)])
def point():
    return [[pick(vl, vh) for _ in range(n)], [pick(Pl, Ph) for _ in range(n)]] + [[pick(-F(b), F(b)) for _ in range(n)] for b in box]
def deriv(X): return coords(net, state(net, *X))
viol = 0; worst = {}
for _ in range(1500):
    X = point(); k = random.randrange(3); j = random.randrange(n); sg = random.choice([1, -1]); X[2+k][j] = F(sg*box[k])
    val = sg*deriv(X)[1]['YGZ'[k]][j]/(K*[K, 1, A4][k]); worst[k] = max(worst.get(k, val), val); viol += val >= 0
ok('Lemma 1: always inward', viol == 0, {'YGZ'[k]: float(t) for k, t in worst.items()})
def pairs(sizes, N):
    viol = 0; worst = {}
    for _ in range(N):
        Q = random.choice([F(1), S+1, F(10**8)]); De = F(1, 10**30); X = point(); k = random.randrange(3); j = random.randrange(n); sg = random.choice([1, -1])
        lim = [(vl, vh), (Pl, Ph), (-5, 5), (-6, 6), (-1, 1)]; X2 = []
        for a in range(5):
            w = De*(1 if a < 2 else sizes[a-2]*Q)
            X = X[:a]+[[min(max(t, lim[a][0]+w), lim[a][1]-w) for t in X[a]]]+X[a+1:]
            X2.append([t+w*random.choice([-1, 1]) for t in X[a]])
        w = De*sizes[k]*Q; X2[2+k][j] = X[2+k][j]-sg*w
        t1 = pick(tl, th); t2 = t1+De*random.choice([-1, 1])
        d1, d2 = deriv(X)[1]['YGZ'[k]][j], deriv(X2)[1]['YGZ'[k]][j]
        val = (sg*(t1*d1-t2*d2)+sizes[k]*S*De)/(K*[K, 1, A4][k]*Q*De); worst[k] = max(worst.get(k, val), val); viol += val >= 0
    return viol, {'YGZ'[k]: float(t) for k, t in worst.items()}
v_, w_ = pairs((2000, 2500, 2), 2000); ok('Lemma 2: always inward', v_ == 0, w_)
for sz, name in (((20, 2500, 2), '20 instead of 2000 for Y'), ((2000, 1500, 2), '1500 instead of 2500 for G')):
    v_, w_ = pairs(sz, 600); ok('control: ' + name + ' breaks Lemma 2', v_ > 0, f'{v_} of 600')
print('failed:', bad)
