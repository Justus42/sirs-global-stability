"""Section 2 and 3: the model, the rates for eps = 10^-20 and the conditions (K), (Z), (B), exact rational arithmetic; identities with sympy.
Network of 400 cities, city 2j = M of pair j, city 2j+1 = C of pair j."""
from fractions import Fraction as Q

import sympy as sp

eps, m, c, n = Q(1, 10**20), Q(399, 10), Q(5694, 10000), 200
M = dict(S=1/eps, g=(1-m*eps**2)/eps, I=m*eps, d=(1-2*m*eps**2)/((1-m*eps**2)*eps), R=m*eps/(1-m*eps**2), F=1/(2*m*eps**2))
C = dict(S=eps**2, g=1/(2*eps), I=1/(2*eps), d=2*eps/(c+eps), R=1-2*eps/(c+eps), F=c+eps)
for q in (M, C):
    assert all(q[k] > 0 for k in 'SgIdR')
    q['r'], q['e'] = q['g']+q['I'], q['d']+q['R']
    q['B'] = q['F']*q['g']*q['d']/(q['r']*q['e'])
    q['x'] = 1/(1+(q['F']-q['B'])/q['S']); q['y'] = q['F']*q['x']/q['r']; q['z'] = q['g']*q['y']/q['e']
assert (M['r'], M['e'], M['B'], M['x']) == (1/eps, 1/eps, M['F']-1, 1/(1+eps))
assert (C['r'], C['e'], C['B'], C['x']) == (1/eps, 1, eps, eps**2/(eps**2+c))
wM, wC = M['F']/C['y'], C['F']/M['y']                         # M is infected by C of the previous pair, C by M of its own pair
city = [M, C]*n
pred = [(i-1) % (2*n) for i in range(2*n)]
W = [wM if i % 2 == 0 else wC for i in range(2*n)]
for i in range(2*n):                                          # equilibrium of the original equations, inflow = muS (population of the empty city is 1)
    q, Fi = city[i], W[i]*city[pred[i]]['y']
    assert Fi == q['F']
    assert q['S']-q['S']*q['x']+q['d']*q['z']-q['x']*Fi == 0
    assert q['x']*Fi-(q['g']+q['I'])*q['y'] == 0 and q['g']*q['y']-(q['d']+q['R'])*q['z'] == 0
seen, i = set(), 0
while i not in seen: seen.add(i); i = pred[i]
assert len(seen) == 2*n                                       # one cycle through all cities: irreducible
R02 = wM*wC/(M['r']*C['r'])                                   # W_ij x0_i / r_j around one pair; R0^(400) = R02^200
assert R02 == 1/(M['x']*C['x']) == (1+eps)*(1+c/eps**2) > 1
print('all rates positive, equilibrium exact, one cycle through', len(seen), 'cities, R0^2 = %.4e' % float(R02))
import mpmath as mp
mp.mp.dps = 120
f = lambda q: mp.mpf(q.numerator)/q.denominator
for name, q in (('M', M), ('C', C)):
    g, r, e, d, S = map(f, (q['g'], q['r'], q['e'], q['d'], q['S']))
    tau = ((r-e)+mp.sqrt((r-e)**2+4*g*d))/(2*g); q1 = r-g*tau
    dz, x = f(q['d']*q['z']), f(q['x'])
    assert S <= r+e                                           # then (B) reads d z* < 2 muS x*
    print(name, 'muS %s, q1 %s: (K) %s, (Z) %s, (B) %s   [F* %s against muS(1+1/x*) %s]' %
          (mp.nstr(S, 4), mp.nstr(q1, 4), S <= q1, S <= 2*q1, dz < 2*S*x, mp.nstr(f(q['F']), 4), mp.nstr(S*(1+1/x), 4)))
# --- identities
A, F, B, r, e, p, v, u, ph, mm, ep, cc = sp.symbols('A F B r e p v u phi m eps c', positive=True)
dp, dv, du = A*(1-p)-F*(p*ph-1)+B*(u-1), r*(p*ph-v), e*(v-u)
s = {A: 1/ep, F: 1/(2*mm*ep**2), B: 1/(2*mm*ep**2)-1, r: 1/ep, e: 1/ep}
k = 1-2*mm*ep**2
z = (v+2*mm*ep*p+k*u)/(1+k)
D = dict(p=dp.subs(s), v=dv.subs(s), u=du.subs(s))
zero = lambda x: sp.simplify(x) == 0
assert zero(D['v']+2*mm*ep*D['p']+k*D['u']-2*mm*((1-p)+ep*(1-v)))                                            # (4)
assert zero(D['u']+(1+k)*(u-z)/ep+2*mm*p)                                                                    # equation for u - zeta
q = u+2*mm*ep**2*(1-u)+2*mm*ep*(1-p)
assert zero(D['p']+s[F]*(p*ph-q))                                                                            # p' = -F (p phi - q)
dph = sp.Symbol('dphi')
dq = D['u']*(1-2*mm*ep**2)-2*mm*ep*D['p']
assert zero(D['p']*ph+p*dph-dq-(-(s[F]*ph+s[A])*(p*ph-q)+dph*p-k*D['u']))                                    # equation for y = p phi - q
s2 = {A: ep**2, F: cc+ep, B: ep, r: 1/ep, e: 1}
assert zero(dp.subs(s2)-cc*(1-p*z)-(ep**2*(1-p)+ep*u-ep*ph*p-cc*p*(ph-z)))                                   # rho2, input ph
a, P, Qs, lm, r1, r2, t, V = sp.symbols('a P Q lambda rho1 rho2 theta V', positive=True)                      # Q = S(Pa), 1/phi = Q e^(-theta)
iph = Qs*sp.exp(-t)
dV = lm*(mm*(1-V*iph)+r1); G0 = lm*(mm*a*Qs*(sp.exp(-t)-1)-a**2*r1)
assert zero((-dV/V**2).subs(V, 1/a)-lm*mm*a*(Qs-a)-G0)
assert zero(dV-lm*mm*(1-Qs*V)-lm*(-mm*Qs*V*(sp.exp(-t)-1)+r1))
R = 1/P
assert zero(-lm*(cc*(1-R*V)+r2)/R**2-lm*cc*P*(V-P)+lm*P**2*r2)
da = lm*mm*a*(Qs-a)+G0
w = a*V-1
assert zero(da*V+a*dV+lm*a*(mm+r1)*w)                                                                        # a v = 1 for every periodic solution
print('identities (4), u - zeta, y, rho2, forcing G and a v = 1: exact')
