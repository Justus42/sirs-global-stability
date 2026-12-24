"""Exact check (rational arithmetic) of the numerical inequalities in BEWEIS.md, at K = 10^32, S = 10^16.
Differences are in units of Delta or of Q*Delta (Q >= 1); terms with 1/K are bounded with Q <= 2S."""
from fractions import Fraction as F
m, c = F(399, 2000), F(2847, 10**6)
S = F(10**16); K = S**2; tl = F(9, 10)
e1 = F(1, 10**6)                                  # bound for (10^8 Q Delta)/K, in units of Delta
bad = 0
def ok(name, lhs, rhs):
    global bad
    bad += not lhs < rhs
    print(f"{'ok ' if lhs < rhs else 'BAD'} {name}: {float(lhs):.7g} < {float(rhs):.7g}")
Y, G, Z = 5, 6, 1                                 # box
vl, vh, Pl, Ph, fl, fh = F(75, 1000), F(16, 10), F(9, 10), F(11, 10), F(67, 1000), F(177, 100)
print('# Lemma 1: values')
ok('phi below', fl, Pl*vl - G/K); ok('phi above', Ph*vh + G/K, fh)
ok('q', (vh + Y/K)/fl, 24); q = F(24)
ok('E = q - v', q - vl, 24); E = F(24)
W = Y + fh*Z/(K-1); ok('W', W, Y + F(1, 10**6)); W = Y + F(1, 10**6)
fP = c + (F(1, 10) + 0)/K; ok('|f_P|', max(fP, c*(Ph*vh - 1) + F(1, 10)/K), F(3, 1000)); fP = F(3, 1000)
u = q + Z/K
low = W + G*q                                     # part of bY without the factor K
rest = 2/K + W/K                                  # (1-size)/K and W/K
ok('Y at +5', K*fl*(m*(1 + Z/K) + rest - (Y - F(1, 10**6))) + low, 0)
ok('Y at -5', 0, K*fl*(m*(1 - u) - rest + (Y - F(1, 10**6))) - low)
ok('G', vh*fP + Ph*W, G)
H = m*u + rest + W; ok('|H|', H, F(98, 10)); H = F(98, 10)
A4 = K**4 + K**2 - 1; A3 = (K**2 - 1)*(K - 1)
ok('Z', A3*25 + K*H, A4*Z)
print('# Lemma 2: differences')
bY, bG, bZ = 2000, 2500, 2
df = Ph + vh + e1; ok('dphi', df, F(28, 10)); df = F(28, 10)
dq = (1 + e1 + q*df)/fl; ok('dq', dq, 1050); dq = F(1050); dE = dq + 1
dWtiny = e1                                       # phi Z/(K-1)
ok('Y wall, factor K phi', m*(dq + e1) + 3*e1 + dWtiny - bY, -1700)
part = -fl*1700 + df*H; ok('Y wall, inside', part, -80)
bYabs = fh*H + low/K; ok('|bY|/K', bYabs, 18)
ok('Y wall', tl*(part + (bY + 1 + bG*q + G*dq)/K) + 18, -50)
dfP = c*(Ph + vh) + F(1, 1)/K; ok('dfP', dfP, F(9, 1000)); dfP = F(9, 1000)
R = bG - fP - vh*dfP - Ph*(bY + dWtiny) - W; ok('G wall, inside', 294, R)
bGabs = G + vh*fP + Ph*W; ok('|bG|', bGabs, 12)
ok('G wall', tl*(-R) + bGabs, -252)
ok('Z wall', tl*(-bZ*A4 + A3*(1 + dq + e1) + K*(bY + 2 + m*dq)) + A4 + A3*25 + K*H, -F(7, 10)*A4)
print('# Lemma 3: remainder')
N = Y + E + q*(Ph*E + G); ok('N', N, 810); N = F(810)
ND = N/fl; ok('N/D', ND, 12100); ND = F(12100)
ok('rz', m*(ND + Z) + 2, 2500); rz = F(2500)
rP = c*Ph*E + F(1, 10); ok('rP', rP, 1)
dD = F(28, 10)
dN = bY + dE + dq*(Ph*E + G) + q*(E + Ph*dE + bG); ok('dN', dN, 130000); dN = F(130000)
dND = (dN + ND*dD)/fl; ok('d(N/D)', dND, 2500000); dND = F(2500000)
drz = m*(dND + bZ) + F(11, 10); ok('drz', drz, 500000)
drP = c*(E + Ph*dE) + 1; ok('drP', drP, 5); drP = F(5)
b = F(749, 10000)
ok('dR, a', drz/b + rz/b*F(11, 10)/b, 12*10**6)
ok('dR, b', 20*(drP/Pl + 1/Pl/Pl), 12*10**6)
ok('R', max(rz/b, 20/Pl), 100000)
print('bad:', bad)
