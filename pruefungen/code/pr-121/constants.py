"""One-variable inequalities and numerical constants of DOPPELT.md in interval arithmetic (mpmath.iv).
Each claim f > 0 on [a, b] is proved by bisection; monotone tails are argued in the report."""
from mpmath import iv, mpf
iv.dps = 30
def pos(f, a, b, depth=40):
    st = [(mpf(a), mpf(b), 0)]; c = 0
    while st:
        l, r, d = st.pop(); c += 1
        if f(iv.mpf([l, r])).a > 0: continue
        if d >= depth: return False, c
        m = (l + r)/2; st += [(l, m, d + 1), (m, r, d + 1)]
    return True, c
ln, sq, R = iv.log, iv.sqrt, lambda s: iv.mpf(s)
h = lambda v: v - 1 - ln(v)
tests = [
 ('3b tangent above 12e-2, e in [1/4,1]', lambda e: R(16)/9 + R(320)/27*(e - R(1)/4) - 12*e + 2, .25, 1),
 ('4  v>=2: (v-1)/2+1/4-ln v', lambda v: (v - 1)/2 + R(1)/4 - ln(v), 2, 50),
 ('1b (2-s)^2 s <= 32/27+1e-9, s=1/v', lambda s: R(32)/27 + R('1e-9') - s*(2 - s)**2, 0, 1),
 ('1b A x>=0.4: h(v^2)+0.225-1.125x', lambda x: h((1 + x)**2) + R('.225') - R('1.125')*x, .4, 20),
 ('1b A x<=0.4: 1+1/v^2 > 1.51', lambda x: 1 + 1/(1 + x)**2 - R('1.51'), 0, .4),
 ('1b B x in [0.1,1]: 10(1+1/v^2)x > 1.5', lambda x: 10*x*(1 + 1/(1 + x)**2) - R('1.5'), .1, 1),
 ('2  ln(1+q) < 1.6 ln q, q in [2,100]', lambda q: R('1.6')*ln(q) - ln(1 + q), 2, 100),
 ('2b A q>=2: 2h(p)-2-0.65 ln q', lambda q: 2*h(q*q) - 2 - R('.65')*ln(q), 2, 50),
 ('2b B q>=2: 20h(p)-2-2.6 ln q', lambda q: 20*h(q*q) - 2 - R('2.6')*ln(q), 2, 50),
 ('2b A sqrt(5.25-3.5t)+2t > 2.25, t<=ln2', lambda t: sq(R('5.25') - R('3.5')*t) + 2*t - R('2.25'), 0, .6931472),
 ('2b B t<=0.406: 2-4t/3 > 1.45', lambda t: 2 - 4*t/3 - R('1.45'), 0, .406),
 ('2b B 9h(1/p) > 1-1/p, p in [9/4,4]', lambda p: 9*(1/p - 1 + ln(p)) - 1 + 1/p, 2.25, 4),
 ('3  A q>=4: 2ln q-1 - ln(1+q/2)/8', lambda q: 2*ln(q) - 1 - ln(1 + q/2)/8, 4, 100),
 ('3  B q>=4: 10(2ln q-1) - ln(1+2q)/2', lambda q: 10*(2*ln(q) - 1) - ln(1 + 2*q)/2, 4, 100),
 ('3  B q in [3/2,4]: 10h(1/p)-1', lambda q: 10*h(1/q**2) - 1, 1.5, 4),
 ('3  B (5/16)(1+1/p) > 0.45, p<=9/4', lambda p: R(5)/16*(1 + 1/p) - R('.45'), 1, 2.25)]
for nm, f, a, b in tests: print(f'{nm:44s}', *pos(f, a, b))
c = [('2.25^2/3.6 < 1.41', R('2.25')**2/R('3.6') < R('1.41')), ('9/0.64 < 15 < 18', 9/R('.64') < 15), ('2 sqrt(9*1.45/4) > 3.6', 2*sq(R(9)*R('1.45')/4) > R('3.6')),
 ('3.5/16+1/18 > 0.27', R('3.5')/16 + R(1)/18 > R('.27')), ('2 sqrt(.27*.6) > .8 > 3/4', 2*sq(R('.27')*R('.6')) > R('.8')), ('2 sqrt(.4*5*1.45) > 3.4', 2*sq(R('.4')*5*R('1.45')) > R('3.4')),
 ('20 h(9/4) > 8.7 > 3 ln2+1', 20*h(R('2.25')) > R('8.7') and 3*ln(R(2)) + 1 < R('3.1')), ('(3/4)^2 < 4*0.45', R('.75')**2 < 4*R('.45'))]
for nm, ok in c: print(f'{nm:44s}', bool(ok))
print('control, false claim sqrt(...)+2t > 2.3 :', *pos(lambda t: sq(R('5.25') - R('3.5')*t) + 2*t - R('2.3'), 0, .69, 25))
