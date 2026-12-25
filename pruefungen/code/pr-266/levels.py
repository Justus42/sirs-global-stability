"""Independent check of PR 266: equilibria of an age-structured SIRS model with separable contacts.

    s' = -J b s + w (1-s-i),  i' = J b s - g i,  s(0)=1, i(0)=0,   F(J) = (1/J) sum_k h_k int_k i da
Endemic equilibria for transmission strength K: K F(J) = 1, R0 = K F(0).
Method: closed 2x2 solution on every age stage, 40 decimal digits (mpmath); no code of the author is used.
F'(J) by central differences in high precision."""
from mpmath import mp, mpf, sqrt, cosh, sinh, exp, findroot, log
mp.dps = 40

def stage(s, i, lam, g, w, t):
    """exact values after time t and exact integral of i; rates constant and > 0"""
    det = (lam + w)*g + w*lam
    se, ie = w*g/det, w*lam/det                       # stationary point of the stage
    a11, a12, a21, a22 = -(lam + w), -w, lam, -g
    m = (a11 + a22)/2; q = sqrt(mp.mpc(m*m - det)); c = cosh(q*t); d = t if q == 0 else sinh(q*t)/q
    e = exp(m*t); x, y = s - se, i - ie
    X = (e*(c*x + d*((a11 - m)*x + a12*y))).real; Y = (e*(c*y + d*(a21*x + (a22 - m)*y))).real
    # integral of i: second row of A^{-1}(v(t)-v(0)) plus stationary part
    dx, dy = X - x, Y - y
    return se + X, ie + Y, ie*t + (-a21*dx + a11*dy)/det

def F(J, L, b, g, w, h):
    s, i, tot = mpf(1), mpf(0), mpf(0); J = mpf(J)
    for t, bb, gg, ww, hh in zip(L, b, g, w, h):
        s, i, I = stage(s, i, J*mpf(str(bb)), mpf(str(gg)), mpf(str(ww)), mpf(str(t))); tot += mpf(str(hh))*I
    return tot/J

def F0(*p): return F(mpf(10)**-14, *p)

def elasticity(J, *p):
    d = mpf(10)**-12
    return (log(F(J*(1 + d), *p)) - log(F(J*(1 - d), *p)))/(2*d)

def scan(p, lo=1e-3, hi=1e3, n=600):
    """folds (sign changes of F') and R0 window with several equilibria"""
    Js = [mpf(lo)*(mpf(hi)/lo)**(mpf(k)/(n - 1)) for k in range(n)]
    v = [F(J, *p) for J in Js]; f0 = F0(*p); folds = []
    for k in range(1, n - 1):
        if (v[k] - v[k-1])*(v[k+1] - v[k]) < 0:
            a, c = Js[k-1], Js[k+1]; ea = elasticity(a, *p)
            for _ in range(40):
                m = sqrt(a*c); em = elasticity(m, *p)
                if em*ea > 0: a = m
                else: c = m
            folds.append(sqrt(a*c))
    return folds, [f0/F(J, *p) for J in folds]

def roots(R0, p, lo=1e-3, hi=1e3, n=600):
    f0 = F0(*p); f = lambda J: R0*F(J, *p)/f0 - 1
    Js = [mpf(lo)*(mpf(hi)/lo)**(mpf(k)/(n - 1)) for k in range(n)]; v = [f(J) for J in Js]; out = []
    for k in range(n - 1):
        if v[k]*v[k+1] < 0:
            a, c = Js[k], Js[k+1]
            for _ in range(60):
                m = sqrt(a*c)
                if f(m)*v[k] > 0: a = m
                else: c = m
            out.append(a)
    return out

# parameters copied from the author's table of examples / printed results (lengths, b, g, w, h)
EX = {
 'wide malaria ranges': (['4.2','.85','.4','.4','.65','5.8','47.7'], ['.01','1.4',10,'.01','.01','.05','.01'], [12,12,'.5','.5',12,'.5',12],
                         ['.05','.05','.05',4,'.05','.05',4], [1,1,1,1,1,20,1]),
 'ranges widened twofold': (['4.2','.85','.4','.4','.65','5.8','47.7'], ['.005','1.4',20,'.005','.005','.05','.005'], [24,24,'.25','.25',24,'.25',24],
                         ['.025','.025','.025',8,'.025','.025',8], [1,1,1,1,1,80,1]),
 'at most 100-fold': (['9.5','9.9','4.3','6.7','.3','29.3'], ['.1','.4','.004','.004','.4','.004'], ['1.4','.014','.014','1.4','.014','.014'],
                         ['.006','.006','.6','.006','.006','.006'], [1,1,1,1,100,100]),
}
MILD = {
 '7 stages, 41.39-fold (author)': (['1.581e-01','1.650e-01','7.198e-02','1.117e-01','3.567e-03','4.897e-01','2.345e-05'], ['6.512','24.434','.59','.59','24.431','.59','.604'],
      ['52.439','1.267','1.267','52.439','1.267','1.267','35.977'], ['.516','.516','21.35','.516','.516','.516','.552'], [1,1,1,1,'41.392','41.393','1.073']),
}
fm = lambda xs: ', '.join(mp.nstr(x, 7) for x in xs)
# found by boxes.py: inside the author's 'wide malaria ranges' as well, rounded
OWN = (['.42','.27','.4','.38','.63','.02','6.66','51.22'], ['2.13','.75',10,'.01','.01',10,'.01','.01'], [12,12,'.5','.5',12,'.5','.5',12],
       ['.05','.05','.05',4,'.05','.05','.05',4], [1,1,1,1,1,20,20,1])
if __name__ == '__main__':
    # control: constant rates have the closed form of a decreasing F; and the five-stage example published in PR 262
    c = ([60], [1], [2], ['.3'], [1]); print('control, constant rates: folds =', scan(c)[0])
    five = ([2,'.3','.3',1,3], [1,'.001','.001','.01','.001'], [1,'.001',30,'.5','.5'], ['.001',30,'.001','.001','.001'], ['1e-5','1e-5','1e-5',1,'1e-5'])
    print('control, five-stage example of PR 262 (survival omitted): folds =', fm(scan(five)[0]))
    for n, R in (('wide malaria ranges', '2.148'), ('ranges widened twofold', '1.9'), ('at most 100-fold', '2')):
        p = EX[n]; f, r = scan(p); print(f'{n}: folds J = {fm(f)}; R0 at folds = {fm(r)}; levels at R0={R}: {fm(roots(mpf(R), p))}')
        print('    ratios max/min of b, g, w, h:', [round(float(max(map(float, x))/min(map(float, x))), 1) for x in p[1:]],
              '| largest force of infection at the levels:', fm([max(map(float, p[1]))*J for J in roots(mpf(R), p)]))
    for n, p in MILD.items():
        print(n, 'ratios', [round(max(map(float, x))/min(map(float, x)), 2) for x in p[1:]], 'elasticity at J=1:', mp.nstr(elasticity(mpf(1), *p), 5), '; folds', fm(scan(p, 1e-2, 1e2)[0]))
    f, r = scan(OWN); print('own example inside the wide malaria ranges: folds J =', fm(f), '; R0 at folds =', fm(r), '; levels in the middle:', fm(roots((r[0] + r[1])/2, OWN)))
