import mpmath as mp, random
mp.mp.dps=80
def K(be,xi,s,M):
    q=max(1,be); d=1+be; chi=xi**-.5 if xi>=1 else 1-mp.log(xi)/2; B=s-M+be*xi; W=d/M-1
    return mp.log(s)+xi/s-xi+(1-chi**2)/q*B+W*(B/q-(xi-1))
p=[mp.exp(mp.mpf(x)) for x in('-1.85101832e+01','2.94105234e+01','-2.00583692e-02')]; print('flagged 1',mp.nstr(K(*p,p[2]),8))
p=[mp.exp(mp.mpf(x)) for x in('-1.89754133e+01','2.89643380e-04','2.51453413e-09')]; print('flagged 2',mp.nstr(K(*p,p[2]*(1+mp.mpf('1.888845e-10'))),8))
random.seed(1); neg=0
for i in range(60000):      # best M for given (beta,xi,s), all scales, also near the zero and beta->0
    be=mp.exp(random.gauss(0,random.choice([1,6,15]))); w=random.choice([1e-6,1e-2,1,8]); xi=mp.exp(random.gauss(0,w)); s=mp.exp(random.gauss(0,w))
    q=max(1,be); d=1+be; chi=xi**-.5 if xi>=1 else 1-mp.log(xi)/2; e=s+be*xi-q*(xi-1)
    M=max(s,mp.sqrt(d*e)/chi) if e>0 else s
    neg+=K(be,xi,s,M)<0
print('60000 points with the worst M, 80 digits, negative:',neg)
