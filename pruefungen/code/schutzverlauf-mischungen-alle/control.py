"""The control of recheck.py again with 40 digits: for D = sum of two exponential times (*) really fails."""
from recheck import *
import mpmath as mp
np.seterr(all='ignore'); rng=np.random.default_rng(9)
P=[draw(1,2) for _ in range(4000)]; V=[value(p,1,2,True) for p in P]; p=P[int(np.argmin(V))]
w0,w,g,gaps,mass,frac=unpack(p,1,2,True); c=course(w0,w,g,gaps,mass,frac); print(min(V),sum(v<-1e-3 for v in V),w,g,gaps,frac,c['lnS'],c['var'],1/c['rho'])
mp.mp.dps=40; L=mp.mpf(gaps[0]); g1,g2=map(mp.mpf,g); w1,w2=g2/(g2-g1),-g1/(g2-g1)
per=lambda a,t: mp.e**(-a*t)/(1-mp.e**(-a*L))
Q=lambda t: per(1,t)+w1*(per(g1,t)-per(1,t))/(1-g1)+w2*(per(g2,t)-per(1,t))/(1-g2)
m=mp.mpf(frac)/Q(0); S=lambda t:1-m*Q(t)
JS=mp.log((S(0)+m)/S(0))/L; rho=m/L/JS
pts=[0]+[L*mp.mpf(10)**(-k) for k in range(8,0,-1)]+[L/2,L]
print('mpmath <ln(S/rho)> =',mp.nstr(mp.quad(lambda t: mp.log(S(t)/rho),pts)/L,10), 'min S', mp.nstr(S(0),5))
