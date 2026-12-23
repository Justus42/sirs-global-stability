# exact-rate check of (K),(Z),(B) at the equilibrium (nu=0), high precision
from mpmath import mp, mpf, sqrt; mp.dps=40
import numpy as np
q=np.exp(np.load('results/mild_n400.npz')['q'])
def par(A,F,B,r,e,gr):
    A,F,B,r,e=map(mpf,(A,F,B,r,e)); th=B/F; ga=r*gr; de=e*th/gr; return A,r-ga,e-de,ga,de,F
for name,(muS,muI,muR,g,d,F) in dict(M=par(*q[:5],sqrt(mpf(q[2])/mpf(q[1]))),C=par(*q[5:],mpf(1)/2)).items():
    a=muS; r=g+muI; e=d+muR; tau=((r-e)+sqrt((r-e)**2+4*g*d))/(2*g); q1=r-g*tau
    xs=muS/(muS+F-d*g*F/(r*e)); L=r*e-g*d; Mm=a*e; k=r+e; Bc=e*Mm+a*r*r+g*d*(r+a+e); eps=min(a,r*Mm/L,Bc/(r*r+e*e+2*g*d)); P=muS/(a*xs)
    print(name,'muS %.6g muI %.6g muR %.6g gamma %.6g delta %.6g x* %.6g F* %.6g'%tuple(map(float,(muS,muI,muR,g,d,xs,F))))
    print('  a=%.6g q1=%.6g  (K) a<=q1: %s  (Z) a<=2q1: %s'%(a,q1,a<=q1,a<=2*q1),' eps=%.6g P=%.6g eps(1+P)=%.6g 2(eps-a+aP)=%.6g (B): %s'%(eps,P,eps*(1+P),2*(eps-a+a*P),F<eps*(1+P) and F<2*(eps-a+a*P)))
