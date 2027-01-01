"""Local stability of J=(1-P*J)(lam*J), lam=R0*density of A, P(t)=P(zeta>t).
A ~ Gamma(shape a, mean 1) (generation time), zeta ~ Gamma(shape k, mean T), cv = k**-0.5.
Characteristic function h(z)=1+F*Phat(z)-Ahat(z), F=(R0-1)/T.  Floating point: hints, not proofs.
 exact : largest cv with an unstable equilibrium (winding number of h along iR)
 S     : largest cv violating  F*E[-sin(w zeta)] < w*E[1-cos(w A)] for all w  (sufficient for stability)
 rule  : sqrt(2 ln(2 mu/(m2 w0)))/(w0 T), w0=sqrt((R0-1)/(mu T)), mu=E A, m2=E A^2 (short-infection asymptotics)"""
import numpy as np
w=np.exp(np.linspace(np.log(1e-4),np.log(60),30000)); z=1j*w
def parts(a,k,T,R0):
    A=(1+z/a)**(-a); f=np.exp(-k*np.log1p(z*T/k)); return A,f,(R0-1)/T
def unstable(a,k,T,R0):
    A,f,F=parts(a,k,T,R0); h=1+F*(1-f)/z-A
    g=np.unwrap(np.angle(h)); return abs(g[-1]-g[0])>3
def violS(a,k,T,R0):
    A,f,F=parts(a,k,T,R0); return bool((F*f.imag >= w*(1-A.real)).any())   # f=E exp(-i w zeta), Im f=E[-sin(w zeta)]
def largest(pred,*p):
    a,T,R0=p; cvs=np.exp(np.linspace(np.log(.95),np.log(.03),300)); prev=None
    for c in cvs:
        if pred(a,c**-2,T,R0):
            if prev is None: return c
            lo,hi=c,prev
            for _ in range(8):
                m=(lo+hi)/2
                if pred(a,m**-2,T,R0): lo=m
                else: hi=m
            return lo
        prev=c
    return float('nan')
def rule(a,T,R0):
    m2=1+1/a; w0=np.sqrt((R0-1)/T); q=2/(m2*w0); return np.sqrt(2*np.log(q))/(w0*T) if q>1 else float('nan')
if __name__=='__main__':
    for a in (1,4):
        print(f'generation time: gamma shape {a} (cv {100*a**-.5:.0f}%).  entries: exact / S / rule, in percent')
        for T in (10,20,30,50,100,200):
            print(f' T/mu={T:4d} ',*[f'R0={R}: {100*largest(unstable,a,T,R):3.0f}/{100*largest(violS,a,T,R):3.0f}/{100*rule(a,T,R):3.0f}  ' for R in (1.5,2,3,4,5)],flush=True)
