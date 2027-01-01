"""Explicit sufficient criterion (BERICHT.md, Satz A): infectivity R0*exp(-t), protection Gamma with mean T and variation c,
rho(w)=(1+w^2 T^2 c^4)^(-1/(2c^2)).  Stable if some w has  w^2 <= (1-rho)(R0-1)/T  and  rho/sqrt(1-rho^2) <= w.
T*c^2 > 1 is required (admissible infectivity), so 'from' is never below 1/sqrt(T); the exact value printed beside it may lie outside that class.
Both sides are monotone in w, so the best w is the largest one allowed by the first inequality."""
import numpy as np
from local import largest,unstable
def ok(c,T,R0):
    if T*c*c<=1: return False
    F=(R0-1)/T; rho=lambda w:np.exp(-np.log1p((w*T*c*c)**2)/(2*c*c))
    lo,hi=1e-12,1.
    if lo**2>(1-rho(lo))*F and (R0-1)*T*c*c<=2: return False
    for _ in range(80):
        m=(lo+hi)/2
        if m*m<=(1-rho(m))*F: lo=m
        else: hi=m
    r=rho(lo); return r/np.sqrt(1-r*r)<=lo
cs=np.arange(.02,.7072,.0025)
if __name__=='__main__':
    for T in (20,30,50,100,200,1000):
        out=[]
        for R0 in (1.5,2,3,5):
            bad=[c for c in cs if not ok(c,T,R0)]; out.append(f'R0>={R0}: from {100*(bad[-1]+.0025) if bad else 0:3.0f}% (exact at this R0 {100*largest(unstable,1,T,R0):3.0f}%)')
        print(f'T/mu={T}',' | '.join(out))
    for R0,c0,T0 in ((2,.35,50),(3,.25,50),(2,.25,100)): print(f'R0={R0}, c from {c0} to .7071, T from {T0} to 1e6: criterion holds on the grid:',all(ok(c,T,R0) for c in np.arange(c0,.7072,.01) for T in np.exp(np.linspace(np.log(T0),np.log(1e6),150))))
