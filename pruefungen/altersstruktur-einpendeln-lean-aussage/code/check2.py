"""Reader's check, second version (numerics, a hint only). Are infections that die out excluded by Assumption 3.3.1?
Rates 'mild' of check.py (omega = 10). Start: only people older than 7.5 are infected, 1 in 10.
Infectivity (a) positive up to the maximal age (assumption holds), (b) zero after age 7 (assumption violated),
scaled to the same R0 = 1.5."""
import numpy as np
h=.02; w=10; a=(np.arange(int(w/h))+.5)*h
g=1.; d=np.where(a<5,.5,1.5); b=np.where(a<3,2.,.8); pop=np.where(a<5,1.,(10-a)/5)
eg=np.exp(-g*h); ed=np.exp(-d*h)
def step(s,i,r,l):
    e=np.exp(-l*h/2); i=i+s*(1-e); s=s*e
    x=i*(1-eg); y=r*(1-ed); s,i,r=s+y,i-x,r+x-y
    return s*e,i+s*(1-e),r
inf0=np.zeros_like(a); x=0.
for j in range(len(a)): x=x*eg+b[j]*h; inf0[j]=x           # infected share per unit J, no depletion
for name,k in (("infectious from 7 to 10",(a>=7)*1.),("infectious from 5 to 7 ",((a>=5)&(a<7))*1.)):
    k=k*1.5/np.sum(k*pop*inf0*h)
    i=np.where(a>7.5,.1,0.); s=1-i; r=0*a; J=np.sum(k*pop*i)*h; Js=[J]
    for m in range(int(600/h)):
        s1,i1,r1=step(s,i,r,b*J); J1=np.sum(k[1:]*pop[1:]*i1[:-1])*h
        s,i,r=step(s,i,r,b*(J+J1)/2)
        s=np.r_[1.,s[:-1]]; i=np.r_[0.,i[:-1]]; r=np.r_[0.,r[:-1]]; J=np.sum(k*pop*i)*h; Js.append(J)
    Js=np.array(Js); print(f"{name}: R0=1.5, J at t=0, 10, 20, 100, 600:", *(f"{Js[int(t/h)]:.4g}" for t in (0,10,20,100,600)))
