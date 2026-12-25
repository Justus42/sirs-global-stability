
"""Reader's check (numerics, a hint only) for ConvergenceStatement.lean.
Shares s,i,r on a grid with da = dt = h; every cohort moves one cell per step (exact transport).
Rates: slowRates(1): omega=27, gamma=10 for a<20 or a>=22, delta=5, beta1=2000 on [20,21), infectivity on [24,27).
A second, milder set of rates is used too. t=0 data need not satisfy i=r=0 at a=0."""
import numpy as np, sys
def rates(kind,h):
    if kind=="slowRates":
        w=27; a=(np.arange(int(round(w/h)))+.5)*h
        g=np.where((a<20)|(a>=22),10.,0.); d=np.full_like(a,5.)
        b=np.where((a>=20)&(a<21),2000.,1.); pop=np.where(a<24,1.,(27-a)/3); k=np.where(a>=24,200/3,0.)
    else:
        w=10; a=(np.arange(int(round(w/h)))+.5)*h
        g=np.full_like(a,1.); d=np.where(a<5,.5,1.5)
        b=np.where(a<3,2.,.8); pop=np.where(a<5,1.,(10-a)/5); k=np.where(a>=7,1.6,0.)
    return w,a,g,d,b,pop,k
def step(s,i,r,l,g,d,h):
    # Strang splitting: exact infection, exact recovery/waning, both conserve s+i+r
    e=np.exp(-l*h/2); i=i+s*(1-e); s=s*e
    eg=np.exp(-g*h); ed=np.exp(-d*h); x=i*(1-eg); y=r*(1-ed)
    s,i,r=s+y,i-x,r+x-y
    i=i+s*(1-e); s=s*e
    return s,i,r
def run(kind,start,T,h):
    w,a,g,d,b,pop,k=rates(kind,h)
    s,i,r=start(a,w); out=[]
    n=int(round(T/h)); J=np.sum(k*pop*i)*h; snap={}
    for m in range(n):
        s1,i1,r1=step(s,i,r,b*J,g,d,h)
        J1=np.sum(k[1:]*pop[1:]*i1[:-1])*h
        s,i,r=step(s,i,r,b*(J+J1)/2,g,d,h)
        s=np.r_[1.,s[:-1]]; i=np.r_[0.,i[:-1]]; r=np.r_[0.,r[:-1]]   # ageing by one cell, newborns susceptible
        J=np.sum(k*pop*i)*h; out.append(J)
        t=(m+1)*h
        for q in (1.,w,2*w,3*w,6*w,T):
            if abs(t-q)<h/2: snap[q]=(s.copy(),i.copy(),r.copy())
    return a,pop,np.array(out),snap,w
def equil(kind,h):
    w,a,g,d,b,pop,k=rates(kind,h)
    def Phi(J):
        s,i,r=1.,0.,0.; tot=0.
        for j in range(len(a)):
            s,i,r=step(s,i,r,b[j]*J,g[j],d[j],h); tot+=k[j]*pop[j]*i*h
        return tot/J
    lo,hi=1e-6,1e4
    for _ in range(45):
        m=(lo*hi)**.5
        if Phi(m)>1: lo=m
        else: hi=m
    return Phi(1e-7),(lo*hi)**.5
def const(x,y): return lambda a,w:(np.full_like(a,1-x-y),np.full_like(a,x),np.full_like(a,y))
def old(a,w): i=np.where(a>w-.3,1e-3,0.); return 1-i,i,0*a
def allR(a,w): i=np.where(a>w-.3,1e-3,0.); return 0*a,i,1-i
def immune(a,w): return .5+0*a,0*a,.5+0*a
S={"1% infected at every age":const(.01,0),"everybody infected":const(1,0),
   "0.1% infected, only the last 0.3 years of life":old,"same, all others immune":allR,"nobody infected, half immune":immune}
for kind,h,T in (("slowRates",.02,270),("mild",.02,400),("mild",.01,400)):
    R0,Js=equil(kind,h); print(f"== {kind}, h={h}: R0={R0:.4f}  J*={Js:.6g}")
    for name,st in S.items():
        a,pop,J,sn,w=run(kind,st,T,h); n=int(round(w/h))
        s,i,r=sn[1.]; m=int(round(1/h)); 
        jump=max(abs(i[m]-i[m-1]),abs(r[m]-r[m-1]))
        minJ=J[2*n:].min(); q=sn[2*w]
        print(f"{name:48s} jump at age=t=1: {jump:.3g}; min J for t>2w: {minJ:.3g}; |ln J/J*| max over last w: "
              + (f"{np.abs(np.log(J[-n:]/Js)).max():.2e}" if minJ>0 else "infection never present")
              + f"; max(i+r) at 2w: {(q[1]+q[2]).max():.3g}")
