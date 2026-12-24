"""Deaths + vaccinated newborns, with and without import: three starts, one end? Cities satisfy (A), (B) or (C).
Starts include z = 0, that is below the share z_m. Also compares R0 (formula) with the outcome. Usage: SEED"""
import numpy as np, sys
from scipy.integrate import solve_ivp
rng=np.random.default_rng(int(sys.argv[1])); res={}
for t in range(80):
    n=rng.integers(1,4); r=lambda s=1.:np.exp(rng.normal(0,s,n)); on=lambda q:(rng.random(n)<q)*1.
    al,ka,ga,de,nu,mu,dA,dY,dZ=r(),r()*on(.7),r(),r(),r()*on(.6),r()*.3,r()*on(.6),r()*on(.6),r()*on(.5); p=rng.random(n)
    for i in range(n):
        k=rng.integers(3)
        if k==0: dA[i]=dY[i]=dZ[i]=0
        elif k==1:
            if ka[i]*(al[i]+ka[i]+dA[i])>ka[i]*(ga[i]+dY[i])+al[i]*ga[i]: ka[i]=0
            if rng.random()<.5: nu[i]=0
            else: dZ[i]=0
        else: de[i]=0
    WA=r(1)[:,None]*np.exp(rng.normal(0,1,(n,n))); WI=np.exp(rng.normal(0,1,(n,n)))*(rng.random((n,n))<.6); imp=t%2
    h=np.exp(rng.normal(-4,1,n))*on(.5)*imp
    ra,ry,e=al+ka+mu+dA,ga+mu+dY,de+mu+dZ; x0=mu*(e-p*(mu+dZ))/(mu*e+nu*(mu+dZ))
    K=x0[:,None]*(WA/ra+WI*al/(ra*ry)); R=abs(np.linalg.eigvals(K)).max(); sc=np.exp(rng.uniform(-1,1.5))/R; WA=WA*sc; WI=WI*sc; R*=sc
    if abs(R-1)<.1: continue
    def F(_,u):
        x,a,y,z=u.reshape(4,n); J=x*(h+WA@a+WI@y); return np.r_[mu*(1-p)-(mu+nu)*x+de*z-J,J-ra*a,al*a-ry*y,mu*p+ka*a+ga*y+nu*x-e*z]
    E=[]
    for s in range(3):
        u=rng.dirichlet([.5]*4,n).T*rng.uniform(.3,2); 
        if s: u[3]=0
        so=solve_ivp(F,(0,400/mu.min()),u.ravel(),method='LSODA',rtol=1e-9,atol=1e-13); E.append(so.y[:,-1] if so.success else np.full(4*n,np.nan))
    # d is nan if a run failed
    d=np.max(np.abs([E[0]-E[1],E[0]-E[2]])); inf=E[0][n:2*n].min()>1e-7
    key='import' if h.any() else ('R0>1' if R>1 else 'R0<1'); c=res.setdefault(key,[0,0,0]); c[0]+=1; c[1]+=not d<=1e-5; c[2]+=inf
print({k:dict(zip(('networks','different ends or failed runs','with infection'),map(int,v))) for k,v in res.items()})
