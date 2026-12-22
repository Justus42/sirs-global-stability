# Inequality (4) at random rates and states.  w = f(x*)/f(x) is drawn freely (w > 1 left of x*, w < 1 right of it),
# which covers every increasing f.  Floating point: a hint, not a proof.
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2])
h=lambda q:q-1-np.log(q)
# Q>=0 on (4) using arbitrary w independent of x (covers EVERY increasing f): w>1 for x<x*, w<1 for x>x*
def rho(r,d,gd): s=r+d; return 2*(r*d-gd)/(s+np.sqrt((r-d)**2+4*gd))
n=N
a=10**rng.uniform(-3,3,n); g=10**rng.uniform(-3,3,n); dl=10**rng.uniform(-3,3,n)
p=a*(10**rng.uniform(-3,3,n)-rng.random(n)*(rng.random(n)<.5)); q=a*(10**rng.uniform(-3,3,n)-rng.random(n)*(rng.random(n)<.5))
r=a+p+g; d=a+q+dl; s=rho(r,d,g*dl)
ok=(s>=a); D=s*(d-s)<=a*d
no6=(p<0)|(q<0)
def run(mask,lab):
    A,R,DD,S=(t[mask] for t in (a,r,d,s)); k=len(A)
    if k==0: return print(lab,'none')
    xs=rng.random(k)**rng.choice([.3,1,4],k); b=A*R*DD/(S*(R+DD-S)); K=(DD-S)/(R+DD-S); ys=b*(1-xs)/R; J=R*ys
    worst=np.inf; bad=np.zeros(k,bool); und=np.zeros(k,bool)
    for _ in range(300):
        x=np.where(rng.random(k)<.6,xs*rng.random(k)**rng.choice([.2,1,5],k),xs+(1-xs)*rng.random(k)**2)
        y=(1-x)*rng.random(k)**rng.choice([.05,1],k); v=y/ys
        w=np.where(x<xs,1+10**rng.uniform(-4,6,k),1-rng.random(k)**rng.choice([.2,1,3],k)); w=np.clip(w,1e-12,None)
        th=1-w; pi=1-K*v*th
        Q=J*(h(w)-h(pi))+b*th*(x-xs)
        sc=J*(h(w)+abs(h(pi)))+b*abs(th*(x-xs))+1e-300
        rel=Q/sc; worst=min(worst,np.nanmin(rel)); bad|=rel<-1e-9; und|=np.isnan(rel)   # nan: pi <= 0, h undefined
    print(lab,k,'rate sets, negative in',bad.sum(),'undefined in',und.sum(),'min',worst)
run(ok&D,'(A)+(D)'); run(ok&D&no6,'(A)+(D), not (6)'); run(ok&~D,'control: (A), not (D)')
print('d <= 4a but (D) violated:',((d<=4*a)&ok&~D).sum())
