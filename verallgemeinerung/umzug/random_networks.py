"""How often is the endemic equilibrium unstable, and how often do (a),(b) hold, in random networks with plausible rates?
gamma = 1 (one week), delta in [1/500,1/25], movement 1e-4..1 per week, infection only at home, beta_i <= 6.
The equilibrium is prescribed (incidence J_i random) and beta follows, so no equation is solved."""
import sys, numpy as np
rng=np.random.default_rng(int(sys.argv[1])); res={}; I=0
from time import time
t0=time(); un=[]
while time()-t0<45:
    n=int(rng.integers(2,8)); B=2000; I=np.eye(n); D=lambda v:v[:,:,None]*I
    d=np.exp(rng.uniform(np.log(1/500),np.log(1/25),(B,1))); N=np.exp(rng.normal(0,1,(B,n)))
    bal=rng.random()<.5
    if bal: F=rng.exponential(size=(B,n,n))**2*(rng.random((B,n,n))<.6); F=F+F.swapaxes(1,2)
    else:
        F=np.zeros((B,n,n))
        for _ in range(int(rng.integers(1,4))):
            c=np.argsort(rng.random((B,n)),1); l=int(rng.integers(2,n+1)); w=rng.exponential(size=B)
            for a in range(l): F[np.arange(B),c[:,a],c[:,(a+1)%l]]+=w
    F*=(1-I); m=np.exp(rng.uniform(np.log(1e-4),0,(B,1,1))); P=F/N[:,:,None]; P=P*m/((P.sum(2)*N).sum(1)/N.sum(1)+1e-300)[:,None,None]; P=P-D(P.sum(2))
    J=np.exp(rng.normal(0,rng.choice([.3,1,2]),(B,n))); y=np.linalg.solve(I-P,J[...,None])[...,0]; z=np.linalg.solve(D(d*np.ones((B,n)))-P,y[...,None])[...,0]
    t=(1-rng.uniform(.15,.95,(B,1)))/(y+z).max(1,keepdims=True); y,z,J=y*t,z*t,J*t; x=1-y-z; f=J/x; b=f/y
    ok=(b.max(1)<=6)&(F.sum((1,2))>0)
    A=np.zeros((B,2*n,2*n)); A[:,:n,:n]=D(x*b-f-1)+P; A[:,:n,n:]=-D(f); A[:,n:,:n]=I; A[:,n:,n:]=P-D(d*np.ones((B,n)))
    A,P,y,z,b,d,m,x,f=[q[ok] for q in(A,P,y,z,b,d,m,x,f)]
    if len(A)==0: continue
    un_=np.linalg.eigvals(A).real.max(1)>1e-9
    con=b*(x+y)>=1                        # condition (A)
    c=np.abs(np.linalg.svd(A[:,:n,:n].swapaxes(1,2)+D(f))[2][:,-1,:]); k=z     # left null vector of diag(beta x)-1+P
    bb=np.einsum('bi,bij->bj',c*k,P)/(c*k+1e-300)-(1+d); a=con.all(1); q=(bb<=0).all(1)
    r=m[:,0,0]/d[:,0]
    for i in range(len(A)):
        key=('balanced' if bal else 'circular','all beta>1.2' if b[i].min()>1.2 else 'some beta<=1.2','m<d/4' if r[i]<.25 else 'm<d' if r[i]<1 else 'm<10d' if r[i]<10 else 'm>10d')
        e=res.setdefault(key,[0,0,0,0]); e[0]+=1; e[1]+=int(a[i]); e[2]+=int(a[i]&q[i]); e[3]+=int(un_[i])
        if un_[i]: un.append((round(float(np.linalg.eigvals(A[i]).real.max()),6),n,round(float(1/d[i,0]),1),round(float(m[i,0,0]),4),b[i].round(2).tolist()))
print('networks, (A), (A)&(b), unstable')
for k in sorted(res): print(k,res[k])
un.sort(key=lambda t:-t[0]); print('unstable networks:',len(un),'(growth rate, cities, 1/delta, mean movement rate, beta), worst four:',*un[:4],sep='\n')
