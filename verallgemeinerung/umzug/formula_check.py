"""Satz 1: V' computed directly from the model against the closed formula, 4,000 random networks with 1 to 5 cities, 200 states each,
arbitrary contact networks and movement patterns, different rates in every city. Then: V' > 0 anywhere although (a) and (b) hold?
Control: random weights c instead of the balancing weights must break the formula."""
import numpy as np, sys
from numpy.linalg import solve, svd
h=lambda r:r-1-np.log(r); e=lambda u:u*np.log(u)-u+1
def net(rng,n,loc):
    N=np.exp(rng.normal(0,1,n)); g=np.exp(rng.normal(0,.7,n)); d=np.exp(rng.uniform(-6,1,n))
    # movement generator with stationary distribution N: sum of random cycles + symmetric part
    F=np.zeros((n,n)); sc=np.exp(rng.uniform(-6,2))
    for _ in range(4):
        c=rng.permutation(n)[:rng.integers(2,n+1)] if n>1 else []
        w=rng.exponential()*sc
        for a,b in zip(c,np.roll(c,1)): F[a,b]+=w
    if n>1: np.fill_diagonal(F,0)
    P=F/N[:,None]; P=P-np.diag(P.sum(1))
    J=np.exp(rng.normal(0,1.5,n)); y=solve(np.diag(g)-P,J); z=solve(np.diag(d)-P,g*y); t=rng.uniform(.02,.98)/(y+z).max()
    y*=t;z*=t;J=J*t;x=1-y-z
    th=np.eye(n) if loc else rng.exponential(size=(n,n))*(rng.random((n,n))<.7)+1e-3
    if not loc and rng.random()<.5: th=th+np.eye(n)*3
    th/=th.sum(1,keepdims=True); W=(J/x)[:,None]*th/y[None]
    return N,g,d,P,x,y,z,W,J
def weights(P,x,y,g,W):
    A=x[:,None]*W-np.diag(g)+P           # A y = 0
    c=np.abs(svd(A.T)[2][-1]); return c
def cond(P,x,y,z,g,d,W,c):
    k=d*z/g; a=(c@P)/c-np.diag(W)*y; b=((c*k)@P)/(c*k)-(g+d)
    return a,b
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); mx=0; cnt=[0]*4; worst=-9; viol=0; ctl=many=0
    for it in range(4000):
        n=rng.integers(1,6); loc=rng.random()<.5; N,g,d,P,x,y,z,W,J=net(rng,n,loc)
        c=weights(P,x,y,g,W); 
        if n>1 and c.min()<1e-9: continue
        k=d*z/g; R=d*z; a,b=cond(P,x,y,z,g,d,W,c); ok=(a.max()<=0) and (b.max()<=0)
        cnt[(a.max()<=0)*2+(b.max()<=0)]+=1
        S=rng.dirichlet(np.ones(3)*np.exp(rng.uniform(-2,2)),size=(200,n))
        near=np.stack([x,y,z],-1); q=rng.random((200,1,1))**2; S=np.where(rng.random((200,1,1))<.5,S,near*(1-q)+q*S); S=np.maximum(S,1e-14)
        X,Y,Z=S[...,0],S[...,1],S[...,2]
        f=Y@W.T; dx=d*Z-X*f+X@P.T; dy=X*f-g*Y+Y@P.T; dz=g*Y-d*Z+Z@P.T
        s,v,u=X/x,Y/y,Z/z
        def both(c):
            V1=(c*((1-1/s)*dx+(1-1/v)*dy+k*np.log(u)*dz)).sum(1)
            F=P-np.diag(np.diag(P))
            def D(uj,ui): return e(uj)-e(ui)-np.log(ui)*(uj-ui)
            r=lambda q,p:q[:,None,:]/p[:,:,None]
            T=-(c*R*((1-X)*h(u/s)+(1-x)*e(u)+x*e(s))).sum(1)
            T-=np.einsum('i,ij,bij->b',c,x[:,None]*W*y,h(r(v,v)*s[:,:,None]))
            T-=np.einsum('i,ij,bij->b',c,F*y,h(r(v,v)))+np.einsum('i,ij,bij->b',c,F*x,h(r(s,s)))
            T-=np.einsum('i,ij,bij->b',c*k,F*z,D(u[:,None,:],u[:,:,None]))
            T+=(x*(c@P)*h(s)).sum(1)+((z*((c*k)@P)-c*k*(P@z))*e(u)).sum(1)
            return V1,T
        V1,T=both(c)
        err=np.abs(V1-T)/(1e-300+np.abs(V1)+np.abs(T)+c.max()); mx=max(mx,err.max())
        if n>1: V0,T0=both(rng.uniform(.5,2,n)); ctl+=(np.abs(V0-T0)>1e-6*(np.abs(V0)+np.abs(T0))).any(); many+=1
        if ok: worst=max(worst,(V1/(np.abs(V1)+c.sum()*1e-9)).max()); viol+=(V1>1e-10*c.sum()).sum()
    print('max rel error of formula',mx,'| nets neither/b only/a only/both',cnt,'| states with V1>0 when both hold:',viol,'| control, random weights: formula fails in %d of %d networks'%(ctl,many))
