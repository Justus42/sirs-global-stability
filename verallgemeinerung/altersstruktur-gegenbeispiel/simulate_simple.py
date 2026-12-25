"""Simulation of the simple example (floating point, a hint, no proof): total weight 100, linear decline of survival on [24,27].
Prints for each start the minimum and maximum of J over windows of 60 time units starting at t = 0, 100, 300, 539."""
import numpy as np
def expm(A):
    nr=np.abs(A).sum(-1).max(); m=max(0,int(np.ceil(np.log2(max(nr,1e-9))))+1)
    A=A/2.0**m; I=np.eye(3); X=I+A/9
    for j in range(8,0,-1): X=I+A@X/j
    for _ in range(m): X=X@X
    return X
d=.05; PH=[(20,1,10,0),(1,2000,0,0),(1,1,0,10),(5,1,10,0)]; n=540
idx=np.concatenate([np.full(round(p[0]/d),k) for k,p in enumerate(PH)]); age=(np.arange(n)+.5)*d
H=np.where(age>24,200/3*(27-age)/3,0); b=np.array([p[1] for p in PH],float); g=np.array([p[2] for p in PH],float); w=np.array([p[3] for p in PH],float)
def step(v,J):
    A=np.zeros((4,3,3)); A[:,0,0]=-J*b;A[:,1,0]=J*b;A[:,1,1]=-g;A[:,2,1]=g;A[:,2,2]=-w;A[:,0,2]=w
    return np.einsum('nij,nj->ni',expm(A*d)[idx],v)
for J0,prof in ((.0013,1),(.0053,1),(.0056,1),(.63,1),(8.,0)):
    v=np.zeros((n,3)); v[:,0]=1
    if prof:
        for k in range(n-1): 
            x=np.zeros((n,3)); x[k]=v[k]; v[k+1]=step(x,J0)[k]
    J=J0; T=[]
    for t in range(int(600/d)):
        y=step(v,J); F=d*(H*(v[:,1]+y[:,1])/2).sum(); v[1:]=y[:-1]; v[0]=(1,0,0); J=F if t*d>(0 if prof else 2) else J0; T.append(J)
    T=np.array(T); print(J0,[ (float('%.3g'%T[int(a/d):int((a+60)/d)].min()),float('%.3g'%T[int(a/d):int((a+60)/d)].max())) for a in (0,100,300,539)],flush=True)
