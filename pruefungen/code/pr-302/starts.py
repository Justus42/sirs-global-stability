"""Starts from all of B (floating point, a hint, not a proof): do any fail to reach Gamma? usage: starts.py EXAMPLE N T"""
import os, sys, subprocess, numpy as np
from model import tudor
ex,n,T=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]);rng=np.random.default_rng(100+ex)
c,L,Q,E=tudor(ex);c=np.array(c,float);L=np.array(L,float);Q=[(r,a,b,float(k)) for r,a,b,k in Q];Ef=np.array(E,float)
gam={1:[1.40678103950111,1.56183484546445,1.52115779621108,.979326852928321,1.03376368452908],2:[1.37939303488455,1.5208476660496,1.4833981045047,.982474230312436,1.03203926842059]}[ex]
def unif(n):
    a=rng.dirichlet([1,1,1],(3,n));return np.vstack([a[:,:,0],a[:,:,1]])/Ef[:,None]
S={}
S["uniform in B"]=unif(n)
b=unif(n);b[3:]*=10**rng.uniform(-12,-2,(3,n));S["hardly any infection (I factor 1e-12..1e-2)"]=b
b=unif(n);b[:3]*=10**rng.uniform(-6,0,(3,n));S["few susceptible"]=b
b=unif(n);z=rng.integers(0,3,n);b[3:]=0;b[3+z,np.arange(n)]=10**rng.uniform(-6,-1,n)/Ef[3+z];S["infection in one group only"]=b
S["within 0.1 % of E"]=1+1e-3*rng.uniform(-1,1,(6,n))
A=L.copy()
for r,a,b_,k in Q:A[r,a]+=k;A[r,b_]+=k
ev,V=np.linalg.eig(A);st=[k for k in range(6) if ev[k].real<0]
d=np.array([sum((V[:,k]*(rng.normal()+1j*rng.normal())).real for k in st) for _ in range(n)]).T;S["E + 5 % along its stable directions"]=1+.05*d/abs(d).max(0)
# control: E itself and one start with no infection must NOT reach Gamma
ctl=np.vstack([np.ones(6),np.r_[1.2,1.1,1.3,0,0,0]]).T
Y=np.hstack(list(S.values())+[ctl])
inp=" ".join(repr(float(x)) for x in [*c,*L.ravel(),len(Q),*[v for q in Q for v in q],*gam,T,2e-4,Y.shape[1],*Y.T.ravel()])
o=np.array([[float(x) for x in l.split()] for l in subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), "starts")],input=inp,text=True,capture_output=True).stdout.strip().split("\n")])
print(f"example {ex}, T = {T}: distance to Gamma at the last upward crossing, amplitude and minimum of I3/I3* in the last 2 units")
for i,k in enumerate(S):
    x=o[i*n:(i+1)*n];full=(x[:,1]>.99*o[:n,1].max()).sum();print(f"  {k}: {n} starts, distance max {x[:,0].max():.1e}, amplitude min {x[:,1].min():.4f} max {x[:,1].max():.4f}, min I3 {x[:,2].min():.4f}, full amplitude (99 %) {full}")
print("  controls (E; no infection): amplitude",o[-2:,1],"min I3",o[-2:,2])
