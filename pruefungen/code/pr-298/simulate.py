"""nonlinear simulation on the reviewer's age discretisation (RK4), from an outbreak in a fully susceptible population"""
import sys,time
from agespec import *; import mats
from worst import mat
def sim(mod,C,R0,years,dt=.01,s=4,sub=1,sus=None,inf=None,seed=1e-4,i_state=1):
    K=C*(1 if sus is None else sus[:,None])*(1 if inf is None else inf[None])
    a=Age(mod,85,1.,s,sub); K=K*(R0/a.r0(K)); D1=a.D[:,1:]; D0=a.D[:,:1]
    n=a.ne; m=a.m; x=np.zeros((n,s,m)); x[:,:,0]=1-seed; x[:,:,i_state]=seed
    A,B=a.A.T,a.B.T; W=np.einsum("s,m->sm",a.w,a.c)
    def f(x):
        P=np.tensordot(x,W,((1,2),(0,1))).reshape(85,sub).sum(1); l=np.repeat(K@P,sub)
        left=np.concatenate([a.x0[None],x[:-1,-1]])
        return -np.matmul(D1,x)-D0[None]*left[:,None,:]+x@A+l[:,None,None]*(x@B), P.mean()
    out=np.empty(int(years/dt))
    for t in range(len(out)):
        k1,p=f(x); k2,_=f(x+dt/2*k1); k3,_=f(x+dt/2*k2); k4,_=f(x+dt*k3); x=x+dt/6*(k1+2*k2+2*k3+k4); out[t]=p
    return out
def swing(o,dt,ts,win=30): return " ".join("%d y: %.2e"%(t,np.ptp(q:=o[int((t-win)/dt):int(t/dt)])/q.mean()) for t in ts)
if __name__=="__main__":
    C=mat("polymod"); t0=time.time(); j=sys.argv[1]
    if j=="a": o=sim(sirs(19.6,17,stages=2,boost=5),C,6,500); print("R0 6 nu 5 (steady state -0.0018):",swing(o,.01,(100,200,300,400,500)),time.time()-t0)
    if j=="a2": o=sim(sirs(19.6,17,stages=2,boost=5),C,6,250,sub=2,dt=.005); print("same, finer:",swing(o,.005,(100,200,250)),time.time()-t0)
    if j=="b": o=sim(sirs(19.6471,17.0112,stages=2,boost=4.8592),C,4.3933,400); print("R0 4.39 nu 4.86:",swing(o,.01,(100,200,300,400))); q=o[-10000:]; u=np.flatnonzero((q[1:]>q.mean())&(q[:-1]<=q.mean())); print("period %.2f peak/mean %.2f trough/mean %.3f"%(np.diff(u).mean()*.01,q.max()/q.mean(),q.min()/q.mean()),time.time()-t0)
    if j=="c":
        from cases import prof
        s,i=prof(2); C=mat("physical"); o=sim(sirs(15,30,8),C,2.43,400,sus=s,inf=i); q=o[-10000:]; print("pertussis F=2 physical R0 2.43 imm 30:",swing(o,.01,(100,200,300,400)),"peak/mean %.2f trough/mean %.3f"%(q.max()/q.mean(),q.min()/q.mean()),time.time()-t0)
