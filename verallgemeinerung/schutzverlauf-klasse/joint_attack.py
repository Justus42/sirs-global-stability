"""Joint attack on (*) for all-or-nothing protection: search over the protection curve AND the epidemic at once.
P piecewise linear on a grid (p_0=1, decreasing, 1+2 sum p_k cos(k th) >= -slack, i.e. Re Phat>=0 for slack 0), pulses of incidence M_i, period n.
Exact for this class (S is linear between pulses). Usage: joint_attack.py n K/n slack runs. slack>0 is the positive control."""
import numpy as np, sys
from scipy.optimize import minimize, linprog
from multiprocessing import Pool
def lnm(a,b): # mean of ln over linear a->b and derivs
    d=b-a; small=np.abs(d)<1e-5*(a+b); d_=np.where(small,1,d)
    v=np.where(small,np.log((a+b)/2),(b*np.log(b)-a*np.log(a))/d_-1)
    va=np.where(small,.5/a,(v-np.log(a))/d_); vb=np.where(small,.5/b,(np.log(b)-v)/d_)
    return v,va,vb
def psi(M,p,n):
    K=len(p)-1; ks=np.arange(K+1)
    # conv C[i]=sum_k p_k M_{i-k}
    idx=(np.arange(n)[:,None]-ks[None])%n; MM=M[idx]      # n x K+1
    Zp=MM@p; Sp=1-Zp; Sm=Sp+M
    if Sp.min()<=1e-12: return None
    Sn=np.roll(Sm,-1)
    v,va,vb=lnm(Sp,Sn); th=np.log(Sm/Sp); T=th.sum()
    val=v.mean()+np.log(T)-np.log(M.sum())
    ms=((Sp+Sn)/2).mean(); q=np.log(ms)-v.mean()
    # dPsi/dSp, dPsi/dSm
    gSp=va/n-1/Sp/T; gSm=np.roll(vb,1)/n+1/Sm/T
    dSp=gSp+gSm # since Sm=Sp+M
    qSp=(1/n/ms)-(va+np.roll(vb,1))/n; qM_=.5/n/ms-np.roll(vb,1)/n
    def back(d,extra): # d wrt Sp, extra wrt M directly
        gp=-(MM*d[:,None]).sum(0); gM=extra.copy(); np.add.at(gM,idx.ravel(),-(d[:,None]*p[None]).ravel()); return gM,gp
    gM,gp=back(dSp,gSm-1/M.sum()); qM,qp=back(qSp,qM_)
    return val,q,gM,gp,qM,qp
def ratio(x,p,n):
    M=np.exp(np.clip(x,-60,20)); r=psi(M,p,n)
    if r is None: return 1e3,np.zeros(n)
    v,q,gM,gp,qM,qp=r; q+=1e-12
    return v/q,(gM/q-v/q**2*qM)*M
def run(a):
    seed,n,K,slack=a; rng=np.random.default_rng(seed); th=np.linspace(0,np.pi,4*K+1)
    C=2*np.cos(np.outer(th,np.arange(1,K+1)))
    A=np.vstack([-C,-np.eye(K)+np.eye(K,k=1)]); b=np.r_[np.full(len(th),1+slack),np.zeros(K)]
    A=np.vstack([A,np.eye(1,K)]); b=np.r_[b,1.]
    # start: random feasible p = LP with random objective
    r=linprog(rng.normal(size=K),A_ub=A,b_ub=b,bounds=(0,1),method='highs'); p=np.r_[1,.5*r.x+.5*np.exp(-np.arange(1,K+1)/rng.uniform(.5,n))]
    x=np.log(rng.random(n)**rng.choice([1,4]))
    M=np.exp(x); S=1-M[(np.arange(n)[:,None]-np.arange(K+1))%n]@p; x+=np.log(rng.choice([.1,.5,.9,.99])/(1-S.min()))
    rad=.3; f=ratio(x,p,n)[0]; last=f
    for it in range(60):
        o=minimize(ratio,x,args=(p,n),jac=True,method='L-BFGS-B',options=dict(maxiter=60)); x=o.x; f=o.fun
        v,q,gM,gp,qM,qp=psi(np.exp(x),p,n); g=(gp/q-v/q**2*qp)[1:]
        lo=np.maximum(0,p[1:]-rad); hi=np.minimum(1,p[1:]+rad)
        if not np.isfinite(g).all(): break
        l=linprog(g/np.abs(g).max(),A_ub=A,b_ub=b,bounds=list(zip(lo,hi)),method='highs')
        if l.x is None: break
        d=l.x-p[1:]; ok=False
        for s in (1,.5,.2,.05,.01):
            pn=np.r_[1,p[1:]+s*d]; fn=ratio(x,pn,n)[0]
            if fn<f-1e-9: p=pn; ok=True; break
        if not ok: rad*=.3
        if rad<1e-4: break
    r=psi(np.exp(x),p,n)
    if r is None: return 9.,9.,0.,seed,n,K,x,p
    return r[0]/(r[1]+1e-12),r[0],r[1],seed,n,K,np.exp(x),p
if __name__=='__main__':
    import warnings; warnings.filterwarnings('ignore')
    n,mult,slack=int(sys.argv[1]),float(sys.argv[2]),float(sys.argv[3]); cnt=int(sys.argv[4])
    with Pool(4) as P: R=P.map(run,[(s,n,int(mult*n),slack) for s in range(cnt)],chunksize=1)
    print('Psi<-1e-9 count',sum(r[1]<-1e-9 for r in R),'of',len(R)); R=[r for r in R if r[2]>1e-6] or R; R.sort(key=lambda r:r[0])
    print(n,mult,slack,'ratios',np.round([r[0] for r in R[:8]],4),'median',np.median([r[0] for r in R]))
    r=R[0]; np.set_printoptions(precision=4,suppress=True,linewidth=150); print('Psi,q',r[1:3]); print('M',r[6]); print('p',r[7])
