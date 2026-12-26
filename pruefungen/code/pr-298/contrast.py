"""own search: extra susceptibility / infectiousness by age within a factor F, R0 >= Rmin. usage: MATRIX imm F Rmin seed [dur [Rmax]]"""
import sys,time
from agespec import *; import mats
from worst import mat
from scipy.optimize import minimize
E=np.array([0,1,2,3,4,5,7,10,15,20,40]); cl=np.searchsorted(E,np.arange(85),side="right")-1; M=len(E)
mn,imm,F,Rmin,seed=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5])
dur=float(sys.argv[6]) if len(sys.argv)>6 else 15; Rmax=float(sys.argv[7]) if len(sys.argv)>7 else 19
C=mat(mn); mod=sirs(dur,imm,8); L=np.log(F); A3=Age(mod,85,1.,3,1); st=dict(lam=None,w=None)
def val(x,sh,s=3,k=3):
    a=A3 if s==3 else Age(mod,85,1.,s,1)
    K=np.exp(x[:M])[cl][:,None]*C*np.exp(x[M:2*M])[cl][None]; K=K*(np.exp(x[-1])/a.r0(K))
    lam,X,ok=a.steady(K,st["lam"])
    if not ok: lam,X,ok=a.steady(K)
    e=a.spectrum(K,lam,X,sh,k); e=e[abs(e.imag)>.15]
    return (e[np.argmax(e.real)] if ok and len(e) else -3+0j),lam
wide=[.05+1j*w for w in(.4,.8,1.2,1.6,2.1,2.7,3.4)]
def fg(x):
    z,lam=val(x,wide); st["lam"]=lam; g=np.zeros(len(x))
    for i in range(len(x)):
        y=x.copy(); h=1e-4 if y[i]<hi[i]-1e-4 else -1e-4; y[i]+=h; g[i]=(val(y,[z+.01])[0].real-z.real)/h
    return -z.real,-g
rng=np.random.default_rng(seed)
su,inf=np.zeros(M),np.zeros(M)
if seed==0: su[:2]=L; inf[2:4]=L
else: su,inf=rng.choice([0,L],M),rng.choice([0,L],M)
hi=np.r_[np.full(2*M,L),np.log(Rmax)]
x=np.r_[su,inf,np.log(np.clip(max(Rmin*1.1,2.2),Rmin,Rmax))]
r=minimize(fg,x,jac=True,method="L-BFGS-B",bounds=[(0,L)]*(2*M)+[(np.log(Rmin),np.log(Rmax))],options=dict(maxiter=14,maxfun=18))
st["lam"]=None; z,_=val(r.x,wide,5,3)
print(mn,"imm",imm,"dur",dur,"F",F,"Rmin",Rmin,"seed",seed,"-> %+.4f / %.2f"%(z.real,abs(z.imag)),"R0 %.2f"%np.exp(r.x[-1]),"sus",np.exp(r.x[:M]).round(1).tolist(),"inf",np.exp(r.x[M:2*M]).round(1).tolist(),flush=True)
