"""worst case inside the ranges: random start (log/linear), then Nelder-Mead on the growth rate. usage: worst.py SET MATRIX..."""
import sys, zlib
from agespec import *; import mats
from scipy.optimize import minimize
LOG=1; age=np.arange(85)
S={ # ranges of the report, section 2
 "boost": dict(dur=(19.6,29.4,0),imm=(17,66,1),R0=(1.98,19,1),nu=(.66,69,1)),
 "boost12": dict(dur=(19.6,29.4,0),imm=(17,66,1),R0=(12,19,1),nu=(.66,69,1)),
 "pert1": dict(lat=(5.6,10.4,0),dur=(15,29,0),imm=(7,192,1),R0=(1.98,19,1),eta=(.5,1,0)),
 "seirs1": dict(lat=(2,6,0),dur=(7,12,0),imm=(148/365,230/365,0),R0=(1.2,3,0),s=(.5,.8,0),i=(.5,.8,0))}
for k in (2,3,8): S["pert%d"%k]=S["pert1"]
for k in (4,6,8,10,12,15): S["seirs%d"%k]=S["seirs1"]
def mat(n):
    if n=="polymod": return mats.polymod()[0]
    if n=="physical": return mats.polymod(physical=True)[0]
    if n=="random": q=mats.pop("United-Kingdom"); return np.outer(np.ones(85),4745*q)
    if n in mats.ISO: return mats.polymod(n,edges=np.r_[np.arange(0,20,2),np.arange(20,71,5)])[0]
    return mats.mistry(n)
def build(s,p):
    su=i=None
    if s.startswith("boost"): m=sirs(p["dur"],p["imm"],stages=2,boost=p["nu"])
    elif s.startswith("pert"): m=repeat(p["dur"],p["imm"],p["lat"],p["eta"],stages=int(s[4:]))
    else: m=sirs(p["dur"],p["imm"],p["lat"],stages=int(s[5:])); su=np.where(age<2,1,p["s"]); i=np.where(age<2,1,p["i"])
    return m,su,i
SH={"b":(.3,.7,1.1,1.5,2,2.6,3.4),"p":(.3,.7,1.1,1.5,2,2.6,3.4),"s":(2.5,4,5,6,7,8,9,10,11.5)}
def run(s,mn,nr=24,nm=70,verbose=True):
    C=mat(mn); B=S[s]; ks=list(B); sh=[.03+1j*w for w in SH[s[0]]]
    def par(x):
        x=np.clip(x,0,1); return {k:(lo*(hi/lo)**v if l else lo+(hi-lo)*v) for (k,(lo,hi,l)),v in zip(B.items(),x)}
    def f(x,**kw):
        p=par(x); m,su,i=build(s,p); r=solve(m,C,p["R0"],su,i,**(dict(s=3,shifts=sh,k=3)|kw)); e=r["ev"]; e=e[abs(e.imag)>.15]
        return (3. if not r["ok"] or not len(e) else -e.real.max())+np.abs(x-np.clip(x,0,1)).sum(), r
    rng=np.random.default_rng(zlib.crc32((s+mn).encode())); X=rng.uniform(size=(nr,len(ks))); v=[f(x)[0] for x in X]
    x0=X[np.argmin(v)]; sx=np.vstack([x0]+[x0+(.2 if x0[j]<.5 else -.2)*np.eye(len(ks))[j] for j in range(len(ks))])
    r=minimize(lambda x:f(x)[0],x0,method="Nelder-Mead",options=dict(maxfev=nm,initial_simplex=sx))
    c=f(r.x,s=5)[1]; e=c["ev"]; e=e[abs(e.imag)>.15]; z=e[np.argmax(e.real)]
    print(s,mn,"worst %+.4f freq %.2f"%(z.real,abs(z.imag)),{k:round(float(q),3) for k,q in par(r.x).items()},"random starts: best %+.4f, unstable %d of %d"%(-min(v),sum(q<0 for q in v),nr),flush=True)
if __name__=="__main__":
    for mn in sys.argv[2:]: run(sys.argv[1],mn)
