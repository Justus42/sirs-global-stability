# Eine Stadt, mu=0: S -> E -> I -> R1 -> ... -> Rk -> S. Stabilitaet des Gleichgewichts; natuerliche V-Verallgemeinerung
import numpy as np
rng=np.random.default_rng(3)
def eq(R0,al,ga,dl):               # dl: Liste der k Immunraten
    r=np.array([ga/al,1.0]+[ga/d for d in dl]); y=(1-1/R0)/r.sum(); return 1/R0, r*y, ga*R0
def field(q,be,rates):             # q=(a,y,z1..zk), rates=(al,ga,d1..dk)
    out=rates*q; x=1-q.sum(); inn=np.concatenate(([be*x*q[1]],out[:-1])); return inn-out
def jac(qs,xs,be,rates):
    m=len(qs);J=-np.diag(rates).astype(float)
    for l in range(1,m): J[l,l-1]+=rates[l-1]
    J[0,:]-=be*qs[1]; J[0,1]+=be*xs; return J
for k in (1,2,3,4,6,10,20,40):
    best=(-1e9,)
    for _ in range(12000):
        R0=1+10**rng.uniform(-2,2);al=10**rng.uniform(-3,3);d=10**rng.uniform(-4,2)*k
        dl=np.full(k,d) if rng.random()<.6 else d*10**rng.uniform(-1,1,k)
        xs,qs,be=eq(R0,al,1.0,dl);rates=np.concatenate(([al,1.0],dl))
        ev=np.linalg.eigvals(jac(qs,xs,be,rates)); m=ev.real.max()/abs(ev).max()
        if m>best[0]: best=(m,R0,al,d/k,ev[np.argmax(ev.real)])
    print("k=%d groesster Realteil/|Lambda| = %.3e  bei R0=%.3g alpha/gamma=%.3g mittl. Immundauer*gamma=%.3g"%(k,best[0],best[1],best[2],1/best[3]))
# V' der natuerlichen Verallgemeinerung: Gewicht der Stufe l = Bestand aller infizierten/immunen Stufen davor (+1 fuer y)
def Vp(q,qs,xs,be,rates):
    x=1-q.sum();f=field(q,be,rates);B=rates[0]*qs[0];C=np.cumsum(qs)
    w=np.ones(len(q));w[1:]=C[:-1]; w[1]+=1
    out=rates*q;dx=out[-1]-be*x*q[1]
    # Stufe l: B*w_l*(1-1/r)(r_vor-r) = w_l*(1-1/r)*f_l
    return (1-xs/x)*dx+(1-qs[0]/q[0])*f[0]+((1-qs[1:]/q[1:])*f[1:]*w[1:]).sum(), B
for k in (1,2,3,5,10):
    neg=0;N=0;mx=-1e9;stabil=None
    for _ in range(90000):
        R0=1+10**rng.uniform(-2,2);al=10**rng.uniform(-2,2);dl=10**rng.uniform(-3,1,k)
        xs,qs,be=eq(R0,al,1.0,dl);rates=np.concatenate(([al,1.0],dl))
        if rng.random()<.5: q=qs*np.exp(10**rng.uniform(-2,0)*rng.normal(size=k+2))
        else: q=10**rng.uniform(-3,0,k+2);q/=q.sum()*(1+10**rng.uniform(-3,2))
        if q.sum()>=1: continue
        v,B=Vp(q,qs,xs,be,rates);N+=1;d=((q/qs-1)**2).sum()
        if v/B>1e-9*(1+d):
            neg+=1
            if stabil is None and np.linalg.eigvals(jac(qs,xs,be,rates)).real.max()<0: stabil=True
    print("k=%d: V'>0 in %d von %d Zustaenden%s"%(k,neg,N," (auch bei linear stabilem Gleichgewicht)" if stabil else ""))
# feste Beispiele, 40 Stellen (gamma=1, mu=0, k gleiche Immunstufen, mittlere Immundauer D)
from mpmath import mp,mpf,matrix,eig
mp.dps=40
for k,R0,al,D in ((1,'1.19','0.94','346'),(2,'1.19','0.94','346'),(3,'1.1','1.7','900'),(4,'1.19','0.94','346'),(10,'2.25','0.83','33')):
    R0,al,d=mpf(R0),mpf(al),mpf(k)/mpf(D);m=k+2;rates=[al,mpf(1)]+[d]*k;r=[1/al,mpf(1)]+[1/d]*k;y=(1-1/R0)/sum(r);A=matrix(m,m)
    for l in range(m):
        A[l,l]-=rates[l]
        if l: A[l,l-1]+=rates[l-1]
    for c in range(m): A[0,c]-=R0*y
    A[0,1]+=1
    print("fest: k=%d R0=%s alpha=%s D=%s"%(k,mp.nstr(R0,5),mp.nstr(al,5),D),mp.nstr(max(eig(A)[0],key=lambda q:q.real),8))
