"""Insert ONE extra city of any kind (random search + Nelder-Mead over its rates) into the ring at the fold:
prints Delta n (pairs) per inserted city, position (0 before M, 1 after M), and (a,F,B,r,e1,e2). It pays off only below -0.5.
usage: insert.py seed vaccination(0|1)   (after sens.py)"""
import sys
sys.path.insert(0, '../../verallgemeinerung/ohne-ordnung/gegenbeispiel')
import numpy as np, wave as wv, time
from scipy.optimize import minimize
seed=int(sys.argv[1]); vac=int(sys.argv[2]); T0=time.time()
d=np.load('fold.npz'); l=d['l']; y=d['y']; N=len(l); n,m,c=(float(d[k]) for k in 'nmc'); G=wv.Grid(N,.5,float(d['rho'])); assert np.abs(G.t-d['t']).max()<1e-9
A=G.ev(G.t+1/n); lv,lo,J,pm,pc=wv.limit_pair(G,l,m,c); phi=np.exp(l); vM=np.exp(lv)
dn=-(1/n**2)*(G.D@l); den=y@dn
Bi=np.linalg.inv(G.D+np.diag(c*vM)); R=Bi@np.full(N,c); JC=np.eye(N)-Bi*(c*vM*R)/R[:,None]
yC=JC.T@(A.T@y)            # weight for a change of ln(input of C)
I=np.eye(N)
def X(f,q):
    a,F,B,r,e1,e2=q; e=e1+e2
    M=np.block([[G.D+np.diag(a+F*f),0*I,-B*I],[-r*np.diag(f),G.D+r*I,0*I],[-e2*I,-e1*I,G.D+e*I]])
    s=np.linalg.solve(M,np.r_[np.full(N,a+F-B),np.zeros(2*N)]); return s[N:2*N]
def qof(z):   # a,F,r,e free; B e1 = s1 e F , B e2 = s2 e a
    a,F,r,e=np.exp(np.clip(z[:4],-12,14)); s1=1/(1+np.exp(-z[4])); s2=vac/(1+np.exp(-z[5]))
    B=s1*F+s2*a; return a,F,B,r,s1*e*F/B,s2*e*a/B
def gain(z,pos):
    q=qof(z); 
    if pos==0: return -(y@(X(phi,q)/phi-1))/den/n     # Delta n per inserted city, before M
    return -(yC@(X(vM,q)/vM-1))/den/n
if seed==0:
    big=np.log([1e5,1e8])
    v=np.linalg.solve(G.D+np.diag(m/phi),np.full(N,m)); print('insert M: before M',-(y@(v/phi-1))/den/n); v=np.linalg.solve(G.D+np.diag(m/vM),np.full(N,m)); print('insert M after M',-(yC@(v/vM-1))/den/n)
    for f,w,nm in ((phi,y,'before M'),(vM,yC,'after M')):
        R=np.linalg.solve(G.D+np.diag(c*f),np.full(N,c)); print('insert C',nm,-(w@(R-1))/den/n)
rng=np.random.default_rng(seed); best=[]
while time.time()-T0<50:
    pos=rng.integers(2); zs=[np.r_[rng.uniform(-4,11,4),rng.normal(0,4,2)] for _ in range(12)]
    vals=[gain(z,pos) for z in zs]; z=zs[int(np.argmin(vals))]
    o=minimize(gain,z,args=(pos,),method='Nelder-Mead',options=dict(maxfev=250,xatol=1e-2,fatol=1e-3)); best.append((o.fun,pos,np.array(qof(o.x)).round(4)))
best.sort(key=lambda t:t[0]); 
for b in best[:4]: print(b[0],b[1],b[2])
