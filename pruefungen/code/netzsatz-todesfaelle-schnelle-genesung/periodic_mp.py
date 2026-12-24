"""Recomputes the smallest scores of periodic.py with 50 digits and Gauss-Legendre quadrature. usage: seed batches mode"""
import sys,io,contextlib,numpy as np,mpmath as mp
src=open('periodic.py').read(); buf=io.StringIO()
with contextlib.redirect_stdout(buf): exec(compile(src,'periodic','exec'))
P,var=best[1],best[2]; mp.mp.dps=50; E=lambda q:mp.exp(mp.mpf(float(np.clip(q,-12,12))))
al,ka,ga,de,da,dy,x7,mu,l,T=[E(q) for q in P[:10]]; et=nu=mp.mpf(0)
if mode=='D' and var==1: et=x7
if mode=='D' and var==2 or mode=='open': nu=x7
mx=mu
if mode=='ctl': da=dy=mp.mpf(0); mx=mu+x7
r,rh,e=al+ka+da+mu,ga+dy+mu,de+et+mu; a0=1/r; y0=al*a0/rh; z0=(ka*a0+ga*y0+nu*l)/e; Lam=(mx+nu)*l+1-de*z0
phi=[mp.exp(mp.mpf(float(np.clip(q,-14,8)))) for q in P[10:13]]; d=[mp.exp(mp.mpf(float(q-max(P[13:16])))) for q in P[13:16]]; d=[q/sum(d)*T for q in d]
A=[mp.matrix([[-(mx+nu)-f/l,0,0,de*z0/l,Lam/l],[f,-r,0,0,0],[0,rh,-rh,0,0],[nu*l/z0,ka*a0/z0,ga*y0/z0,-e,0],[0]*5]) for f in phi]
for i in range(3): A[i][1,0]=phi[i]/l*l/a0
def ex(M,t):
    X=M*t; n=max(0,int(mp.ceil(mp.log(mp.mnorm(X,1)+1,2)))+6); X=X/mp.mpf(2)**n; S=mp.eye(5); Q=mp.eye(5)
    for k in range(1,22): Q=Q*X/k; S+=Q
    for _ in range(n): S=S*S
    return S
G=[ex(A[i],d[i]) for i in range(3)]; M=G[2]*G[1]*G[0]
st=mp.lu_solve(mp.eye(4)-M[:4,:4],M[:4,4]); v=mp.matrix(list(st)+[1]); h=lambda q:q-1-mp.log(q); he=mp.mpf(0)
xs,ws=np.polynomial.legendre.leggauss(10)
for i in range(3):
    g=[0]+list(np.geomspace(1e-9,1,28)); 
    for a_,b_ in zip(g,g[1:]):
        for x,w in zip(xs,ws): 
            t=(a_+b_)/2+(b_-a_)/2*x; he+=w*(b_-a_)/2*d[i]*h((ex(A[i],d[i]*t)*v)[1])
    v=G[i]*v
hp=sum(h(f)*q for f,q in zip(phi,d))
print(mode,'seed',seed if 'seed' in globals() else sys.argv[1],'double %.3e'%best[0],'| 50 digits: score',mp.nstr((hp-he)/(hp+he),6),'mean h(phi)',mp.nstr(hp/T,6),'mean h(e)',mp.nstr(he/T,6),'smallest state',mp.nstr(min(st),3))
