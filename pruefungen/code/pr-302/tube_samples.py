"""Samples of the tube N_0 against statements (a) and (b) of BEWEIS.md, Section 4 (floating point, a hint, not a proof).
usage: tube_samples.py EXAMPLE DIRECTORY_WITH_tube1.json"""
import json
import sys

import numpy as np

ex=int(sys.argv[1]); rng=np.random.default_rng(100+ex)
from model import tudor
c,L,Q,E=tudor(ex);c=np.array(c,float);L=np.array(L,float);Q=[(r,a,b,float(k)) for r,a,b,k in Q];Ef=np.array(E,float)
def f(y):
    d=c[:,None]+L@y
    for r,a,b,k in Q:d[r]+=k*y[a]*y[b]
    return d
tb=json.load(open(f'{sys.argv[2]}/tube{ex}.json'))
l=np.array(tb['l']);C=np.array(tb['c']);IDX=[0,1,3,4]
pol=lambda n,u:np.polyval(C[n][::-1],u)
def tube(u,w):
    z=np.zeros((6,len(u)))
    for n,i in enumerate(IDX): z[i]=pol(n,u)+w[n]
    z[2]=1+(u-sum(l[i]*(z[i]-(i<3)) for i in IDX))/l[2]
    y=z.copy();y[3:]=np.exp(z[3:]);return y
def uw(y):
    z=y.copy();z[3:]=np.log(y[3:])
    u=sum(l[i]*(z[i]-(i<3)) for i in range(5));return u,np.array([z[i]-pol(n,u) for n,i in enumerate(IDX)])
def rk(y,h):
    a=f(y);b=f(y+h/2*a);d=f(y+h/2*b);e=f(y+h*d);return y+h/6*(a+2*b+2*d+e)
def run(y,T,h,rec):
    """vectorised RK4; returns per start list of upward crossings of y6=1 (state by secant+RK refine)"""
    n=y.shape[1];cr=[[] for _ in range(n)];lo=np.full(n,np.inf);hi=np.zeros(n)
    N=int(T/h)
    for s in range(N):
        z=rk(y,h)
        up=(y[5]<1)&(z[5]>=1)
        if up.any():
            j=np.where(up)[0];yy=y[:,j];th=(1-yy[5])/(z[5,j]-yy[5])*h
            for _ in range(4):
                q=rk(yy,th);th=th-(q[5]-1)/f(q)[5]
            q=rk(yy,th)
            for m,k in enumerate(j):cr[k].append((s*h+th[m],q[:,m]))
        y=z
        if s*h>rec: lo=np.minimum(lo,y[5]);hi=np.maximum(hi,y[5])
    return y,cr,lo,hi
h=2e-4
# (a),(b): tube including its corners
R=np.array([.02,.02,.04,.04]);m=4000
u=np.r_[rng.uniform(.25,2,m-400),np.full(200,.25),np.full(200,2.)]
w=rng.uniform(-1,1,(4,m))*R[:,None];cor=rng.random(m)<.5;w[:,cor]=np.sign(w[:,cor])*R[:,None]
y=tube(u,w);f6=f(y)[5]
print("ex",ex,"tube: f6 min on N_0",f6.min(),"S+I max",max((y[i]*Ef[i]+y[3+i]*Ef[3+i]).max() for i in range(3)),"y min",y.min())
_,cr,_,_=run(y,.36,h,9)
t1=np.array([[q for q in a if q[0]>.02][0][0] for a in cr]);p=np.array([[q for q in a if q[0]>.02][0][1] for a in cr]).T
u1,w1=uw(p);print(" return time",t1.min(),t1.max()," |w'| max",abs(w1).max(1)," u' range",u1.min(),u1.max())
b=u<=.97;print(" u<=.97: min(u'-u)",(u1-u)[b].min(),"max u'",u1[b].max());b=u>=1.03;print(" u>=1.03: min(u-u')",(u-u1)[b].min(),"min u'",u1[b].min());b=abs(u-1)<.03;print(" middle u' in",u1[b].min(),u1[b].max())
