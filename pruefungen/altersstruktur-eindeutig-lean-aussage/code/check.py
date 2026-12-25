"""Leser-Gegenprobe zur Aussage UniqueTheorem / ExampleTheorem (Gleitkomma, nur Hinweis).
1. D = i - J di/dJ >= 0 in jedem Alter? (Phi_h(J) faellt fuer jede Ansteckungskraft h genau dann.)
   Raten stueckweise konstant, exakt je Stufe ueber Matrixexponential des um die Ableitung erweiterten Systems.
   Positivkontrolle: gamma = 10 delta muss Verletzungen zeigen.
2. slowRates: R0 und Gleichgewichte."""
import numpy as np
from scipy.linalg import expm
from scipy.integrate import quad
rng=np.random.default_rng(1)
def gen(l,g,d):
    # Zustand (s,i,r); Ableitung nach ln J: dA = Ansteckungsteil
    A=np.array([[-l,0,d],[l,-g,0],[0,g,-d]]);dA=np.array([[-l,0,0],[l,0,0],[0,0,0]])
    return np.block([[A,np.zeros((3,3))],[dA,A]])
def minD(stages,sub=6):
    x=np.array([1,0,0,0,0,0.]);m=1.
    for t,l,g,d in stages:
        E=expm(gen(l,g,d)*t/sub)
        for _ in range(sub):
            x=E@x
            if x[1]>1e-9: m=min(m,(x[1]-x[4])/x[1])   # Verhaeltnis D/i
    return m
def search(c,n,hill):
    best=1;worst=None
    def new():
        k=rng.integers(2,8);st=[]
        for _ in range(k):
            d=10**rng.uniform(-2,1);on=rng.random()<.5
            st.append([10**rng.uniform(-2,.7),10**rng.uniform(-3,2) if on else 1e-6,(c*d if rng.random()<.8 else 0),d])
        return st
    for _ in range(n):
        s=new();v=minD(s)
        if v<best:best,worst=v,s
    for _ in range(hill):
        s=[[a*10**rng.normal(0,.15) for a in q] for q in worst]
        for q,w in zip(s,worst): q[2]=c*q[3] if w[2]>0 else 0
        v=minD(s)
        if v<best:best,worst=v,s
    return best
for c in (10,4,2,1): print('gamma/delta =',c,' kleinstes D/i =',f'{search(c,6000,6000):.6f}',flush=True)
# 2. slowRates, B kuerzt sich
b=lambda a:2000. if 20<=a<21 else 1.
rec=lambda a:10*min(a,20)+10*max(a-22,0)
def first(s):
    # exakte Stufen fuer u'=b-gamma u
    u=.1*(1-np.exp(-200));u=u+2000;u=u+1
    return u*np.exp(-10*(s-22))+.1*(1-np.exp(-10*(s-22)))
R0=200/3*quad(lambda s:first(s)*(27-s)/3,24,27,epsabs=1e-13)[0]
surv=24+1.5
print('R0(slowRates) =',R0,' Netto-Reproduktion =',2/51*surv)
def press(J,delta5=True):
    x=np.array([1,0,0.])
    def G(l,g,d): return np.array([[-l,0,d],[l,-g,0],[0,g,-d]])
    dl=(5,5,5,5) if delta5 else (0,0,10,0)
    for t,f,g,d in ((20,1,10,dl[0]),(1,2000,0,dl[1]),(1,1,0,dl[2]),(2,1,10,dl[3])): x=expm(G(f*J,g,d)*t)@x
    n=300;z,w=np.polynomial.legendre.leggauss(40);tot=0
    M=G(J,10,dl[3])
    for zz,ww in zip(z,w):
        t=1.5*(zz+1);tot+=1.5*ww*200/3*(3-t)/3*(expm(M*t)@x)[1]
    return tot
Js=np.logspace(-6,2,1500)
for name,f in (('rates (Kontrolle, 3 erwartet)',False),('slowRates',True)):
    v=np.array([press(J,f)/J-1 for J in Js]);k=np.where(v[:-1]*v[1:]<0)[0]
    print(name,'Nullstellen von Phi(J)=1 bei J ~',Js[k],' Phi faellt ueberall:',bool((np.diff(v)<1e-9).all()))
