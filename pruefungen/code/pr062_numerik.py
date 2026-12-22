"""Prüfung von PR 62, eigene Rechnungen (Teil 1 in Brüchen, Rest Gleitkomma). Nur ein Hinweis, kein Beleg.
1. Drei Stufen: Gleichgewicht exakt, Jacobi-Matrix, charakteristisches Polynom exakt, Eigenwerte.
2. V' direkt aus den Differentialgleichungen, zufällige Netze, zwei Stufen; Kontrolle mit falschem Gewicht.
3. Zwei Stufen, mu > 0, eine Stadt: V' mit naheliegenden Gewichten von G(x) (Aussage unter „Offen“).
"""
from fractions import Fraction as F
import numpy as np
b,g=F(152),F(133); y=F(1,3200); z=F(133,3200); x=1-y-3*z
assert (b*x*y-g*y, g*y-z)==(0,0); print("x* =",x,"R0 =",b/g)
# Koordinaten y,z1,z2,z3
J=[[b*x-g-b*y,-b*y,-b*y,-b*y],[g,-1,0,0],[0,1,-1,0],[0,0,1,-1]]
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
M=[[F(int(i==j)) for j in range(4)] for i in range(4)]; c=[F(1)]
for k in range(1,5):                      # Faddejew-Leverrier
    AM=mul(J,M); ck=-sum(AM[i][i] for i in range(4))/k; c.append(ck)
    M=[[AM[i][j]+(ck if i==j else 0) for j in range(4)] for i in range(4)]
print("400 * Polynom:",[str(400*t) for t in c]); a1,a2,a3,a4=c[1:]
print("Hurwitz H =",a1*a2*a3-a3**2-a1**2*a4,"(negativ = instabil)")
print("Eigenwerte:",np.roots([float(t) for t in c]))
rng=np.random.default_rng(62)
def G1(e,q): return 1-e/q
def run(nets,wx_factor):
    bad=tot=0; worst=-np.inf
    for _ in range(nets):
        n=rng.integers(1,6); X=rng.dirichlet(10**rng.uniform(-2,1,4),n).T+1e-6; X/=X.sum(0)
        xe,ye,z1,z2=X; gam=10**rng.uniform(-2,2,n); d1=gam*ye/z1; d2=gam*ye/z2
        W=rng.uniform(0,1,(n,n))*(rng.random((n,n))<.6)
        for i in range(n): W[i,(i+1)%n]+=.05     # Ring, also irreduzibel
        W*= (gam*ye/xe/(W@ye))[:,None]           # macht (xe,ye,z1,z2) zum Gleichgewicht
        B=xe[:,None]*W*ye                        # c aus c^T (diag(Zeilensumme)-B)=0
        L=np.diag(B.sum(1))-B; c=np.abs(np.linalg.svd(L.T)[2][-1])
        k=400; p=10**rng.uniform(-6,0,(k,4,n)); near=rng.random(k)<.3
        p[near]=X*(1+rng.normal(0,.02,(near.sum(),4,n))); p/=p.sum(1,keepdims=True)
        x_,y_,u,v=p[:,0],p[:,1],p[:,2],p[:,3]; f=x_*(y_@W.T)
        rx,ry,ru,rv=d2*v-f,f-gam*y_,gam*y_-d1*u,d1*u-d2*v
        m=z1+z2
        T=np.stack([wx_factor*m/(ye+m)*G1(xe,x_)*rx,G1(ye,y_)*ry,ye*z1/m*G1(z1,u)*ru,z1*G1(z2,v)*rv])
        Vd=(c*T.sum(0)).sum(1); sc=(c*np.abs(T).sum(0)).sum(1)
        r=Vd/sc; bad+=(r>1e-9).sum(); tot+=k; worst=max(worst,r.max())
    return bad,tot,worst
print("V' > 0, Gewicht aus dem Satz:",run(1500,1.0)); print("Kontrolle, Gewicht x mal 1.5:",run(1500,1.5)); print("Kontrolle, mal 0.6:",run(1500,.6))
def births(kind,mu_on,sets=1500):
    bad=0
    for _ in range(sets):
        g,d1,d2=10**rng.uniform(-2,2,3); mu=10**rng.uniform(-2,1) if mu_on else 0.
        k1=g/(d1+mu); k2=k1*d1/(d2+mu); ye=rng.uniform(.01,.99)/(1+k1+k2)
        z1,z2=k1*ye,k2*ye; xe=1-ye-z1-z2; be=(g+mu)/xe; m=z1+z2
        w={"M/(Y+M)":m/(ye+m),"1":1.,"M/(X+M)":m/(xe+m)}[kind]
        p=rng.dirichlet([.5]*4,1500)+1e-9; p/=p.sum(1,keepdims=True); x_,y_,u,v=p.T
        f=be*x_*y_; T=[w*G1(xe,x_)*(mu*(1-x_)+d2*v-f),G1(ye,y_)*(f-(g+mu)*y_),ye*z1/m*G1(z1,u)*(g*y_-(d1+mu)*u),z1*G1(z2,v)*(d1*u-(d2+mu)*v)]
        bad+=(sum(T)>1e-9*sum(map(abs,T))).sum()
    return bad
for k in ["M/(Y+M)","1","M/(X+M)"]: print("eine Stadt, Gewicht",k,": V'>0 bei mu>0:",births(k,1)," bei mu=0:",births(k,0))
