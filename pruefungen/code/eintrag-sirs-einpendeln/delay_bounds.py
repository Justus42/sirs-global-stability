# Numerical example of the entry (section 9): bounds from (6.2) and (6.3), with the best constants C1, C2.
from math import sqrt
def f(B,mu,be,ga,al,de):
    k=mu+ga; R0=B*be/(mu*k); fast=be*ga/(al*k+be)-mu
    I=(B/mu-k/be)/(1+al*k/be+ga/(mu+de)); S=k/be*(1+al*I); R=ga/(mu+de)*I
    G=lambda x:x/(1+al*x); N=B/mu
    C1=1/((1+al*N)*(1+al*I)); C2=al
    # printed after the slash: the two infima on a grid, to confirm C1 and C2
    g=[N*i/200000 for i in range(1,200001)]
    m1=min((G(x)-G(I))/(x-I) for x in g if abs(x-I)>1e-6); m2=min((x/G(x)-I/G(I))/(x-I) for x in g if abs(x-I)>1e-6)
    a=2*C1*C2*k*B/(mu+be*G(N)); d2=a+sqrt(a*a+4*mu*C1*C2*k*B/(mu+be*G(N)))
    print(f"B={B} al={al} de={de}: R0={R0:.2f} fast>{fast:.5f} slow<{d2:.5f} E=({S:.1f},{I:.1f},{R:.1f}) sum={S+I+R:.1f} C1={C1:.3e}/{m1:.3e} C2={C2}/{m2:.4f}")
f(10,.02,.05,.077,.1,.03); f(10,.02,.05,.077,1.1,.003); f(30,.02,.05,.077,1.1,.003)
