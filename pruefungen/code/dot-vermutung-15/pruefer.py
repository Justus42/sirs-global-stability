from fractions import Fraction as F
import sympy as S
import random, math
from collections import Counter
s,e,v,q,j,L,gamma,mu,nu,alpha,da,di,ba,bi,x,a,i,z,p,D = S.symbols('s e v q j L gamma mu nu alpha da di ba bi x a i z p D', positive=True)
J=x*(ba*a+bi*i)
fs=[mu-J-(mu+nu)*x+gamma*z,J-(alpha+da+mu)*a,alpha*a-(di+mu)*i,da*a+di*i+nu*x-(gamma+mu)*z]
assert S.expand(sum(fs)-mu*(1-x-a-i-z))==0
r=alpha+da+mu; t=di+mu; h=gamma+mu; eff=ba+alpha*bi/t
xs=r/eff
aa=((h+nu)*(h/(h+nu)-xs))/(r+gamma*(1+alpha/t))
ii=alpha*aa/t; zz=(da*aa+di*ii+nu*xs)/h
for f in fs+[x+a+i+z-1]:
    assert S.factor(f.subs({x:xs,a:aa,i:ii,z:zz}, simultaneous=True))==0
print('Exakt: Summenbilanz, 4 Gleichgewichtsbedingungen, Normierung.')
assert F(403,51)*F(6,11)*F(50,151)==F(40300,28237)
print('Beispiel R0 =',F(40300,28237),'Randfall R*=0:', [F(1,4),F(3,8),F(3,8),0])
Jnorm=s*((1-q)*e+q*v)
der=(1-1/e)*(Jnorm-e)+q*(1-1/v)*(e-v)+p*(1-D-Jnorm)
f0=e*((s-1)-s*p)-(s-1)+p*(1-D)
f1=v*((s-1)-s*p)+2-s*v/e-e/v+p*(1-D)
assert S.factor(der-(1-q)*f0-q*f1)==0
der2=(1-1/s)*(j*(1-Jnorm)+L*(1-s))+j*(1-1/e)*(Jnorm-e)+j*q*(1-1/v)*(e-v)
target=-L*(s-1)**2/s-j*((1-q)*(s-1)**2/s+q*(1/s+s*v/e+e/v-3))
assert S.factor(der2-target)==0
print('Exakt: beide gain-Ausdrücke und Ableitung lebenslange Immunität.')
B,A,m,delta,X,Z,V=S.symbols('B A m delta X Z V', positive=True)
k=1-B; N=A-delta; b=B/(A+m); w=b*A
store=Z**2/2+b*Z*V+b*(N-k)*V**2/(2*m)
dt=S.diff(store,Z)*(B*V+(N-k)*X-(k+delta)*Z)+S.diff(store,V)*(-m*(X+Z+V))
supply=-Z*(N*X-delta*Z-(1-w)*(X+Z))+w*(N-1)/A*V**2
assert S.factor(dt+supply)==0
print('Exakt: QuickFast-Speicherableitung.')
rng=random.Random(128); counts=Counter(); worst=-1.0; violations=0
def cap(K,c,s):
    return max((s-1)/max(s,1/(K*(abs(c)+2)+1)),K*(c*(s-1)-2))
for n in range(120000):
    k=rng.random(); g=1+10**rng.uniform(-1.5,1.5)
    al=g*(1-k)/(g-1); m=al+g; r=al+k; B=1-k
    delta=10**rng.uniform(-2,3); nu=10**rng.uniform(-2,2) if n%2 else rng.random()
    P=10**rng.uniform(-2,2); A=nu+delta; L=(1+delta)/(A*P)
    s=rng.uniform(0,1+P) if n%3 else 1+rng.uniform(-.01,.01)*min(1,P)
    e=10**rng.uniform(-2,2); v=10**rng.uniform(-2,2); u=s-1
    M=(g*e+al*v)/m; x=L*u; z=1-M-x; V=v-1; D=A*x+delta*(M-1); theta=u/P
    if nu>=1:
        w=B*A/(A+m); a=delta*(nu-1)/A
        if math.sqrt(1+P)<=a+.5:
            tag='fast-u'; psi=u; K=delta/(nu*L)
        elif P<=1:
            tag='fast-low'; psi=u/max(s,1); K=delta/(nu*L)
        else:
            tag='fast-disc'; d=nu*L; K=2/(1+d)*delta**2/(delta+1-w)
            psi=cap(2/(1+d),d+(1-w)*A*L/(delta+1-w),s)
        F0=F1=K*(-z*(nu*x-delta*z-(1-w)*(x+z))+w*(nu-1)/A*V**2)
    else:
        left=delta*(m*(1-nu)+A*B)**2
        right=A*(m*(1-nu)*(m-B)+A*B*(m+k+delta))
        T=r*(1+delta)/A
        if left<=right:
            d=0
            if P<=1: tag='tilt-low'; K=P; psi=u/max(s,1)
            else: tag='tilt-high'; K=2/(1+1/P); psi=cap(K,1/P,s)
        elif P<=1 or (P<=7/6 and T<=12) or (P<=4/3 and T<=6):
            tag='small'; psi=0; y=(r-nu)/g
            assert T-y>0
            U=r*L*u+e-1
            F0=u*(e-1) # no epsilon: weaker test, equality expected
            F1=u*V+(U**2+(2*y-1)*U*V+(T+(T-2)*y)*V**2)/(r*L*(T-y))
            K=None
        else:
            d=.5 if P>4/3 else 4/9 if P>7/6 else 7/18
            tag='tilt-far-'+str(d); K=P*P/((1+P)*(P-d)); psi=cap(K,(1-d)/P,s)
        if K is not None:
            assert left <= (1+d)*right*(1+1e-10)
            F0=F1=K*(D-theta)*(D+d*theta)
    f0=e*(u-s*psi)-u+psi*(1-D); f1=v*(u-s*psi)+2-s*v/e-e/v+psi*(1-D)
    counts[tag]+=1
    rel=max((f0-F0)/(1+abs(f0)+abs(F0)),(f1-F1)/(1+abs(f1)+abs(F1)))
    worst=max(worst,rel)
    if rel>1e-8: violations+=1
print('Stichprobe, keine Zertifizierung:',dict(sorted(counts.items())))
print('Verletzungen relative Toleranz 1e-8:',violations,'max Residuum:',worst)
assert not violations
