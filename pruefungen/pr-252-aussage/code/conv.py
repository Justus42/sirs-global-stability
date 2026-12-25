"""End to end in the original equations: random networks (3 cities), every city newly Covered (nu, gamma, mR > 0,
mR <= mA, mR <= mI, often with equality), p random. (1) R0 before and after conversion and change of units.
(2) time evolution from two random starts: same limit?  (3) R0 < 1 with deltaI = 0: extinction?"""
import numpy as np
from scipy.integrate import solve_ivp
rng=np.random.default_rng(11); n=3
def x0(q):
    al,ka,ga,de,nu,mu,p,dA,dY,dZ=q
    return mu*(de+mu+dZ-p*(mu+dZ))/(mu*(de+mu+dZ)+nu*(mu+dZ))
def R0(q,WA,WI):
    al,ka,ga,de,nu,mu,p,dA,dY,dZ=q; r=al+ka+mu+dA
    return max(abs(np.linalg.eigvals(x0(q)[:,None]*(WA/r+WI*al/(r*(ga+mu+dY))))))
def draw(I0=False):
    while 1:
        al,ka,ga,de,nu,mu,dZ=np.exp(rng.uniform(-2.5,2.5,(7,n))); p=rng.choice([0,.5,1,rng.random()],n)
        if I0: ga=0*ga
        dA=dZ+rng.choice([0,1],n)*rng.random(n)*3; dY=dZ+rng.choice([0,1],n)*rng.random(n)*3
        s=ka*(ga+dY)+al*ga
        if I0 or np.all((ka*(al+ka+dA)<=s)|(ka*(de+dZ)<=s)): return np.array([al,ka,ga,de,nu,mu,p,dA,dY,dZ])
def conv(q,WA,WI):
    al,ka,ga,de,nu,mu,p,dA,dY,dZ=q; b=nu+de+dZ; f=2*nu*dZ/(b+np.sqrt(b*b-4*nu*dZ)); k=de/(de+dZ-f)
    B=mu*(1-p)+k*mu*p; L=B/(mu+f)
    return np.array([al,k*ka,k*ga,de+dZ-f,nu-f,mu+f,k*mu*p/B,dA-f+(1-k)*ka,dY-f+(1-k)*ga,0*dZ]),WA*L,WI*L
def sim(q,WA,WI,u0,T):
    al,ka,ga,de,nu,mu,p,dA,dY,dZ=q
    def F(t,u):
        x,a,y,z=u.reshape(4,n); J=x*(WA@a+WI@y)
        return np.concatenate([mu*(1-p)-J-(mu+nu)*x+de*z,J-(al+ka+mu+dA)*a,al*a-(ga+mu+dY)*y,mu*p+ka*a+ga*y+nu*x-(de+mu+dZ)*z])
    return solve_ivp(F,(0,T),u0,method='LSODA',rtol=1e-9,atol=1e-13).y[:,-1]
e=0;mn=9
for _ in range(20000):
    q=draw(); WA,WI=rng.random((2,n,n)); a=R0(q,WA,WI); q2,A2,I2=conv(q,WA,WI); e=max(e,abs(R0(q2,A2,I2)/a-1)); mn=min(mn,q2.min())
print('R0 after/before, worst relative difference',e,' smallest new rate',mn)
for name,I0,R in (('R0=3',0,3.),('R0=1.05',0,1.05),('R0=0.95, deltaI=0',1,.95)):
    w=0;m=9;mx=0
    for _ in range(25):
        q=draw(I0); WA,WI=rng.random((2,n,n))**4; s=R/R0(q,WA,WI); WA=WA*s;WI=WI*s
        T=600/ min(q[5].min(),.3); E=[sim(q,WA,WI,rng.random(4*n)*rng.choice([.01,1,5]),T) for _ in range(2)]
        w=max(w,abs(E[0]-E[1]).max()); m=min(m,min(x[n:3*n].sum() for x in E)); mx=max(mx,max(x[n:3*n].sum() for x in E))
    print(name,'25 networks, 2 starts: largest difference of end states %.2g; infected at the end between %.2g and %.2g'%(w,m,mx))
