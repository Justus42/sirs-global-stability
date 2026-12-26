"""Numerical checks for BEWEIS.md, sections 4 and 5. No error bounds. Needs mpmath."""
import mpmath as mp, random
mp.mp.dps=60
def step(v,lam,w,g,x):
    A=mp.matrix([[-lam,0,w],[lam,-g,0],[0,g,-w]]); return mp.expm(A*x)*v
def run(J,st,gw=None):
    v=mp.matrix([1,0,0]); out=[]
    for b,x,g,w in st: v=step(v,J*b,w,g,x); out.append(v.copy())
    return out
# (1) i2<k i1 whenever g>= (sqrt w0+sqrt F)^2 , random step profiles with one gamma0, delta0
random.seed(1); mp.mp.dps=30; worst=0
for n in range(400):
    F=mp.mpf(10)**random.uniform(-2,2); w0=mp.mpf(10)**random.uniform(-2,2); g0=(mp.sqrt(F)+mp.sqrt(w0))**2
    k=mp.mpf(1)+mp.mpf(10)**random.uniform(-2,1)
    st=[(F/k*mp.mpf(10)**random.choice([0,0,random.uniform(-4,0)]),mp.mpf(10)**random.uniform(-3,1)/g0,g0*random.choice([1,1,random.uniform(1,50)]),w0*random.choice([1,1,random.random()])) for _ in range(random.randint(2,8))]
    a=run(1,st); c=run(k,st)
    worst=max([worst]+[c[j][1]/(k*a[j][1]) for j in range(len(st))])
print('max of i2/(k i1) - 1 (must be negative):',mp.nstr(worst-1,5))
# (2) rates of `sharp` with g/w = 13: three equilibria need Phi2/Phi1 > 1, and R0 - 1 tends to 0
mp.mp.dps=60; w=mp.mpf(2); g=26*w/2
for t in (1,2,4,8):
    e=mp.mpf('.0005')*w*mp.exp(-w*t); st=[(w,mp.mpf('.3')/w,g,w),(1000*w,mp.mpf('.01')/w,g,w),(e,mp.mpf(t),g,w)]
    i1=run(1,st)[-1][1]; i2=run(2,st)[-1][1]/2; A=0
    for b,x,_,_ in st: A=A*mp.exp(-g*x)+b*(1-mp.exp(-g*x))/g
    print('t',t,'Phi2/Phi1-1',mp.nstr(i2/i1-1,5),' R0-1 (level Phi1..Phi2)',mp.nstr(A/i2-1,5),mp.nstr(A/i1-1,5))
