"""Local search (floating point, a hint only): balanced traffic, infection only at home, n >= 3 cities, immunity T.

Maximises Re(lambda)/|lambda| of the leading eigenvalue; started near the exact example B2500.
Usage: search_balanced.py SEED CITIES   (stops after about 95 s, so the output depends on the machine)
"""
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]))
def lead(p,d,n=3,full=False):
    # p: logs of the city sizes, of the flows between pairs of cities, and of y*; balanced by construction
    iu=[(i,j) for i in range(n) for j in range(i)]
    N=np.exp(p[:n]); q=np.exp(p[n:n+len(iu)]); y=np.exp(p[n+len(iu):])
    P=np.zeros((n,n))
    for (i,j),v in zip(iu,q): P[i,j]=v/N[i]; P[j,i]=v/N[j]
    P-=np.diag(P.sum(1))
    z=np.linalg.solve(d*np.eye(n)-P,y); x=1-y-z
    f=(y-P@y)/x
    if x.min()<=1e-3 or f.min()<=0: return (9,)*1 if not full else None
    b=f/y
    D=np.diag; I=np.eye(n)
    A=np.block([[P-D(f)-d*I, -D(b*x)-d*I],[D(f), D(b*x)-I+P]])
    ev=np.linalg.eigvals(A); k=np.argmax(ev.real/abs(ev))
    if full: return ev[k],b,-np.diag(P),y,x
    return (-(ev[k].real/abs(ev[k])),)
def f(p,d):
    if np.any(abs(p)>40): return 9
    try: return lead(p,d)[0]
    except Exception: return 9
import time; t0=time.time(); n=int(sys.argv[2]); m=n*(n-1)//2
def g(p,d):
    if np.any(abs(p)>45): return 9
    try: return lead(p,d,n)[0]
    except Exception: return 9
def start():
    while True:
        N=np.r_[.715,.284,.0012,np.exp(rng.uniform(-8,0,n-3))]; fl=np.full(m,1e-15); fl[0]=.00415; fl[2]=.004
        fl[3:]=np.exp(rng.uniform(-16,-6,m-3)); y=np.r_[7.6e-6,2.42e-6,1.67e-4,np.exp(rng.uniform(-13,-8,n-3))]
        p=np.log(np.r_[N,fl,y])
        if g(p,1/2000)<9: return p
best={}
while time.time()-t0<95:
    q=start()
    for T in (2000,1500,1250,1000):
        for _ in range(2):
            o=minimize(g,q,args=(1/T,),method='Nelder-Mead',options=dict(maxiter=3000,maxfev=3000,xatol=1e-6,fatol=1e-8,adaptive=True)); q=o.x
        if o.fun<best.get(T,(9,))[0]: best[T]=(o.fun,o.x)
for T in best: L=lead(best[T][1],1/T,n,True); print(n,T,'%.5f'%-best[T][0],'equal cities %.5f'%-np.sqrt(1/T/(1+1/T)),L[1].round(3))
