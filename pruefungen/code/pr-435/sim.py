# discrete simulation: numbers y, z_i by their equations, F from a short pulse of infectivity. Hint only.
import numpy as np
rng=np.random.default_rng(5)
def sim(c,m,w,g,R,t0,wd,Tend,fixed=None,dt=None):
    w=np.array(w,float);g=np.array(g,float);k=c+m
    T=1/k+(c/k*w/(g+m)).sum() if fixed is None else fixed
    dt=dt or wd/20; n=int(Tend/dt); a=int(t0/dt); b=int((t0+wd)/dt); lam=R/((b-a)*dt)
    j=np.zeros(n); J0=(1-1/R)/T; pre=np.full(n+b+1,J0*.6); cs=None
    y=.6*J0/k; z=.6*J0*c*w/k/(g+m); S=np.zeros(n)
    hist=np.concatenate([np.full(max(b, int((fixed or 0)/dt))+1,.6*J0),np.zeros(n)]); off=len(hist)-n
    win=hist[off-b:off-a].sum(); fw=hist[off-int((fixed or 0)/dt):off].sum()
    for i in range(n):
        s=1-y-z.sum() if fixed is None else 1-fw*dt
        F=lam*win*dt; q=s*F; S[i]=s
        hist[off+i]=q
        win+=hist[off+i-a]-hist[off+i-b]
        if fixed is None:
            yn=y+dt*(q-k*y); z=z+dt*(c*w*y-(g+m)*z); y=yn
        else: fw+=q-hist[off+i-int(fixed/dt)]
    return S,T
def amp(S,R): 
    L=len(S)//10; return [round(float(np.ptp(S[i*L:(i+1)*L])*R),4) for i in (0,4,9)]
S,T=sim(1,0,[1],[1],3,.1,.5,300,fixed=5); print('control, fixed protection, swings:',amp(S,3))
bad=0
for _ in range(14):
    R=rng.uniform(1.5,10); n=rng.integers(1,4); w=rng.dirichlet(np.ones(n+1))[:n]; g=np.exp(rng.uniform(-4,1,n)); m=rng.choice([0,.01])
    if m>0: g[0]=0
    k=1+m; T=1/k+(w/k/(g+m)).sum(); cond=max((1/k+1/(g+m))/T-1)*(R-1)
    if cond>9: continue
    S,_=sim(1,m,w,g,R,rng.uniform(.2,2),.3,60*max(T,3)); print(f'R0={R:.2f} cond={cond:.2f}',amp(S,R),'S_end*R0=',round(float(S[-1]*R),4))
