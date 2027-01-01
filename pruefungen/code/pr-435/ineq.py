# random and adversarial check of `mixture` (pointwise inequality), written from the statement in Key.lean
import numpy as np
rng=np.random.default_rng(1)
def gap(p,r,u,b,v,K=9,K2=9):
    th=(p*r).sum(); k=3/(3+b)-3/20; H=lambda x:k*(x-1)+3/20*(1-1/x)
    G=(p*r*(u-1)).sum(); m=(1-p.sum())*v+(p*u).sum(); s=1+b*(1-v-G)
    if not(s>0 and s-1<=K): return None
    gain=1e-3*min(np.log(s)-1+1/s,s-1-np.log(s))
    return np.log(s)-m*(1-1/s)-(b*(p*H(u)*(v-u)).sum()+b*(p*r*(u-1)*(v-u)).sum()-b*G*(v-m))-gain
def run(X,lim,N=400000):
    worst=9;cnt=0
    for _ in range(N):
        n=rng.integers(1,4); p=rng.dirichlet(np.ones(n+1)*rng.choice([.2,1]))[:n]; r=np.exp(rng.uniform(-3,6,n))
        x=rng.uniform(0,X) if rng.random()<.5 else X; b=x/(1+(p*r).sum())
        if (b*r>b*(p*r).sum()+lim).any(): continue
        u=np.exp(rng.normal(0,rng.choice([.1,1,2]),n)); v=np.exp(rng.normal(0,rng.choice([.1,1,3])))
        # often choose v so that s lies in the range
        if rng.random()<.7:
            s=rng.uniform(0,1+x); G=(p*r*(u-1)).sum(); v=1-G-(s-1)/b
            if v<=0: continue
        g=gap(p,r,u,b,v,X)
        if g is None: continue
        cnt+=1; worst=min(worst,g)
    return cnt,worst
print('X<=9, bound 9 :',run(9,9))
print('control, bound 200:',run(9,200))
