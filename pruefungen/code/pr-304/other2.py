# the unsettled sets of other.py with 100 times longer settling; plus targeted scan near T0/T=1.6
import numpy as np
from other import scan
for eps,K,Rlo,Rhi in ((.1,3.8,.05,.15),(.02,2.95,.01,.3),(.05,2.95,.01,.3),(.1,2.95,.01,.3),(.2,2.95,.01,.5),(.5,2.95,.01,1.),(.01,2.7,.01,.3)):
    g=np.random.default_rng(3); n=60; Rs=1+np.exp(g.uniform(np.log(Rlo),np.log(Rhi),n)); qs=g.uniform(.45,.85,n)
    o=scan(eps,K/eps,Rs,qs,g.uniform(-5,2.5,(n,4)),np.exp(g.uniform(-2,.6,(n,4))),12,400)
    sp=np.ptp(o[:,:,:,0],axis=2); ends=np.abs(o[:,:,-1,0]-o[:,:1,-1,0]).max(1)
    print(f"eps={eps} eps*g/w={K}: not annual {(sp.max(1)>1e-3).sum()} of {n} (max spread {sp.max():.1e}), two annual {((ends>1e-3)&(sp.max(1)<1e-3)).sum()}",flush=True)
