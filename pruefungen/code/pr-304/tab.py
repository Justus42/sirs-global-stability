import numpy as np, sys
from fold import table, branch
mode=sys.argv[1]
def bis(eps,lo,hi,Rs,q0,q1,col,ds,it=9):
    lo,hi=np.log(lo/eps),np.log(hi/eps); best=None
    for _ in range(it):
        m=(lo+hi)/2; o=table(Rs,np.exp(m),eps,q0,q1,300,ds,False); j=np.argmin(o[:,col])
        if o[j,col]<0: hi=m; best=(Rs[j],o[j,1])
        else: lo=m
    return np.exp(hi),best
if mode=="fold":
    Rs=1+np.exp(np.linspace(np.log(.1),np.log(.6),12))
    for eps in (.0003,.001,.003,.005,.01,.012,.015,.02):
        c,b=bis(eps,.5,5,Rs,.9,1.4,0,.012); print(f"eps={eps}: second annual wave from c={c:.0f}, eps*c={eps*c:.2f} at R0={b[0]:.3f}, T/T0={b[1]:.3f}",flush=True)
if mode=="pd":
    for eps,Rm in ((.01,.012),(.02,.023),(.05,.052),(.1,.09),(.2,.15),(.3,.19),(.5,.25),(1.,.34)):
        Rs=1+Rm*np.exp(np.linspace(-1.2,1.2,12))
        c,b=bis(eps,2,15,Rs,.45,.85,3,.03); print(f"eps={eps}: 2-year rhythm from c={c:.1f}, eps*c={eps*c:.2f} at R0={b[0]:.3f}",flush=True)
if mode=="lim":
    rh=np.exp(np.linspace(np.log(8),np.log(3e4),36))
    for K in (2.9,2.5,2.,1.5,1.,.7,.5):
        o=table(rh,1.,K,.98,1.25 if K>1.2 else 1.12,200,.006,True); b=o[:,0]<0
        r=rh[b].min() if b.any() else np.nan; print(f"limit K={K}: two annual waves for rho>={r:.1f}, all larger too: {b[rh>=r].all()}, K*rho^(1/4)={K*r**.25:.2f} (theory 4.30)",flush=True)
