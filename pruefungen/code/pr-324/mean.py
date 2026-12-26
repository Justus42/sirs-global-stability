"""Does gamma(a) <= 2 delta(a) at every age imply that immunity lasts on average at most twice as long as the infection?
Follow one person infected at age a0 (no deaths before omega). Exact integrals for piecewise constant rates."""
from math import exp
def stay(rates, a, w):
    """expected time until the event, cut at age w, and list of (age, prob density) by cells"""
    t=0.; p=1.; x=a
    for (lo,hi,g) in rates:
        lo=max(lo,a)
        if hi<=lo: continue
        L=hi-lo
        if g>0: t+=p*(1-exp(-g*L))/g; p*=exp(-g*L)
        else: t+=p*L
    return t,p
W=70.
for name,early,late in (("rates 10/5 up to age 20, then 0",(10.,5.),(0.,0.)),("rates 10/5 up to age 20, then 0.02/0.01",(10.,5.),(.02,.01))):
    g=[(0,20,early[0]),(20,W,late[0])]; d=[(0,20,early[1]),(20,W,late[1])]
    for a0 in (10.,19.5,19.7,19.9):
        inf,_=stay(g,a0,W)
        # immunity: average over the age of recovery
        n=200000; num=0.; tot=0.; p=1.; h=(W-a0)/n
        for i in range(n):
            a=a0+(i+.5)*h; r=early[0] if a<20 else late[0]
            q=p*(1-exp(-r*h)); p*=exp(-r*h)
            if q>1e-14: num+=q*stay(d,a,W)[0]; tot+=q
        print(f"{name}; infected at {a0}: infection {inf:.3f} y, immunity {num/tot:.3f} y (given recovery), ratio {num/tot/inf:.2f}")
