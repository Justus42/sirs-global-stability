"""Largest local threshold over T/mu and R0 in {2,3,5}. About a minute."""
import numpy as np
from local import *
from concurrent.futures import ProcessPoolExecutor
def sup(p): a,T,R0=p; return p,largest(unstable,a,T,R0)
if __name__=='__main__':
    jobs=[(a,T,R) for a in (1,4,10) for T in (10,15,20,30,50,100,200) for R in (2,3,5)]
    with ProcessPoolExecutor(3) as ex: r=list(ex.map(sup,jobs))
    for a in (1,4,10):
        for lo in (10,50,100): 
            v=max(((c,p) for p,c in r if p[0]==a and p[1]>=lo and c==c)); print(f'shape {a}, T/mu>={lo}, R0 in 2,3,5: largest threshold {100*v[0]:.0f}% at T/mu={v[1][1]}, R0={v[1][2]}')
