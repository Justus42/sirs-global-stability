"""Independent check with polynomial roots (integer shapes)."""
import numpy as np
from numpy.polynomial import polynomial as P
def maxre(ki,kd,G,R0):
    # h=1+F(1-f)/z-(1-a)/z, a=A^-ki, f=a*B^-kd ; multiply z*A^ki*B^kd
    F=(R0-1)/(1+G)
    A=P.polypow([1,1/ki],ki); B=P.polypow([1,G/kd],kd); AB=P.polymul(A,B)
    p=P.polyadd(P.polymul([F-1,1],AB),P.polysub(B,[F]))
    return p
from mpmath import mp,polyroots
mp.dps=40
def unst(ki,kd,G,R0):
    r=polyroots([mp.mpf(float(c)) for c in maxre(ki,kd,G,R0)[::-1]],maxsteps=400,extraprec=400)
    r=[x for x in r if abs(x)>1e-12]
    return max(float(x.real) for x in r)
for ki,G,R0 in ((4,200,1.3),(4,100,1.3),(1,200,1.3),(4,200,1.5),(1,100,1.1),(1,200,3)):
    print(ki,G,R0,[(kd,f'{unst(ki,kd,G,R0):+.1e}') for kd in (2,3,4,5,6,8,10,14,20,24,30)])
