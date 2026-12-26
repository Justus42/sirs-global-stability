"""Second annual wave: all fixed points of the period map at one parameter set (fold.py curve, then scipy DOP853)."""
import numpy as np
from fold import branch
from bist import newton
np.seterr(all="ignore")
for c,R,eps,q in ((290.,1.27,.01,1.175),(500.,1.25,.005,1.14),(1000.,1.2,.0025,1.13),(2000.,1.2,.001,1.09)):
    b=branch(R,c,eps,.9,1.4,400,.01,False,3000); T=q*2*np.pi/np.sqrt(c*(R-1))
    k=np.where((b[1:,0]-q)*(b[:-1,0]-q)<=0)[0]
    print(f"g/w={c} R0={R} eps={eps} eps*g/w={eps*c:.2f} T*w={T:.5f}: {len(k)} annual waves")
    for j in k:
        z,m,res=newton(b[j,1:3].copy(),c,R,eps,T); print("   i(0)=%.8g r(0)=%.8g |multipliers|=%s %s residual=%.0e"%(np.exp(z[0]),z[1],abs(m).round(3),"stable" if abs(m).max()<1 else "unstable",res),flush=True)
