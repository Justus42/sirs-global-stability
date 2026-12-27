"""How far does (4) in SATZ.md reach? Floating point on a grid, hint only. For X = R0-1: largest Lambda for which
R = u(s-1)^2/s - a(s) + beta[v a(u)+b(u)] + beta G^2/theta  (after Jensen and Cauchy-Schwarz) stays >= 0 under (Lambda)."""
import numpy as np
a=lambda x:x-1-np.log(x); b=lambda x:np.where(x>0,x*np.log(np.maximum(x,1e-300)),0)-x+1
def mn(X,lam):
    best=(9,)
    for th in (1e-3,.03,.1,.3,1,3,10,30,100,1e3,1e5):
        T=1+th; be=X/T; Dm=lam*T-1
        s=np.r_[np.geomspace(1e-7,.5,50),1-np.geomspace(1e-3,.5,40),1+X*np.geomspace(1e-3,1,50)]
        v=np.r_[0,np.geomspace(1e-3,3,25),np.geomspace(4,1e5,25)]
        S,V=np.meshgrid(s,v,indexing='ij'); G=1-V-(S-1)/be; ok=(G+th>0); S,V,G=S[ok],V[ok],G[ok]
        um=np.maximum((G+th)/Dm,1e-9)
        for f in np.r_[1,1+np.geomspace(1e-2,1,8),np.geomspace(2.3,1e3,22)]:
            U=um*f; R=U*(S-1)**2/S-a(S)+be*(V*a(U)+b(U))+be*G*G/th
            R=R/((S-1)**2+0*S); i=R.argmin()
            if R[i]<best[0]: best=(R[i],th,S[i],U[i],V[i],G[i])
    return best
if __name__=='__main__':
  for X in (.25,.5,1,1.5,2,2.5,3,4,6,10):
    lo,hi=1.0001,1e7
    if mn(X,lo)[0]<-1e-6: print('X',X,'fails already at Lambda = 1'); continue
    for _ in range(26):
        m=(lo*hi)**.5
        if mn(X,m)[0]>=-1e-6: lo=m
        else: hi=m
    print('X',X,'largest Lambda %.4g'%lo,flush=True)
