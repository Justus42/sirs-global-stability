# annual wave as a curve in (u,r,log T) by pseudo-arclength; Fp=1-tr+det<0 on it <=> fold => second annual wave.
# For each eps: smallest c=g/w with a fold, over R0. Limit system: mode lim (c=inf): u'=rho+K cos-x, x'=e^u-x.
import numpy as np, sys
from numba import njit, prange
@njit(cache=True)
def a3(a,b,c):
    o=np.empty(3); o[0]=a;o[1]=b;o[2]=c; return o
@njit(cache=True)
def flow(z,R,c,eps,T,N,lim):
    # q=(u,r,phi11,phi12,phi21,phi22, d/dT u, d/dT r); time scaled by T.  lim: R=rho, eps=K
    q=np.array([z[0],z[1],1.,0.,0.,1.,0.,0.]); h=1./N
    def f(q,t):
        C=np.cos(2*np.pi*t); e=np.exp(q[0]); o=np.empty(8)
        if lim: a=R+eps*C-q[1]; b=e-q[1]; A,B,D,E=0.,-1.,e,-1.
        else:
            be=R*c*(1+eps*C); a=be*(1-e-q[1])-c; b=c*e-q[1]; A,B,D,E=-be*e,-be,c*e,-1.
        o[0]=T*a;o[1]=T*b
        for k in range(3):
            j=2+k if k<2 else 6; l=4+k if k<2 else 7
            o[j]=T*(A*q[j]+B*q[l]); o[l]=T*(D*q[j]+E*q[l])
        o[6]+=a;o[7]+=b
        return o
    for k in range(N):
        t=k*h
        a=f(q,t); b=f(q+h/2*a,t+h/2); d=f(q+h/2*b,t+h/2); q=q+h/6*(a+2*b+2*d+f(q+h*d,t+h))
    return q
@njit(cache=True)
def branch(R,c,eps,q0,q1,N,ds,lim,nmax):
    # returns min Fp, and T there, number of points, tr/det
    if lim: T0=2*np.pi/np.sqrt(R); z=a3(np.log(R),R,q0); sc=R
    else: T0=2*np.pi/np.sqrt(c*(R-1)); i=(1-1/R)/(1+c); z=a3(np.log(i),c*i,q0); sc=c*i
    S=a3(1.,1./sc,4.)            # scaling for arclength
    out=np.empty((nmax,6)); n=0
    # start: Newton at fixed T with small steps in eps
    for m in range(1,9):
        for it in range(20):
            q=flow(z[:2],R,c,eps*m/8,z[2]*T0,N,lim)
            D0=(q[2]-1)*(q[5]-1)-q[3]*q[4]; f0=q[0]-z[0]; f1=q[1]-z[1]; d=a3(((q[5]-1)*f0-q[3]*f1)/D0,((q[2]-1)*f1-q[4]*f0)/D0,0.)
            z[0]-=d[0]; z[1]-=d[1]
            if abs(d[0])<1e-10: break
        if not np.isfinite(z[0]): return out[:0]
    tan=a3(0.,0.,1.)
    while n<nmax:
        q=flow(z[:2],R,c,eps,z[2]*T0,N,lim)
        if not np.isfinite(q).all(): break
        tr=q[2]+q[5]; det=q[2]*q[5]-q[3]*q[4]
        out[n,0]=z[2];out[n,1]=z[0];out[n,2]=z[1];out[n,3]=1-tr+det;out[n,4]=1+tr+det;out[n,5]=det; n+=1
        if z[2]>q1 or z[2]<q0-0.05: break
        M=np.empty((3,3)); M[0]=a3((q[2]-1)/S[0],q[3]/S[1],q[6]*T0/S[2]); M[1]=a3(q[4]/S[0],(q[5]-1)/S[1],q[7]*T0/S[2])
        M[0]/=np.linalg.norm(M[0]); M[1]/=np.linalg.norm(M[1])
        t=np.cross(M[0],M[1]); t/=np.linalg.norm(t)
        if np.sum(t*tan)<0: t=-t
        tan=t; step=ds; ok=False
        for tries in range(8):
            y=z+step*t/S; ok=False
            for it in range(12):
                q=flow(y[:2],R,c,eps,y[2]*T0,N,lim)
                g=a3(q[0]-y[0],q[1]-y[1],np.sum((y-z)*S*t)-step)
                if not np.isfinite(q).all(): break
                A=np.empty((3,3)); A[0]=a3(q[2]-1,q[3],q[6]*T0); A[1]=a3(q[4],q[5]-1,q[7]*T0); A[2]=t*S
                d=np.linalg.solve(A,g); y=y-d
                if not np.isfinite(y).all() or abs(d[0])>2: break
                if abs(d[0])<1e-10 and abs(d[2])<1e-10: ok=True;break
            if ok: break
            step/=2
        if not ok: break
        z=y
    return out[:n]
@njit(parallel=True,cache=True)
def table(Rs,c,eps,q0,q1,N,ds,lim):
    o=np.empty((len(Rs),4))
    for k in prange(len(Rs)):
        b=branch(Rs[k],c,eps,q0,q1,N,ds,lim,1500)
        if len(b)==0:
            o[k,:]=0.; o[k,0]=9.; continue
        j=np.argmin(b[:,3]/(1-b[:,5])); o[k,0]=b[j,3]/(1-b[j,5]);o[k,1]=b[j,0];o[k,2]=b[-1,0];o[k,3]=b[:,4].min()
    return o
