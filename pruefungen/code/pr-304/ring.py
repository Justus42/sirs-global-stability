# Theorem 2, direct: full linear monodromy of the pulsed ring (no wave ansatz).  m cities, T=m*D, double precision.
import numpy as np
def ring(c,z,k1,k2,D,m):
    L=lambda d: np.array([[np.exp(-c*d),0],[c/(c-1)*(np.exp(-d)-np.exp(-c*d)),np.exp(-d)]])
    A=L(D/2)                    # half steps: pulses at phases 0,k1 D,(k1+k2)D; source phase t0=(k1+k2+1/2)D -> use half grid, 2m cities
    ph=[0,2*k1,2*(k1+k2)]; t0=2*(k1+k2)+1; n=2*m; zz=dict(zip(ph,z))
    x=np.zeros(2)
    for _ in range(40):
        for q in range(n):
            if q in zz: x[0]+=(1-x.sum())*(1-np.exp(-zz[q]))
            x=A@x
    st=[]
    for q in range(n):          # state right after pulse at phase q / before
        b=x.copy()
        if q in zz: x[0]+=(1-x.sum())*(1-np.exp(-zz[q]))
        st.append((b,x.copy())); x=A@x
    # city k has phase (q+k) mod n; sources read before pulses (source has no pulse then)
    M=np.eye(2*n)
    for q in range(n):
        N=M.copy()
        for k in range(n):
            p=(q+k)%n
            if p in zz:
                b=st[p][0]; s=1-b.sum(); e=np.exp(-zz[p]); src=(k+t0-p)%n
                N[2*k]=M[2*k]-(1-e)*(M[2*k]+M[2*k+1])+s*zz[p]*e*M[2*src]/st[t0][0][0]
        M=N
        for k in range(n): M[2*k:2*k+2]=A@M[2*k:2*k+2]
    return max(abs(np.linalg.eigvals(M)))
def gain(c,z,a):
    i=r=j=h=0.; o=None
    for zz,d in zip(z,(a[0],a[1],0)):
        s=1-i-r;p=j+h;e=np.exp(-zz);p=e*(p+s*zz);i+=s*(1-e);j=p-h
        f=np.exp(-d);g=np.exp(-c*d);K=c/(c-1)*(f-g);r=r*f+i*K;i*=g;h=h*f+j*K;j*=g
    return j/i
from scipy.optimize import minimize
for c in (2.,3.,4.,6.,10.):
    b=(0,)
    for k1 in range(1,5):
        for k2 in range(4,26):
            r=minimize(lambda y:-gain(c,np.exp(np.clip(y,-9,3.2)),(k1*.3,k2*.3)),(0,2.5,-5),method="Nelder-Mead",options=dict(maxiter=2000,xatol=1e-7,fatol=1e-13))
            if -r.fun>b[0]: b=(-r.fun,k1,k2,np.exp(np.clip(r.x,-9,3.2)))
    print("g/w",c,"gain-1 %.3e"%(b[0]-1),b[1:],"largest multiplier over one period, 100 cities, T=15/w: %.6f"%ring(c,b[3],b[1],b[2],.3,50),flush=True)
