"""One city violating Re P^ >= 0 inside an irreducible network: city 1 = three stages (152, 133, 1,1,1; unstable alone), city 2 = one stage, weak links e."""
import numpy as np
def lead(e):
    W=np.array([[152.,e],[e,.5]]); g=np.array([133.,1.]); T=np.array([3.,1.]); y=np.array([3e-4,1e-6])
    for _ in range(2000000):
        F=W@y; z=F/(g+F*(1+g*T)); d=np.abs(z-y).max(); y=z
        if d<1e-17: break
    x=1-y*(1+g*T); F=W@y   # states: y1,a,b,c,y2,z
    J=np.zeros((6,6)); own=[[0,1,2,3],[4,5]]; iy=[0,4]
    for i in (0,1):
        for s in own[i]: J[iy[i],s]-=F[i]
        for j in (0,1): J[iy[i],iy[j]]+=x[i]*W[i,j]
        J[iy[i],iy[i]]-=g[i]
    J[1,0]=133;J[1,1]=-1;J[2,1]=1;J[2,2]=-1;J[3,2]=1;J[3,3]=-1;J[5,4]=1;J[5,5]=-1
    ev=np.linalg.eigvals(J); return y,ev[ev.real.argmax()],np.abs(np.linalg.eigvals(W/g[:,None])).max()
for e in (0,1e-3,1e-2,1e-1): y,l,R=lead(e); print(f'link {e}: R0 {R:.5f} y* {y} leading eigenvalue {l:.5f}')
# protection certain at first (P=1 on [0,s]) then two exponential stages etc.: min of Re P^
w=np.linspace(1e-3,400,400000)
for name,Ph in {'certain for 0.1, then exponential(1)':lambda l:(1-np.exp(-.1*l)/(1+l))/l,'certain for 0.01, then exponential(1)':lambda l:(1-np.exp(-.01*l)/(1+l))/l,'two stages':lambda l:(1-1/(1+l)**2)/l,'three stages':lambda l:(1-1/(1+l)**3)/l,'exponential':lambda l:1/(1+l)}.items():
    v=Ph(1j*w).real; print(f'{name}: min Re P^ = {v.min():.3e} at w = {w[v.argmin()]:.3g}')
