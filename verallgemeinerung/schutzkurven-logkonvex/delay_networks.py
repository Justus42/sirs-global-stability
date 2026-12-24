"""Networks with memory: P has a piecewise constant hazard of loss that never rises (not a mixture of exponentials), direct simulation with true delays.
P^*y is split into segments S_j' = P(a_j) y(t-a_j) - P(a_{j+1}) y(t-a_{j+1}) - h_j S_j.  Second order predictor-corrector, all networks at once.
Usage: delay_networks.py kind count seed horizon ; kind 'falling' (2-4 pieces), 'stretched' (P close to exp(-(t/s)^k), k<1, 12 pieces), 'control' (sure protection first, then constant hazard)."""
import sys,numpy as np
kind,B,seed,hor=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]); rng=np.random.default_rng(seed); n=3; dt=.05; M=8000
g=np.exp(rng.uniform(-.7,.7,(B,n))); J={'falling':4,'stretched':12,'control':2}[kind]
hz=np.zeros((B,n,J)); D=np.zeros((B,n,J+1),int)            # segment j = [D_j, D_{j+1}) steps, last one infinite
for b in range(B):
    for i in range(n):
        T=np.exp(rng.uniform(np.log(3),np.log(150)))
        if kind=='falling':
            h=np.sort(np.exp(rng.uniform(np.log(.05),np.log(30),J)))[::-1]/T; k=np.sort(rng.integers(1,min(M,int(4*T/dt)),J-1))
        elif kind=='stretched':
            q=rng.uniform(.25,.9); e=np.unique(np.r_[0,np.geomspace(1,M-1,J-1).astype(int)]); e=np.r_[e,M-1+np.arange(J+1)][:J]; H=(np.r_[e,2*M]*dt/T)**q; h=np.diff(H)/np.diff(np.r_[e,2*M])/dt; k=e[1:]
        else: T=rng.uniform(25,100); h=np.array([0,5/T]); k=np.array([int(T/dt)])
        hz[b,i]=h; D[b,i,1:J]=k
L=np.diff(D[:,:,:J],axis=2); P=np.ones((B,n,J+1)); P[:,:,1:J]=np.exp(-np.cumsum(hz[:,:,:-1]*L*dt,axis=2)); P[:,:,J]=0
seg=np.where(hz>0,(P[:,:,:J]-P[:,:,1:])/np.where(hz>0,hz,1),0)
for j in range(J-1): z=hz[:,:,j]==0; seg[:,:,j][z]=(P[:,:,j]*L[:,:,j]*dt)[z]
seg[:,:,J-1]=P[:,:,J-1]/hz[:,:,J-1]; Tm=seg.sum(2)
W=np.exp(rng.uniform(-4,1,(B,n,n)))*(rng.random((B,n,n))<.6)+np.exp(rng.uniform(-6,0,(B,1,1)))*np.roll(np.eye(n),1,0)
if kind=='control': W=W*.02+np.eye(n)
R=np.abs(np.linalg.eigvals(W/g[:,:,None])).max(1); R0=1+np.exp(rng.uniform(-1.5,1.6,B)) if kind!='control' else rng.uniform(1.5,3,B); W*=(R0/R)[:,None,None]
h0=rng.uniform(0,.95,(B,n))/(g*Tm); buf=np.repeat(h0[:,:,None],M+1,2)   # past: constant level h0, then a jump to y(0)
y=np.minimum(10**rng.uniform(-12,-1,(B,1))*10**rng.uniform(-1,0,(B,n)),.04); S=h0[:,:,None]*seg
eh=np.exp(-hz*dt); eg=np.exp(-g*dt); bi=np.arange(B)[:,None,None]; ii=np.arange(n)[None,:,None]; buf[:,:,0]=y; Dd=D[:,:,1:J]
F=lambda y:np.einsum('bij,bj->bi',W,y)
steps=int(hor/dt); win=steps//10; lo=np.full((3,B,n),np.inf); hi=np.zeros((3,B,n)); ymin=np.full(B,np.inf); xneg=0
def inflow(y,p):
    d=np.concatenate([y[:,:,None],buf[bi,ii,(p-Dd)%(M+1)]],2)*P[:,:,:J]; o=np.concatenate([d[:,:,1:],np.zeros((B,n,1))],2); return d-o
I0=inflow(y,0); x=1-y-g*S.sum(2); f0=x*F(y)
for s in range(1,steps+1):
    p=s%(M+1); yp=y*eg+f0*(1-eg)/g
    for _ in range(2):
        buf[:,:,p]=yp; I1=inflow(yp,p); S1=eh*S+dt/2*(eh*I0+I1); x=1-yp-g*S1.sum(2); f1=x*F(yp); yp=y*eg+dt/2*(eg*f0+f1)
    y=yp; buf[:,:,p]=y; I0=I1; S=S1; f0=f1
    if s%20==0: ymin=np.minimum(ymin,y.min(1)); xneg=min(xneg,x.min())
    w=(steps-s)//win
    if w<3: lo[w]=np.minimum(lo[w],y); hi[w]=np.maximum(hi[w],y)
sw=((hi-lo)/hi).max(2); bad=~(sw[0]<=1e-3); eq=y*(1+g*Tm)
print(f'{kind} seed {seed}: {B} networks of 3 cities, horizon {hor:.0f}, gamma T from {(g*Tm).min():.1f} to {(g*Tm).max():.0f}, relative swing in the last tenth > 1e-3: {bad.sum()}, of these not shrinking: {(~(sw[0]<.9*sw[2])&bad).sum()}, largest {np.nanmax(sw[0]):.2e}, lowest y {ymin.min():.1e}, smallest x {xneg:.1e}, invalid {np.isnan(sw[0]).sum()}')
for b in np.where(bad)[0][:5]: print('   net',b,'R0 %.2f swings %s gamma T %s'%(R0[b],np.array2string(sw[::-1,b],precision=4),np.round(g[b]*Tm[b],1)))
