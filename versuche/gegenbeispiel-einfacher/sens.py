"""Shorten the limit ring until the wave ends (fold), then: first-order change of the number of pairs n when a share w
of a city's input comes from another city, s pairs away. Floating point only. Writes fold.npz for insert.py.
usage: sens.py"""
import sys
sys.path.insert(0, '../../verallgemeinerung/ohne-ordnung/gegenbeispiel')
import numpy as np, wave as wv, time
T0=time.time(); N=301
G,l,(m,c)=wv.limit_wave(200,N); par=np.log([m,c]); n=200.; fac=.985
while time.time()-T0<30:
    n2=n*fac; nl,np_,nr=wv.newton(wv.limit_step(G,n2),G,l,par+np.log([fac,1/fac]),np.eye(2))
    if nr<1e-9 and np.ptp(nl)>.4: l,par,n=nl,np_,n2
    else:
        fac=fac**.4
        if fac>.9999: break
m,c=np.exp(par); print('n %.2f m %.3f c %.4f lnphi %.2f..%.2f'%(n,m,c,l.min(),l.max()))
lv,lo,J,pm,pc=wv.limit_pair(G,l,m,c); A=G.ev(G.t+1/n)
W=np.sqrt(G.wt*N)
Mx=np.c_[np.eye(N)-A@J,-A@pm,-A@pc]; U,S,V=np.linalg.svd(Mx*W[:,None]/np.r_[W,1,1]); y=U[:,-1]*W; print('sing',S[-3:])
out=np.exp(lo); vM=np.exp(lv); phi=np.exp(l)
# step(l)=ln out(t+1/n); d/dn
dn=-(1/n**2)*(G.D@l); den=y@dn
# jacobian of C alone: d lo/d lv
Bi=np.linalg.inv(G.D+np.diag(c*vM)); R=Bi@np.full(N,c); JC=np.eye(N)-Bi*(c*vM*R)/R[:,None]
res=[]
# residual l - step - w*dstep = 0 ; y.(dn*dN + w*dw)=0 -> dN/dw = -(y.dw)/(y.dn)
for s in np.arange(0,1,1/400):
    E=G.ev(G.t+s)
    for tgt in 'MC':
        for src,f in (('C',out),('M',vM)):
            g=E@f
            if tgt=='M': dw=g/phi-1
            else: dw=A@(JC@(g/vM-1))
            res.append((-(y@dw)/den,tgt,src,s*n))
res.sort(); print('best dn/dw (w = share of input):'); 
for tgt in 'MC':
    for src in 'MC':
        r=[x for x in res if x[1]==tgt and x[2]==src]; print(tgt,'from',src,'min %.1f at shift %.1f pairs; max %.1f at %.1f'%(r[0][0],r[0][3],r[-1][0],r[-1][3]))
np.savez('fold.npz', l=l, t=G.t, y=y, rho=G.rho, n=n, m=m, c=c)

# saturation: contraction of ln(input) towards 0 by the share w, on one level bin at a time
yC=JC.T@(A.T@y)
b=np.linspace(-3.3,.5,20)
# contraction of ln(input) towards 0 on level bins: dl=-w*l on the bin. dn/dw
for nm,w,x in (('input of M',y,l),('input of C',yC,lv)):
    d=np.array([-(w@np.where((x>=b[i])&(x<b[i+1]),-x,0))/den for i in range(19)]); print(nm,d.round(1),'sum of negatives %.1f'%d[d<0].sum())
