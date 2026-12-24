"""Numerical search in ONE city: maximise over the rates and over periodic inputs f = j/s the number
Q = (mean h(e) - mean h(f)) / mean((ln s)^2/(1+|ln s|)), h(q) = q-1-ln q. Q > 0 means: no function U with inequality (1) exists for this
city (section 7 of SATZ.md). Q < 0 everywhere proves nothing. Needs jax.
usage: search.py kind points starts steps seed amplitude [near] [ratio]
kind: control (susceptibles have an extra death rate), all (every rate free), good (eta <= d_a, d_y), gamma0 (gamma = eta = 0), fast (eta = 0, (I1) and (I2) violated)
near: 1 = start near the rates of section 7;  ratio: upper bound for (mu+f1)/(mu+l1)"""
import sys,time,numpy as np,jax,jax.numpy as jnp
jax.config.update("jax_enable_x64",True)
AMP=float(sys.argv[6]); reg=sys.argv[1]; N=int(sys.argv[2]); B=int(sys.argv[3]); steps=int(sys.argv[4]); seed=int(sys.argv[5]); 
names=['mu','nu','ka','al','ga','de','da','dy','et','dx','F']
def rates(q):
    r=dict(zip(names,jnp.exp(20*jnp.tanh(q/20)*1.0)))
    z=0.
    if reg=='control': r['nu']=z
    else: r['dx']=z
    if reg=='gamma0': r['ga']=z; r['et']=z
    if reg=='fast': r['et']=z
    if reg=='good': r['da']=r['da']+r['et']; r['dy']=r['dy']+r['et']
    return r
KM=float(sys.argv[8]) if len(sys.argv)>8 else 0
def pen(r):
    if KM:
        eh=r['de']+r['et']; b=eh+r['nu']; f1=2*r['et']*r['nu']/(b+jnp.sqrt(jnp.maximum(b*b-4*r['et']*r['nu'],1e-300)))
        rh=r['al']+r['ka']+r['da']; ro=r['ga']+r['dy']; da,dy,et=r['da'],r['dy'],r['et']
        # N(-q)=c0-c1 q+c2 q^2-q^3, c0 without cancellation; Newton from 0 is monotone up to the smallest zero l1
        c0=et*rh*ro+r['de']*(da*ro+r['al']*dy); c1=et*(rh+ro)+rh*ro+r['de']*(ro+r['al']+da); c2=eh+rh+ro
        q=0.
        for _ in range(40): q=q+(c0-c1*q+c2*q*q-q**3)/(c1-2*c2*q+3*q*q)
        return 10*jnp.maximum(jnp.log((r['mu']+f1)/(r['mu']+q))-jnp.log(KM),0.)**2
    if reg!='fast': return 0.
    rh=r['al']+r['ka']+r['da']; rr=r['ga']+r['dy']
    a=jnp.log(r['ka'])+jnp.log(jnp.maximum(rh-rr,1e-9))-jnp.log(r['al']*r['ga'])
    b=jnp.log(r['ka'])+jnp.log(jnp.maximum(r['de']-rr,1e-9))-jnp.log(r['al']*r['ga'])
    return jnp.minimum(a,0)**2+jnp.minimum(b,0)**2
def mats(r):
    mu=r['mu']
    A0=jnp.array([[mu+r['dx']+r['nu'],0,0,-r['de']],[0,mu+r['al']+r['ka']+r['da'],0,0],[0,-r['al'],mu+r['ga']+r['dy'],0],[-r['nu'],-r['ka'],-r['ga'],mu+r['de']+r['et']]])
    A1=jnp.array([[1.,0,0,0],[-1,0,0,0],[0,0,0,0],[0,0,0,0]])*r['F']
    return A0,A1
b0=jnp.array([1.,0,0,0])
def traj(r,f,dt):
    A0,A1=mats(r); st=jnp.linalg.solve(A0+A1,b0); D=st
    A0=A0*D[None,:]/D[:,None]; A1=A1*D[None,:]/D[:,None]; b=b0/D
    I=jnp.eye(4)
    def step(c,fd):
        M,v=c; fn,h=fd
        K=jnp.linalg.inv(I+h*(A0+A1*fn))
        return (K@M,K@(v+h*b)),None
    (M,v),_=jax.lax.scan(step,(I,jnp.zeros(4)),(f,dt))
    u0=jnp.linalg.solve(I-M,v)
    def st2(u,fd):
        fn,h=fd; u=jnp.linalg.solve(I+h*(A0+A1*fn),u+h*b); return u,u
    _,U=jax.lax.scan(st2,u0,(f,dt)); return U
h=lambda q:q-1-jnp.log(q)
def ratio(par):
    q,lf,w,lT=par
    r=rates(q); f=jnp.exp(12*jnp.tanh(lf/12)); dt=jnp.exp(lT)*jax.nn.softmax(3*jnp.tanh(w/3)) 
    U=traj(r,f,dt); e=U[:,1]; p=dt/dt.sum()
    amp=jnp.minimum(AMP,(p*jnp.abs(jnp.log(U[:,0]))).sum()); return -5*(1-amp/AMP)**2+((p*h(e)).sum()-(p*h(f)).sum())/((p*(jnp.log(U[:,0])**2/(1+jnp.abs(jnp.log(U[:,0]))))).sum()+1e-9)
def loss(par): 
    return -ratio(par)+pen(rates(par[0]))
vg=jax.jit(jax.vmap(jax.value_and_grad(loss)))
k=np.random.default_rng(seed); t=np.linspace(0,1,N,endpoint=False)
def init():
    q=k.normal(0,2,(B,11)); lf=np.zeros((B,N))
    for m in range(1,5):
        lf+= (k.normal(0,2,(B,1))*np.cos(2*np.pi*m*t)+k.normal(0,2,(B,1))*np.sin(2*np.pi*m*t))/m
    return [jnp.array(q),jnp.array(lf),jnp.zeros((B,N)),jnp.array(k.normal(1,2,(B,1)))[:,0]]
P=init(); 
if len(sys.argv)>7 and sys.argv[7]=='1':
    K=1e2; w=30.; base=np.log([1e-3,100*K,K,1e-3,1.,10*w*K,1e-4,1e-4,w,1e-3,10*K]); P[0]=jnp.array(base+k.normal(0,0.5,(B,11))); P[3]=jnp.array(k.normal(1,1,B))
m=[jnp.zeros_like(x) for x in P]; v=[jnp.zeros_like(x) for x in P]; t0=time.time()
for i in range(steps):
    L,g=vg(P); g=[jnp.nan_to_num(x) for x in g]; lr=0.05*min(1,(steps-i)/steps*2)
    n=jnp.sqrt(sum((x.reshape(B,-1)**2).sum(1) for x in g))
    for a in range(4):
        gg=g[a]
        m[a]=.9*m[a]+.1*gg; v[a]=.99*v[a]+.01*gg**2
        P[a]=P[a]-lr*(m[a]/(1-.9**(i+1)))/(jnp.sqrt(v[a]/(1-.99**(i+1)))+1e-9)
    if i%max(1,steps//5)==0 or i==steps-1: print(reg,i,'best Q',float(-jnp.nanmin(L)),'med',float(-jnp.nanmedian(L)),round(time.time()-t0,1),flush=True)
L=np.array(L); o=np.argsort(np.where(np.isnan(L),9,L))[:4]
for b in o:
    r=rates(P[0][b]); print('Q',-L[b],{a:float('%.3g'%float(x)) for a,x in r.items()},'T %.3g'%float(jnp.exp(P[3][b])),'lf range',float(P[1][b].min()),float(P[1][b].max()))
