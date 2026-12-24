"""Attack on  Q(y) <= Q(F), Q(f)=ln<f>-<ln f>, for one city over ALL admissible protection curves (not only mixtures).
Alternates (a) course step (L-BFGS, band-limited course, exact gradient) and (b) curve step (linear programme; constraint Re P^(i w) >= bound).
Usage: kernel_attack.py bound seeds seconds_per_run     bound 0 = conjecture, bound -0.95 = positive control (weaker criterion 1+Re P^ >= 0.05)
Time unit 1/gamma. The law of the immune period is a mixture of short uniform pieces, so P is piecewise linear."""
import os,sys
os.environ['XLA_FLAGS']='--xla_cpu_multi_thread_eigen=false intra_op_parallelism_threads=1'; os.environ['OMP_NUM_THREADS']='1'
import jax,jax.numpy as jnp,numpy as np,time
jax.config.update('jax_enable_x64',True)
from scipy.optimize import linprog,minimize
N=192; H=20; NA=120; T_=np.arange(N)/N; k=np.fft.rfftfreq(N,1/N); kk=k.copy(); kk[-1]=0
BAS=np.concatenate([[np.cos(2*np.pi*j*T_) for j in range(1,H+1)],[np.sin(2*np.pi*j*T_) for j in range(1,H+1)]])
def fhat(w,t,h): return jnp.exp(-1j*w[:,None]*(t[None]-h/2))*jnp.sinc(w[:,None]*h/(2*jnp.pi))
def gap(X,f,t,h,V0,kc,parts=False):
    b=X[:2*H]@BAS; L=jnp.exp(X[2*H]); sg=jax.nn.sigmoid(X[2*H+1])
    r=jnp.exp(b-b.max()); r=r/r.mean(); ik=2j*jnp.pi*kk/L; ih=jnp.where(kk>0,1/jnp.where(kk>0,ik,1),0)
    a=jnp.fft.irfft(ih*jnp.fft.rfft(r-1),N); y=jnp.exp(a-a.max())
    w=2*jnp.pi*k/L; fh=fhat(w,t,h)@f; Tm=(t-h/2)@f; P=jnp.where(k>0,(1-fh)/jnp.where(k>0,1j*w,1),Tm)
    U=y+jnp.fft.irfft(P*jnp.fft.rfft(y),N); x=1-sg*U/U.max(); F=y*r/x; M=lambda q:q.mean()
    ly,lF,lx=jnp.log(y),jnp.log(F),jnp.log(x)
    g=jnp.log(M(F))-M(lF)-jnp.log(M(y))+M(ly); Q=jnp.log(M(y))-M(ly); kap=sg/U.max()*M(y)/M(x)
    hf=((jnp.abs(jnp.fft.rfft(lF)[N//3:])**2).sum()+(jnp.abs(jnp.fft.rfft(lx)[N//3:])**2).sum())/N**2
    if parts: return g,Q,kap,hf,y,x,F
    return g*(1+kap)/(Q*kap)+jnp.maximum(0,jnp.log(V0/Q))**2+jnp.maximum(0,jnp.log(kap/kc))**2+1e5*hf
def run(a):
    seed,bound,lim=a; rng=np.random.default_rng(seed); t0=time.time()
    tmax=np.exp(rng.uniform(np.log(3),np.log(300))); h=tmax/NA; t=h*np.arange(1,NA+1); V0=rng.choice([.02,.1,.3,1.]); kc=rng.choice([.003,.03,.3,1e3])
    om=np.concatenate([np.arange(.02,40,.5),np.arange(40,2*np.pi*NA*1.02,1.3)])/tmax; S=np.sin(np.outer(om,t-h/2))*np.sinc(om*h/(2*np.pi))[:,None]/om[:,None]
    lp=lambda c: linprog(c/np.abs(c).max(),A_ub=-S/tmax,b_ub=np.full(len(om),-bound/tmax),A_eq=np.ones((1,NA)),b_eq=[1],bounds=(0,1),method='highs')
    q=lp(rng.normal(size=NA)+rng.normal()*2*(t-t.mean())/tmax)
    if q.status!=0: return (np.inf,seed)
    f=q.x; tj=jnp.asarray(t); gx=jax.jit(jax.value_and_grad(lambda X,f:gap(X,f,tj,h,V0,kc))); gf=jax.jit(jax.value_and_grad(lambda f,X:gap(X,f,tj,h,V0,kc)))
    c=np.zeros(2*H); m=rng.integers(1,4); c[:m]=rng.normal(size=m); c[H:H+m]=rng.normal(size=m); X=np.r_[c,np.log(tmax*np.exp(rng.uniform(-2,.5))),rng.uniform(-2,4)]
    X[2*H]=np.clip(X[2*H],np.log(.3),np.log(200)); hist=[]; bd=[(-12,12)]*(2*H)+[(np.log(.3),np.log(200)),(-8,8)]
    for it in range(60):
        r=minimize(lambda x:[np.asarray(z,float) for z in gx(x,f)],X,jac=True,method='L-BFGS-B',bounds=bd,options=dict(maxiter=60)); X=r.x
        v,g=gf(f,X); g=np.asarray(g); q=lp(g)
        if q.status!=0: break
        d=q.x-f; best=(float(v),0)
        for s in (1,.7,.5,.3,.2,.1,.05,.02,.01):
            z=float(gf(f+s*d,X)[0]); best=min(best,(z,s)) if np.isfinite(z) else best
        f=f+best[1]*d; hist.append(best[0])
        if (it>8 and hist[-5]-hist[-1]<1e-4*abs(hist[-1])) or time.time()-t0>lim: break
    g,Q,kap,hf,*_=gap(X,jnp.asarray(f),tj,h,V0,kc,True); omf=np.arange(.01,2*np.pi*NA*3,.11)/tmax; am=(np.sin(np.outer(omf,t-h/2))*np.sinc(omf*h/(2*np.pi))[:,None]/omf[:,None]@f).min()
    return float(g*(1+kap)/(Q*kap)),seed,float(g),float(Q),float(kap),float(np.exp(X[2*H])),tmax,float(hf),float(am),X,f
if __name__=='__main__':
    from multiprocessing import get_context
    bound,ns,lim=float(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); off=0
    with get_context('spawn').Pool(4) as p: R=p.map(run,[(s+off,bound,lim) for s in range(ns)],chunksize=1)
    R=[r for r in R if np.isfinite(r[0])]; R.sort(key=lambda r:r[0]); print(f'bound Re P^ >= {bound}: {len(R)} runs, negative gap: {sum(r[2]<-1e-7 for r in R)}')
    for r in R[:5]: print('  gap(1+kappa)/(Q kappa) %.4f seed %d gap %.3e Q(y) %.3g kappa %.3g period %.3g tmax %.3g hf %.1e min Re P^ on fine grid %.2e'%r[:9])
    np.savez(f'results/best_{bound}.npz',X=R[0][9],f=R[0][10],tmax=R[0][6]) if '--save' in sys.argv else None
