import numpy as np
rng=np.random.default_rng(1)
rho=lambda X: np.abs(np.linalg.eigvals(X)).max(-1)
def jac(W,M,g1,g2,d1,d2,u,v,x,s=1):
    """batched Jacobian of the two-strain SIRS network, s immune stages per strain (each at rate s*d).
    x = 1 - u - v - sum z. order u,v,z1 stages,z2 stages."""
    K,n=u.shape; N=n*(2+2*s); J=np.zeros((K,N,N)); I=np.arange(n)
    f1=np.einsum('kij,kj->ki',W,u); f2=np.einsum('kij,kj->ki',M,v)
    J[:,:n,:n]=x[:,:,None]*W; J[:,n:2*n,n:2*n]=x[:,:,None]*M
    for b in range(2+2*s):
        J[:,I,b*n+I]-=f1; J[:,n+I,b*n+I]-=f2
    J[:,I,I]-=g1; J[:,n+I,n+I]-=g2
    for strain,(g,d) in enumerate([(g1,d1),(g2,d2)]):
        base=2+strain*s
        J[:,base*n+I,strain*n+I]+=g
        for q in range(s):
            J[:,(base+q)*n+I,(base+q)*n+I]-=s*d
            if q: J[:,(base+q)*n+I,(base+q-1)*n+I]+=s*d
    return J

def jac_sis(W,M,g1,g2,u,v,x):
    K,n=u.shape; J=np.zeros((K,2*n,2*n)); I=np.arange(n)
    f1=np.einsum('kij,kj->ki',W,u); f2=np.einsum('kij,kj->ki',M,v)
    J[:,:n,:n]=x[:,:,None]*W; J[:,n:,n:]=x[:,:,None]*M
    for b in range(2):
        J[:,I,b*n+I]-=f1; J[:,n+I,b*n+I]-=f2
    J[:,I,I]-=g1; J[:,n+I,n+I]-=g2
    return J

def tilde(W,g,d):
    D=1/(1+g/d)          # u = D U
    return W*D[:,None,:]/(D*g)[:,:,None], D

def coexist2(A,B):
    """all coexistence equilibria (U,V,x) of the unit-recovery SIS pair (A,B), 2 cities; returns idx,U,V,x"""
    # a11+a12 al = b11+b12 c ; a21/al+a22 = b21/c+b22
    a,b=A,B
    p=(a[:,0,0]-b[:,0,0])/b[:,0,1]; q=a[:,0,1]/b[:,0,1]          # c = p+q al
    e=a[:,1,1]-b[:,1,1]                                           # (a21+e al) c = b21 al
    A2=e*q; A1=a[:,1,0]*q+e*p-b[:,1,0]; A0=a[:,1,0]*p
    disc=A1**2-4*A2*A0; out=[]
    for sg in (1,-1):
        with np.errstate(all='ignore'):
            al=(-A1+sg*np.sqrt(disc))/(2*A2); c=p+q*al
            x1=1/(a[:,0,0]+a[:,0,1]*al); x2=1/(a[:,1,0]/al+a[:,1,1])
            det=c-al; U1=(c*(1-x1)-(1-x2))/det; V1=((1-x2)-al*(1-x1))/det
            ok=(al>0)&(c>0)&(x1<1)&(x2<1)&(U1>0)&(V1>0)&(x1>0)&(x2>0)
        i=np.where(ok)[0]
        out.append((i,np.stack([U1,al*U1],1)[i],np.stack([V1,c*V1],1)[i],np.stack([x1,x2],1)[i]))
    return [np.concatenate([o[k] for o in out]) for k in range(4)]

def single(A,it=4000):
    """endemic equilibrium U of unit-recovery SIS, batched"""
    U=np.ones(A.shape[:2])*0.999
    for _ in range(it):
        f=np.einsum('kij,kj->ki',A,U); Un=f/(1+f)
        if np.abs(Un-U).max()<1e-13: U=Un;break
        U=Un
    return U

def rhs(t,s,W,M,g1,g2,d1,d2):        # written directly from the model text, two loops, separate from jac()
    n=len(g1);u,v,p,q=s[:n],s[n:2*n],s[2*n:3*n],s[3*n:]
    out=np.empty(4*n)
    for i in range(n):
        x=1-u[i]-v[i]-p[i]-q[i]
        nu=x*sum(W[i][j]*u[j] for j in range(n)); nv=x*sum(M[i][j]*v[j] for j in range(n))
        out[i]=nu-g1[i]*u[i]; out[n+i]=nv-g2[i]*v[i]; out[2*n+i]=g1[i]*u[i]-d1[i]*p[i]; out[3*n+i]=g2[i]*v[i]-d2[i]*q[i]
    return out

def rhslog(t,s,W,M,g1,g2,d1,d2):
    n=len(g1);u=np.exp(s[:n]);v=np.exp(s[n:2*n]);p=s[2*n:3*n];q=s[3*n:]
    x=1-u-v-p-q
    return np.concatenate([x*(W@u)/u-g1, x*(M@v)/v-g2, g1*u-d1*p, g2*v-d2*q])

def build(U,V,Ra,Rb,g1,g2,d1,d2):
    """any n: rates with prescribed coexistence equilibrium (scaled shares U,V; x=1-U-V)"""
    x=1-U-V
    A=Ra*(U/(x*np.einsum('kij,kj->ki',Ra,U)))[:,:,None]; B=Rb*(V/(x*np.einsum('kij,kj->ki',Rb,V)))[:,:,None]
    D1=1/(1+g1/d1);D2=1/(1+g2/d2)
    W=A*(g1*D1)[:,:,None]/D1[:,None,:]; M=B*(g2*D2)[:,:,None]/D2[:,None,:]
    return A,B,W,M,U*D1,V*D2,x

def rates(kind,K,n,dl=(-3.5,.5),s=1.):
    c=lambda:10**rng.uniform(-s,s,(K,n));k=lambda:10**rng.uniform(-s,s,(K,1));one=np.ones((K,n));b=one*10**rng.uniform(*dl,(K,1))
    G={'gleich':lambda:(one,one),'Variante':lambda:(one,one*k()),'Stadt':lambda:(lambda z:(z,z))(c()),'frei':lambda:(c(),c())}
    a,e=kind; g1,g2=G[a](); f1,f2=G[e](); return g1,g2,b*f1,b*f2

def scan_n(kind,n,reps,K=20000,sp=1.5):
    ns=0;b=[]
    for _ in range(reps):
        x=1-10**rng.uniform(-3,-.02,(K,n));t=rng.beta(.5,.5,(K,n));U=(1-x)*t;V=(1-x)*(1-t)
        Ra=10**rng.uniform(-sp,sp,(K,n,n));Rb=10**rng.uniform(-sp,sp,(K,n,n))
        r=rates(kind,K,n);A,B,W,M,u,v,x=build(U,V,Ra,Rb,*r);o=np.ones_like(u)
        ms=np.linalg.eigvals(jac_sis(A,B,o,o,U,V,x)).real.max(-1);J=jac(W,M,*r,u,v,x);sc=np.abs(J).max((1,2))
        m=np.linalg.eigvals(J).real.max(-1);ok=ms<-1e-9;ns+=ok.sum()
        for q in np.where(ok&(m>1e-9*sc))[0]: b.append((m[q]/sc[q],[W[q],M[q]]+[z[q] for z in r],u[q],v[q],x[q]))
    b.sort(key=lambda r:-r[0]);return ns,b
