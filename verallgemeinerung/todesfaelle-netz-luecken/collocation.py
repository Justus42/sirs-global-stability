"""Generic Newton for periodic profiles with shift: Radau IIA (2 stages, order 3). mass[k]=0 marks algebraic components."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
Ag=np.array([[5/12,-1/12],[.75,.25]])
def solve(fJ,mass,S,T,per,ip,itmax=25,tol=1e-10,verb=True,clip=1.,par=None,amp=None):
    # par: start value of a free parameter, fJ(U,ph,par); amp: prescribed mean of (component 0)^2
    """S: (N,2,nv) stage values, S[:,1] = grid values at t_{i+1}. phi = S[(i+per)%N,s,ip]. fJ(U,ph)->(f,Jm,Jp)"""
    N,_,nv=S.shape; I=np.arange(N); sh=(I+per)%N; pv=(I-1)%N; m=np.asarray(mass,float); q=2*nv
    k0=int(np.argmax(np.abs(S[:,1,0]-S[:,0,0]))); ref=S[k0,1,0]; hist=[]
    for it in range(itmax):
        H=T/per; DP=[]; F=[];JM=[];JP=[]
        for s in range(2):
            X=(S[:,s],S[sh,s,ip]); a,b,c=fJ(*X) if par is None else fJ(*X,par); F.append(a);JM.append(b);JP.append(c)
            if par is not None: DP.append((fJ(*X,par*(1+1e-6))[0]-fJ(*X,par*(1-1e-6))[0])/2e-6)
        R=np.zeros((N,2,nv)); D0=np.zeros((N,q,q)); Dp=np.zeros((N,q,2)); dT=np.zeros((N,q)); dC=np.zeros((N,q)); w=np.where(m>0,1,0)
        for s in range(2):
            comb=Ag[s,0]*F[0]+Ag[s,1]*F[1]
            R[:,s]=w*(S[:,s]-S[pv,1]-H*comb)+(1-w)*F[s]
            dT[:,s*nv:(s+1)*nv]=w*(-comb/per)
            if par is not None: dC[:,s*nv:(s+1)*nv]=-H*w*(Ag[s,0]*DP[0]+Ag[s,1]*DP[1])+(1-w)*DP[s]
            for r in range(2):
                D0[:,s*nv:(s+1)*nv,r*nv:(r+1)*nv]+=(-H*Ag[s,r]*w)[None,:,None]*JM[r]+((1-w)[None,:,None]*JM[r] if r==s else 0)
                Dp[:,s*nv:(s+1)*nv,r]+=(-H*Ag[s,r]*w)[None]*JP[r]+((1-w)[None]*JP[r] if r==s else 0)
            for k in range(nv): D0[:,s*nv+k,s*nv+k]+=w[k]
        sc=1/np.maximum(np.abs(D0).max(2),np.abs(Dp).max(2)); 
        r=(R.reshape(N,q)*sc); hist.append(np.abs(r).max())
        if hist[-1]<tol and (par is None or abs(amp-(S[:,1,0]**2).mean())<tol): return (S,T,hist) if par is None else (S,T,hist,par)
        D0*=sc[:,:,None]; Dp*=sc[:,:,None]; dT*=sc; dC*=sc
        rows=[];cols=[];vals=[]
        a,b,c=np.meshgrid(I,np.arange(q),np.arange(q),indexing='ij'); rows.append((a*q+b).ravel());cols.append((a*q+c).ravel());vals.append(D0.ravel())
        a,b,c=np.meshgrid(I,np.arange(q),np.arange(2),indexing='ij'); rows.append((a*q+b).ravel());cols.append((sh[a]*q+c*nv+ip).ravel());vals.append(Dp.ravel())
        for s in range(2):
            for k in range(nv):
                if w[k]: rows.append(I*q+s*nv+k);cols.append(pv*q+nv+k);vals.append(-sc[:,s*nv+k])
        n0=N*q; rows.append(np.arange(n0));cols.append(np.full(n0,n0));vals.append(dT.ravel()); rows.append([n0]);cols.append([k0*q+nv]);vals.append([1.])
        rr=np.r_[r.ravel(),0.]; nn=n0+1
        if par is not None:
            nn=n0+2; ga=amp-(S[:,1,0]**2).mean(); rr=np.r_[rr,-ga]; hist[-1]=max(hist[-1],abs(ga))
            rows+=[np.arange(n0),np.full(N,n0+1)];cols+=[np.full(n0,n0+1),I*q+nv];vals+=[dC.ravel(),2*S[:,1,0]/N]
        M=sp.csc_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(nn,nn))
        d=sl.splu(M).solve(-rr); mx=np.abs(d[:n0]).max(); st=min(1,clip/mx)
        S=S+st*d[:n0].reshape(N,2,nv); T+=st*d[n0]
        if par is not None: par*=np.exp(np.clip(st*d[n0+1],-.5,.5))
        if verb: print('   it',it,'res %.1e step %.1e T %.9f'%(hist[-1],mx,T),flush=True)
        if not np.isfinite(mx) or mx>1e6: break
    return (None,T,hist) if par is None else (None,T,hist,par)
def red(a,b,m,c):
    """reduced slow model: variables n,P,V ; e=n*g(ph), n'=m(1-n*k(ph)), P'=c(1-P e), 0=P e - V"""
    def fJ(U,ph):
        n,P,V=U.T; g=ph*(1+b)/(ph+b); dg=(1+b)*b/(ph+b)**2; k=(1+a*ph)*(1+b)/((1+a)*(ph+b)); dk=(1+b)/(1+a)*(a*b-1)/(ph+b)**2
        e=n*g; N=len(n); f=np.stack([m*(1-n*k),c*(1-P*e),P*e-V],1); J=np.zeros((N,3,3)); Jp=np.zeros((N,3))
        J[:,0,0]=-m*k; Jp[:,0]=-m*n*dk; J[:,1,0]=-c*P*g; J[:,1,1]=-c*e; Jp[:,1]=-c*P*n*dg; J[:,2,0]=P*g; J[:,2,1]=e; J[:,2,2]=-1; Jp[:,2]=P*n*dg
        return f,J,Jp
    return fJ
