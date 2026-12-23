"""How large must the matrix of a computer-assisted proof be? Defect of the best approximate inverse that uses q functions
of time (max norm; a proof needs a value below 1). Floating point only.
usage: rank.py n"""
import sys
sys.path.insert(0, '../../verallgemeinerung/ohne-ordnung/gegenbeispiel')
import numpy as np, wave as wv
n=int(sys.argv[1]); N=401
G,l,(m,c)=wv.limit_wave(n,N); lv,lo,J,pm,pc=wv.limit_pair(G,l,m,c); A=G.ev(G.t+1/n)
dl=G.D@l*G.wt; dl/=np.abs(dl).sum()
JJ=A@J; Pl=A@(pm+pc)                      # unknown period: m and c scale together
M=np.block([[np.eye(N)-JJ,-Pl[:,None]],[dl[None],np.zeros((1,1))]])
Mi=np.linalg.inv(M); K=np.zeros((N+1,N+1)); K[:N,:N]=JJ; K[:N,N]=Pl
print('n',n,'m %.1f c %.3f ln phi %.2f..%.2f'%(m,c,l.min(),l.max()),'|inverse|_inf %.0f'%np.abs(Mi).sum(1).max())
for w in (.5,.8):
  for q in (61,121,241,301,351):
    best=(9e9,0,0)
    for rho in (.003,.006,.01,.02,.04):
        g=wv.Grid(q,w,rho); E=g.ev(G.t); S=G.ev(g.t); Pi=np.zeros((N+1,N+1)); Pi[:N,:N]=E@S; Pi[N,N]=1
        Q=(np.eye(N+1)-Pi); Q[N,N]=0
        # approximate operator uses Pi K ; error (I-Pi)K
        M0=M+Q@K; 
        try: b=np.abs(np.linalg.solve(M0,Q@K)).sum(1).max()
        except Exception: continue
        d=np.abs(E@(S@l)-l).max()
        if b<best[0]: best=(b,rho,d)
    print('  w',w,'q',q,'defect %.2e rho %s interp.err of solution %.1e'%best)
