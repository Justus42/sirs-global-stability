# Printed R0 of arXiv 2202.02993v2, formula (6), against F V^-1 and the matrix in ChallengeNetworkSAIRS.lean. Random examples, two groups.
import numpy as np
rng=np.random.default_rng(1)
rho=lambda M:max(abs(np.linalg.eigvals(M)))
mx=0;prop=0;eq9=0;same=0
for k in range(3000):
    n=2;bA,bI=rng.random((2,n,n));a,dA,dI,g=rng.random(4)+.01;m=rng.random(n)*(1 if k%2 else .05);nu=rng.random(n)
    S=(g+m)/(g+m+nu)
    ours=S[:,None]*(bA/(a+dA+m)+bI*a/((a+dA+m)*(dI+m)))
    pr=(bA+a*bI/(dI+m)[:,None])*(S/(a+dA+m))[:,None]
    F=np.block([[S[:,None]*bA,S[:,None]*bI],[np.zeros((n,2*n))]]);V=np.block([[np.diag(a+dA+m),np.zeros((n,n))],[-a*np.eye(n),np.diag(dI+m)]])
    assert abs(rho(F@np.linalg.inv(V))-rho(ours))<1e-9
    mx=max(mx,abs(rho(pr)/rho(ours)-1))
    # proof of Thm 9: K_j
    p9=(S/(a+dA+m))[:,None]*(bA+bI*(a/(dI+m)))
    eq9=max(eq9,abs(rho(p9)-rho(ours)))
    # betaI = c betaA
    o2=S[:,None]*(bA/(a+dA+m)+.7*bA*a/((a+dA+m)*(dI+m)));q2=(bA+a*.7*bA/(dI+m)[:,None])*(S/(a+dA+m))[:,None]
    prop=max(prop,abs(rho(o2)-rho(q2)))
print('max rel diff printed vs ours',mx,'| Thm9 proof matrix vs ours',eq9,'| betaI proportional: ',prop)
