"""Simulation and figure of example A (unequal immunity) and of a control (nearly equal immunity)."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from modell import rhslog
W=np.array([[4.,1],[4,1]]);M=W[:,::-1];o=np.ones(2);t=np.arange(0,6001,1.)
def run(T1,T2,e=1.2):
    a=.8/(2+sum(T1));s=np.r_[np.log([a*e,a,a,a]),a*np.array(T1),a*np.array(T2)]
    return solve_ivp(rhslog,(0,6000),s,args=(W,M,o,o,1/np.array(T1,float),1/np.array(T2,float)),method='LSODA',rtol=1e-9,atol=1e-11,t_eval=t).y
fig,axs=plt.subplots(2,1,figsize=(6.3,5),sharex=True,sharey=True,layout='constrained')
for ax,p in zip(axs,([200,150],[160,150])):
    y=run(p,p[::-1]);L=t>5000
    ax.plot(t/52,100*np.exp(y[0]),label='Variante 1');ax.plot(t/52,100*np.exp(y[2]),'--',label='Variante 2')
    ax.set_title(f'Immunität {p[0]} und {p[1]} Wochen');ax.set_ylabel('Infizierte in Stadt 1 (%)')
    print(p,'late min/max % V1',(100*np.exp(y[0][L])).min(),(100*np.exp(y[0][L])).max())
axs[1].set_xlabel('Jahre');axs[0].legend();fig.savefig('dauerwellen_neu.png',dpi=200)
