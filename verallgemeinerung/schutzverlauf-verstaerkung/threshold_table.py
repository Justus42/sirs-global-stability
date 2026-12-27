"""Local stability only: I~Gamma(ki,mean 1), D~Gamma(kd,mean G), infectivity constant while infectious. Prints the largest cv=1/sqrt(kd) with an unstable equilibrium.
Below it the equilibrium may be stable again in windows (see threshold_check.py). Hint, not a proof."""
import numpy as np
w=np.exp(np.linspace(np.log(1e-4),np.log(60),60000)); z=1j*w
def unstable(ki,kd,G,R0):
    PI=(1-(1+z/ki)**(-ki))/z; f=(1+z/ki)**(-ki)*(1+z*G/kd)**(-kd); P=(1-f)/z; F=(R0-1)/(1+G)
    h=1+F*P-PI        # zero <=> root; winding along imaginary axis
    a=np.unwrap(np.angle(h)); return abs(a[-1]-a[0])>3
for ki in (1,4):
    print('infectious period gamma shape',ki)
    for G in (25,50,100,200,400):
        out=[]
        for R0 in (1.1,1.3,1.5,2,3,5):
            lo=None
            for kd in np.arange(1.,400,.5):
                if unstable(ki,kd,G,R0): lo=kd;break
            out.append(f'{100/np.sqrt(lo):5.0f}%' if lo else '  <5%')
        print('  protection/infection =',G,' cv below which equilibrium unstable, R0=1.1,1.3,1.5,2,3,5:',*out)
