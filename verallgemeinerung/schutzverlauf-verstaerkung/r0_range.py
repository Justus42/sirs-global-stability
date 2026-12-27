"""Gamma protection (mean 1): largest R0 for which Theorem 2 gives waves, 1+2|Re P|/|P|^2, maximised over w. Hint."""
import numpy as np
for k in (2.05,2.2,2.5,3,4,4.28,6,10):
    w=np.linspace(.5,200,400000); z=1j*w; P=(1-(1+z/k)**(-k))/z
    r=np.where(P.real<0,-2*P.real/abs(P)**2,0); i=r.argmax()
    print(f'shape {k:5}  cv {100/np.sqrt(k):.0f}%  waves for 1 < R0 < {1+r[i]:.3f}  period/T {2*np.pi/w[i]:.2f}')
