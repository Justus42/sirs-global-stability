"""Delay model A: I'=R0 S I - I, S=1-I-int_{t-10}^t I, start I(0)=i0, S(0)=1-i0 (allowed by 4.1(iii)). RK2 (Heun)."""
import sys
def run(th, R0, i0, T, n=200):
    h=1/n; m=int(th*n); I=[i0]; R=0.0
    f=lambda I_,R_: R0*(1-I_-R_)*I_-I_
    for k in range(int(T*n)):
        x=I[-1]; old=I[k-m] if k>=m else 0.0; old1=I[k+1-m] if k+1>=m else 0.0
        k1=f(x,R); xp=x+h*k1; Rp=R+h*(x-old); k2=f(xp,Rp); xn=x+h*(k1+k2)/2
        R+=h*((x-old)+(xn-old1))/2; I.append(xn)
    return I
for i0 in (0.01,0.5,0.99,1/22*1.0):
    I=run(10,2,i0,1500); t=I[-200*100:]; print(i0,"last 100: min %.5f max %.5f eq %.5f"%(min(t),max(t),0.5/11))
