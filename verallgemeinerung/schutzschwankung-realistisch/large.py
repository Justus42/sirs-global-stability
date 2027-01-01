"""Largest cv of protection at which waves persist: from an epidemic start (0), a large synchronous wave (1), a 1% disturbance (2).
Integer shapes k only, scanned upwards, first k with a persistent wave.  Needs /tmp/waves (gcc -O3 -ffast-math waves.c)."""
import subprocess,sys
from concurrent.futures import ThreadPoolExecutor
ks=list(range(3,13))+[14,16,18,20,22,25,28,32,36,40,45,50,56,63,70,80,90,100,115,130,150,175,200,230,260]
IMP=sys.argv[1] if len(sys.argv)>1 else '0'
def run(a,k,T,R0,s):
    dt=min(.05,.5*T/k,.3/a); o=subprocess.run(['/tmp/waves',*map(str,(a,k,T,R0,s,200*T,dt,IMP))],capture_output=True,text=True).stdout.split()
    return float(o[5]),float(o[6]),float(o[7])
def first(p):
    a,T,R0,s=p
    for k in ks:
        A,B,m=run(a,k,T,R0,s)
        if (B>.05 and B>.9*A) or (s==2 and B>1.1*A and B>1e-3): return k,B,m   # s==2: growing counts
    return None
jobs=[(a,T,R0,s) for a in (1,4) for T in (20,50,100) for R0 in (1.5,2,3,5) for s in (0,1,2)]
with ThreadPoolExecutor(4) as ex: res=dict(zip(jobs,ex.map(first,jobs)))
print('generation-time shape, T/mu, R0 : cv (k) epidemic start | synchronous start | small disturbance ; trough of the wave at that k (start 0), J/mean')
for a in (1,4):
    for T in (20,50,100):
        for R0 in (1.5,2,3,5):
            r=[res[a,T,R0,s] for s in range(3)]
            print(a,T,R0,':',' | '.join(f'{100*q[0]**-.5:3.0f}% ({q[0]})' if q else 'none' for q in r),';',f'{r[0][2]:.1e}' if r[0] else '-')
