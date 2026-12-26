"""profiles found by distance.py (as printed, one decimal) recomputed with the reviewer's solver"""
import re,glob,sys,os
from agespec import *; from worst import mat
from concurrent.futures import ProcessPoolExecutor
D={"p7":(15,7,8),"p30":(15,30,8),"p130":(15,130,8),"r":(7,230/365,2),"x10":(7,10,0),"x5":(7,5,0)}
E=np.array([0,1,2,3,4,5,7,10,15,20,40]); cl=np.searchsorted(E,np.arange(85),side="right")-1
def job(l):
    w=l.split(); mn,d=w[0],w[1]; base=d.split("~")[0].split("@")[0]; base=base if base in D else base.rstrip("e"); v=[np.array(eval(s))[cl] for s in re.findall(r"\[.*?\]",l)]
    f=re.search(r"F=(\S+) re=(\S+) im=(\S+) R0=(\S+)",l); re_,im,R=map(float,f.groups()[1:])
    r=solve(sirs(*D[base]),mat(mn),R,*v,s=4,shifts=[max(re_,-.5)+.03+1j*im,.05+.5j,.05+1.5j,.05+3j],k=2)
    e=r["ev"]; z=e[np.argmin(abs(e-(re_+1j*im)))]; return f"{mn} {d} F={f[1]} R0={R}: report {re_:+.4f}/{im:.3f}  mine {z.real:+.4f}/{abs(z.imag):.3f}  rightmost {e.real.max():+.4f} {'ok' if r['ok'] else 'NOT CONVERGED'}", re_, z.real
if __name__=="__main__":
    L=[l for f in sorted(glob.glob(os.environ.get("PR298","../../../verallgemeinerung/altersstruktur-kontakte/code")+"/results/distance/*")) for l in open(f) if " re=" in l]
    with ProcessPoolExecutor(2) as P: R=list(P.map(job,L))
    open("results/profiles.txt","w").write("\n".join(r[0] for r in R)); d=np.array([abs(r[1]-r[2]) for r in R]); print(len(R),"profiles; sign differs:",[r[0] for r in R if (r[1]>0)!=(r[2]>0)]); print("largest differences",[R[i][0] for i in np.argsort(-d)[:5]],"median",np.median(d))
