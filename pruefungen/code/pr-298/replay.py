"""all 2000 cases of results/scan again: same parameters and same (redrawn) contact matrix, reviewer's solver"""
import sys; import os; R=os.environ.get('PR298','../../../verallgemeinerung/altersstruktur-kontakte/code'); sys.path.insert(1,R)
from agespec import *; import contacts as ct
from ranges import BOX
from multiprocessing import Pool
def job(a):
    name,seed=a; rng=np.random.default_rng([seed,sum(map(ord,name))]); out=[]
    rows=[l.rstrip("\n").split("\t") for l in open(f"{R}/results/scan/{name}-{seed}.tsv")]
    for q,c in enumerate(rows):
        t=rng.integers(4)
        if t==0: C=ct.polymod(rng=rng); nm="polymod-pooled-boot"
        elif t==1: C=ct.polymod(physical=True,rng=rng); nm="polymod-physical-boot"
        elif t==2: x=rng.choice(["DE","LU","GB","FI","IT"]); C=ct.polymod(x,rng=rng,width=2); nm=f"polymod-{x}-boot"
        else: x=rng.choice(ct.countries()); C=ct.mistry(x); nm="mistry-"+x
        u=rng.uniform(size=len(BOX[name])); assert nm==c[3],(nm,c[3])
        # parameters: own formula for the ranges
        p={}
        for (k,(lo,hi,sc)),v in zip(BOX[name].items(),u):
            p[k]=lo+(hi-lo)*v if sc==0 else lo*(hi/lo)**v if sc==1 else 1+(lo-1)*((hi-1)/(lo-1))**v
        f=dict(x.split("=") for x in c[4:]); assert all(abs(p[k]/float(f[k])-1)<1e-3 for k in p)
        su=i=None; age=np.arange(85)
        if name=="rsv-seirs": m=sirs(p["dur"],p["imm"],p["lat"]); su=np.where(age<2,1,p["s"]); i=np.where(age<2,1,p["i"])
        elif name=="rsv-partial": m=rsv(p["m"],p["dur"],.7*p["dur"],.5*p["dur"],p["s1"],p["s2"],p["s3"],p["r2"],p["r3"])
        elif name=="pertussis": m=repeat(p["dur"],p["imm"],p["lat"],p["eta"])
        elif name=="pertussis-boost": m=sirs(p["dur"],p["imm"],stages=2,boost=p["nu"])
        else: m=sirs(p["dur"],p["imm"])
        try: r=solve(m,C,p["R0"],su,i,full=True,s=3 if name=="pertussis" else 4)
        except Exception as e: out.append((name,seed,q,nm,"ERR",repr(e)[:80])); continue
        ev=r["ev"]; o=ev[np.abs(ev.imag)>1e-3]; z=o[np.argmax(o.real)]
        out.append((name,seed,q,nm,int(r["ok"]),r["z"].real,z.real,abs(z.imag),f["re"],f["im"]))
    return out
if __name__=="__main__":
    J=[(n,s) for n in ("rsv-partial","pertussis","rsv-seirs","pertussis-boost","box") for s in(1,2,3,4)]
    with Pool(3) as P, open("results/replay.tsv","w") as F:
        for o in P.imap_unordered(job,J):
            for l in o: F.write("\t".join(map(str,l))+"\n")
            F.flush()
