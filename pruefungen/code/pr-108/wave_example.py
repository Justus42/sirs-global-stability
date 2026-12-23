"""Concrete waves at 6, 14 and 40 % fatality with human life spans, 2 months to 3.3 years of immunity: exact check, then a run.
Uses the exact programs of the review of pull request 99 (elimination and Hermite form)."""
import sys, os
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pr-099"))
import sympy as sp, numpy as np
from sympy import Rational as Q
from counterexamples import equilibria, charpoly_at, inertia, r0, exact
def example(life, days, imm, fat, R, ph):
    d = [1/Q(v) for v in life]; g = [Q(365)/v for v in days]; x = [1/Q(v) for v in imm]; fat = [Q(v) for v in fat]; R = [Q(v) for v in R]; ph = Q(ph)
    a = [f/(1-f)*(g[i]+d[i]) for i, f in enumerate(fat)]; r = [g[i]+d[i]+a[i] for i in (0, 1)]; c = [1+a[i]/d[i]+g[i]/(d[i]+x[i]) for i in (0, 1)]
    u = [R[i]*(1+a[i]/d[i]*ph)/(1+c[i]*R[i]*ph)-1 for i in (0, 1)]; m = [Q(1), -u[0]/u[1]]       # sizes such that ph is an equilibrium
    b = [Q(1000)]*2; return exact(dict(A=[m[i]*d[i] for i in (0, 1)], d=d, g=g, x=x, a=a, b=b, t=[R[i]*r[i]/b[i] for i in (0, 1)])), fat
for label, arg in {"6 %": (("80","27"), (90, 10), ("1/6","1/6"), ("7/200","3/50"), ("5/2","23/50"), "0.012"),
                   "14 %": (("80","27"), (90, 10), ("2/3","2/3"), ("3/40","7/50"), ("5/2","41/100"), "0.0047"),
                   "40 %": (("80","26"), (90, 10), ("10/3","10/3"), ("23/100","2/5"), ("5/2","2/5"), "0.0012")}.items():
    p, fat = example(*arg); P, eq = equilibria(p); good = [e for e in eq if e[0] != "inadmissible"]
    print(f"{label}: fatality {[str(f) for f in fat]}, sizes ratio {float(p['A'][1]/p['d'][1]/(p['A'][0]/p['d'][0])):.3f}, tau {[round(float(t), 4) for t in p['t']]}, R0 = {float(r0(p)):.4f}, admissible endemic equilibria {len(good)}")
    for e in good:
        cp, J = charpoly_at(p, e); ev = np.linalg.eigvals(np.array(J.evalf(30).tolist(), float)); k = ev[ev.real.argmax()]
        print("   exact (right, left) =", inertia(cp), f"leading eigenvalue {k:.4g} per year")
    q = {k: np.array([float(v) for v in w]) for k, w in p.items()}; q["D"] = np.zeros(2)
    from scipy.integrate import solve_ivp
    def f(t, z):
        S, l, R = z.reshape(3, 2); I = np.exp(l); F = (q["b"]*I).sum()/(q["b"]*(S+I+R)).sum(); inc = q["b"]*q["t"]*S*F
        return np.concatenate([q["A"]-inc-q["d"]*S+q["x"]*R, inc/I-(q["g"]+q["d"]+q["a"]), q["g"]*I-(q["d"]+q["x"])*R])
    y0 = np.array([float(v) for v in good[0]]); I0 = y0[2:4]
    for name, z in (("near", y0*np.array([1, 1, 1.05, 1, 1, 1])), ("far", np.array([*(q["A"]/q["d"]), 1e-3, 1e-3, 0, 0]))):
        z = z.copy(); z[2:4] = np.log(z[2:4]); s = solve_ivp(f, (0, 15000), z, method="LSODA", rtol=1e-9, atol=1e-11, t_eval=np.linspace(9000, 15000, 60001)); I1 = np.exp(s.y[2])/I0[0]; up = s.t[1:][(I1[1:] >= 1) & (I1[:-1] < 1)]
        print(f"   run, start {name}: after 9000 years I_1/I_1* between {I1.min():.3f} and {I1.max():.3f}, period {np.diff(up).mean():.1f} years")
