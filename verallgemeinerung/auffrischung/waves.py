"""Wave heights from the direct simulation. The interval M is the one that gives D doses per year in the equilibrium.
A wave uses fewer doses than that (infected people start a new interval), so the random policy it is compared with
gets exactly the doses the wave really used. Two starts per case (1 % and 20 % infected). Usage: waves.py SIM_BINARY"""
import subprocess, sys
from multiprocessing import Pool
from model import City
SIM = sys.argv[1] if len(sys.argv) > 1 else "./simulate"
BIO = [(3, 365, .5, .5), (2, 365, 1, .5), (2, 365, .7, .5), (3, 730, 1, .5), (5, 365, .7, 1), (3, 182.5, .5, 1), (3, 730, .5, .25), (8, 365, .5, 1)]


def run(R0, T, cx, M, cv, grad, start, imp=0, years=240):
    y0, p0 = start
    line = f"x {R0} {T} {cx} 7 {M:.6f} {cv} 1.0 {years} {y0} {p0} {imp} {grad}\n"
    v = subprocess.run([SIM], input=line, capture_output=True, text=True).stdout.split()
    return dict(zip(("mean", "max", "min", "doses", "m1", "m2", "period"), map(float, v[1:])))


def job(a):
    grad, (R0, T, cx, D), cv, imp = a
    e = City(R0, T, cx, cv=cv, amax=32768 if cv == 1 else 16384, leaky=bool(grad)).for_doses(D / 365)
    if e is None: return a, None
    rnd = City(R0, T, cx, cv=1, amax=32768, leaky=bool(grad))
    out = []
    for start in ((.01, 1), (.2, 1)):
        r = run(R0, T, cx, e["M"], cv, grad, start, imp)
        out.append((r, rnd.for_doses(r["doses"] / 365)["y"]))
    return a, (e, out)


if __name__ == "__main__":
    jobs = [(g, b, cv, 0) for g in (0, 1) for b in BIO for cv in (.5, .25, .2, .15, .1)]
    jobs += [(g, b, .1, 1e-7) for g in (0, 1) for b in BIO]
    print("grad R0 T cx D cv import | interval d, equilibrium % | per start: mean %, peak %, trough %, period d, doses used, infected % with random intervals and as many doses")
    with Pool(4) as p:
        for (g, b, cv, imp), res in p.imap(job, jobs):
            if res is None: print(g, *b, cv, imp, "| eliminated", flush=True); continue
            e, out = res
            print(g, *b, cv, imp, f"| {e['M']:.0f} {100*e['y']:.3f} |", " | ".join(f"{100*r['mean']:.3f} {100*r['max']:.3f} {100*r['min']:.2g} {r['period']:.0f} {r['doses']:.3f} {100*y:.3f}" for r, y in out), flush=True)
