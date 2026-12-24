"""Does the effect depend on who is vaccinated, on the shape of the infectious period or on a latent period?
Stage model, same number of doses. kv = 1 random, 4 medium, 100 regular intervals (CV 1, 0.5, 0.1)."""
import numpy as np
from multiprocessing import Pool
from stages import Stages

BIO = [(2, 365, 1, .5), (2, 730, 1, .25), (3, 730, 1, .5), (3, 365, 4, .5), (3, 365, 2, .5), (2, 365, 2, .5), (5, 365, 2, 1), (3, 182.5, 4, 1)]
VAR = [("reset", {}), ("unprotected", {}), ("calendar", {}), ("reset", dict(ki=3)), ("reset", dict(DE=3.0, ke=2))]


def job(a):
    (R0, T, kx, D), (rule, kw) = a
    out = []
    for kv in (1, 4, 100):
        if rule == "calendar" and kv == 100 and kx > 2: kv = 49
        s = Stages(rule, T, kx, kv, **kw); e = s.for_doses(R0, D / 365)
        if e is None: out.append("eliminated".rjust(30)); continue
        ev = s.eigen(e); l = ev[np.argmax(ev.real + (abs(ev.imag) < 1e-9) * -1)]
        out.append(f"{100*e['y']:7.3f} {'UNSTABLE' if ev.real.max() > 0 else 'stable  '} {365*l.real:+7.3f}/yr")
    return a, out


if __name__ == "__main__":
    print("infected %, equilibrium, growth of the leading oscillation per year; for intervals random | medium | regular")
    with Pool(4) as p:
        for a, out in p.imap(job, [(b, v) for v in VAR for b in BIO]):
            (R0, T, kx, D), (rule, kw) = a
            print(f"{rule:12s}{str(kw):24s} R0={R0} T={T:<6} cx={kx**-.5:.2f} doses/yr={D:<5}|", " | ".join(out), flush=True)
