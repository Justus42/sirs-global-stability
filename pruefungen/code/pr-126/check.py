"""Numerische Prüfung von PR 126. Aufruf: check.py control|R0|equil|sim|low [Anzahl] [Seed]. Gleitkomma, nur Hinweise."""
import sys, warnings
from collections import Counter
from multiprocessing import Pool
import numpy as np
from scipy.integrate import solve_ivp
from model import *

warnings.filterwarnings("ignore")


def settle(f, u0, target, slow, tol=1e-4, rounds=20, atol=1e-13):
    """Läuft f von u0 nach target? Zeit in Vielfachen der langsamsten Rate."""
    T, u = 12 / slow, u0
    for _ in range(rounds):
        u = solve_ivp(f, (0, T), u, method="LSODA", rtol=1e-8, atol=atol).y[:, -1]
        d = np.max(abs(u - target)) / max(1, np.max(abs(target)))
        if d < tol:
            return True, d
    return False, d


def control(_):
    """Positivkontrolle: eine Stadt, m Immunstufen. Ab vielen Stufen schwingt das Modell, `settle` muss das merken."""
    out = []
    for m in (1, 2, 20):   # mittlere Immunität 10, R0 = 2,5
        beta, gam, d = 2.5, 1., .1 * m
        x = gam / beta; y = (1 - x) / (1 + m * gam / d)
        eq = np.concatenate([[x, y], np.full(m, gam * y / d)])
        def f(t, u, m=m, d=d):
            J = beta * u[0] * u[1]; z = u[2:]
            return np.concatenate([[d * z[-1] - J, J - gam * u[1]], gam * u[1:2] - d * z[:1], d * (z[:-1] - z[1:])])
        A = np.array([(f(0, eq + h) - f(0, eq - h)) / 2e-6 for h in 1e-6 * np.eye(m + 2)]).T
        lam = np.sort(np.linalg.eigvals(A).real)
        lam = np.delete(lam, np.argmin(abs(lam)))   # Erhaltungsgröße
        u0 = eq.copy(); u0[0] += .5 * y; u0[1] *= .5
        out.append((m, lam[-1], settle(f, u0, eq, max(-lam[-1], .01))[0]))
    return out


def pick(rng, n):
    return [str(rng.choice(["Z", "Z", "B", "B", "K", "closed"])) for _ in range(n)]


def starts(rng, net, e, i):
    n = net.n
    x, y, z = rng.random((3, n)) * rng.choice([.1, 1, 5], (3, n))
    if i % 3 == 0:          # nahe y = 0, Infektion nur in einer Stadt
        x, _, z = net.city(np.zeros(n)); y = np.zeros(n); y[rng.integers(n)] = 1e-6
    if i % 3 == 1:          # Rand: x = 0 oder z = 0, y klein
        x = x * (rng.random(n) < .5); z = z * (rng.random(n) < .5); y *= 1e-3
    s = x + y + z + 1e-300
    f = np.where(net.closed, 1 / s, 1)
    x, y, z = x * f, y * f, z * f
    bad = net.closed & (x + y + z < .5)
    x = np.where(bad, 1., x)
    return np.concatenate([x, y, z])


def one(arg):
    mode, seed = arg
    rng = np.random.default_rng([126, seed])
    n = int(rng.integers(1, 5))
    if mode == "low":
        net = random_net(rng, n, pick(rng, n), rng.uniform(.3, .97) if seed % 5 else 1.0)
        x, y, z = net.city(np.zeros(n)); e = np.concatenate([x, y, z])
        A = net.jac(np.concatenate([x, np.full(n, 0), z]) + 0)
        # einseitig in y: Sättigung ist für y<0 nicht im Modell, daher J von Hand
        A[n:2*n, n:2*n] = x[:, None] * net.W - np.diag(net.r); A[:n, n:2*n] = -x[:, None] * net.W
        ev = np.linalg.eigvals(A).real
        ev = np.sort(ev)
        nz = ev[abs(ev) > 1e-7 * max(net.r.max(), 1)]
        slow = -nz.max()
        crit = seed % 5 == 0
        F = net.fix(np.full(n, 1e3 * net.W.max()), 3000)
        ok, d = settle(net.rhs, starts(rng, net, e, seed), e, slow / (200 if crit else 1), 3e-2 if crit else 1e-4)
        return ("krit" if crit else "unter", ok, d, bool(crit or net.city(F)[1].max() < 1e-6), seed)
    want = pick(rng, n)
    R0 = float(np.exp(rng.uniform(np.log(1.02), np.log(1.6)))) if "B" in want else float(np.exp(rng.uniform(np.log(1.05), np.log(30))))
    net = random_net(rng, n, want, R0)
    F = net.fix(np.full(n, 1e3 * net.W.max()))
    F2 = net.fix(net.force(net.city(np.zeros(n))[0] * 0 + 1e-9))
    x, y, z = net.city(F); e = np.concatenate([x, y, z])
    if not (np.min(y) > 1e-10):
        return ("klein", True, 0., True, seed)
    uniq = np.max(abs(F - F2) / F) < 1e-6
    res = np.max(abs(net.rhs(0, e))) / max(1, net.r.max())
    A = net.jac(e); ev = np.linalg.eigvals(A).real
    ev = np.sort(ev)
    c = int(net.closed.sum()); ev2 = np.delete(ev, np.argsort(abs(ev))[:c]) if c else ev
    slow = -ev2.max()
    if mode == "equil":
        return ("n%d" % n, bool(slow > 0 and res < 1e-8), slow, uniq, seed)
    k, B = net.ratio(), net.B(x, F)
    lab = "".join(sorted("c" if net.closed[i] else "K" if k[i] <= 1 else "Z" if k[i] <= 2 else "B" if B[i] else "-" for i in range(n)))
    cat = "offen" if "-" in lab else ("gemischt " if len(set(lab)) > 1 else "nur ") + "".join(sorted(set(lab)))
    # kurz über der Schwelle wächst die Infektion von y = 0 weg sehr langsam, das gehört in die Laufzeit
    x0 = net.city(np.zeros(n))[0]
    grow = np.linalg.eigvals(x0[:, None] * net.W - np.diag(net.r)).real.max()
    ok, d = settle(net.rhs, starts(rng, net, e, seed), e, min(slow, grow))
    return (cat, ok, d, uniq, seed)


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "control":
        for m, l, ok in control(0):
            print(f"Immunstufen {m}: größter Realteil {l:+.4f}, läuft ins Gleichgewicht: {ok}")
        sys.exit()
    N = int(sys.argv[2])
    with Pool() as p:
        res = p.map(one, [(mode, s) for s in range(N)], chunksize=8)
    tot, bad, nu = Counter(), Counter(), Counter()
    for cat, ok, d, u, seed in res:
        tot[cat] += 1; bad[cat] += not ok; nu[cat] += not u
        if not ok or not u:
            print("AUFFÄLLIG", cat, "seed", seed, "Abstand/Rate %.2e" % d, "eindeutig", u)
    for c in sorted(tot):
        print(f"{c:18s} Netze {tot[c]:5d}  nicht angekommen/instabil {bad[c]}  nicht eindeutig {nu[c]}")
