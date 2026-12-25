"""Search for a counterexample to the conjecture in BERICHT.md: protection scatter cx >= 0.71 and interval scatter cv >= 0.25
give a stable equilibrium. Random R0 in 1.1..20, T / infectious period in 5..3000, infected share 0.5..97 % of the level
without vaccination (log-uniform). Positive control: the same search at cv = 0.1, where instability is known."""
import numpy as np
from multiprocessing import Pool
from model import City
from threshold import at_level


def job(a):
    leaky, cx, cv, seed = a
    r = np.random.default_rng([seed, int(1000 * cx), int(1000 * cv), leaky]); hit = []; n = 0
    for _ in range(150):
        R0, f = 1 + .1 * 190 ** r.random(), 5 * 600 ** r.random(); T = 7 * f
        h = min(T / 1000, 3.); c = City(R0, T, cx, cv=cv, h=h, leaky=bool(leaky), amax=T * 25)
        F0 = City(R0, T, cx, h=h, leaky=bool(leaky), amax=T * 40).equilibrium(np.inf)["F"]
        e = at_level(c, F0 * .005 * 194 ** r.random())
        if e is None or e["M"] * (1 + 9 * cv) > c.n * h: continue
        n += 1
        if round(c.stability(e, pad=2 ** 17, want_root=False)[0]) > 0: hit.append((round(R0, 2), round(f), round(e["M"] / T, 2)))
    return a, n, hit


if __name__ == "__main__":
    J = [(l, cx, cv, s) for cv in (.1, .2, .25, .35) for l in (0, 1) for cx in (.7072, 1) for s in range(4)]
    out = {}
    with Pool(4) as p:
        for (l, cx, cv, s), n, hit in p.imap_unordered(job, J, chunksize=1):
            o = out.setdefault((cv, l, cx), [0, []]); o[0] += n; o[1] += hit
    for (cv, l, cx), (n, hit) in sorted(out.items()):
        print(f"interval cv {cv} protection cx {cx} {'gradual' if l else 'all-or-nothing'}: {len(hit)} unstable of {n}", "e.g. (R0, T/infectious, M/T)" if hit else "", *sorted(hit)[:4])
