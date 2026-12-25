"""Independent numerical check for PR 289 (a hint, not a proof). Written from the rate table in LevelsStatement.lean,
without looking at simulate.py / equilibria.py of the author.

Shares s, i, r along birth cohorts, time step = age step, exact exponentials within a step (Strang splitting).
Level V = 1/40 * mean of i over ages 22..23 + 4/13 * int_44^70 (70-a)/26 * i da."""
import numpy as np
n = 40                      # cells per year
N = 70 * n
h = 1 / n
a = (np.arange(N) + .5) * h
b = np.where(a < 20, 1/20, np.where(a < 21, 1e-8, np.where(a < 22, 400., np.where(a < 24, 1e-8, np.where(a < 44, 1/20, 1e-8)))))
g = np.where(((a > 20) & (a < 21)) | ((a > 23) & (a < 24)), 8., 0.)
w = np.where((a > 22) & (a < 23), 8., 0.)
H = np.where((a > 22) & (a < 23), 1/40, np.where(a > 44, 4/13 * (70 - a) / 26, 0.))
Eg, Ew = np.exp(-g*h), np.exp(-w*h)
level = lambda i: h * (H @ i)

def cell(s, i, r, J, k=slice(None)):
    x = np.exp(-b[k]*J*h/2)
    i = i + s*(1-x); s = s*x
    i, r = i*Eg[k], r + i*(1-Eg[k])
    r, s = r*Ew[k], s + r*(1-Ew[k])
    return s*x, i + s*(1-x), r

def life(J):                # equilibrium profile (values at cell midpoints ~ averages of the cell ends)
    s, i, r = 1., 0., 0.; out = np.empty((3, N))
    for k in range(N):
        t = cell(s, i, r, J, k); out[:, k] = [(s+t[0])/2, (i+t[1])/2, (r+t[2])/2]; s, i, r = t
    return out
G = lambda J: level(life(J)[1])

def solve(lo, hi):
    f = lambda J: G(J) - J
    up = f(lo) > 0
    for _ in range(45):
        m = (lo+hi)/2
        if (f(m) > 0) == up: lo = m
        else: hi = m
    return (lo+hi)/2

def run(st, years):         # cells hold cohorts; each step they age by one cell
    s, i, r = (x.copy() for x in st); V = []
    for _ in range(int(years*n)):
        J = level(i); V.append(J)
        s, i, r = cell(s, i, r, J)
        # average with the neighbour keeps the midpoint convention: shift by one cell
        s = np.concatenate(([1.], s[:-1])); i = np.concatenate(([0.], i[:-1])); r = np.concatenate(([0.], r[:-1]))
    return np.array(V), (s, i, r)

# R0 = int H(a) int_0^a b(t) exp(-int_t^a g) dt da
A = 0.; R0 = 0.
for k in range(N):
    A2 = A*Eg[k] + (b[k]*h if g[k] == 0 else b[k]*(1-Eg[k])/g[k]); R0 += H[k]*h*(A+A2)/2; A = A2
print(f"R0 = {R0:.4f}")
eq = [solve(1/50, 1/20), solve(1/20, 3), solve(3, 5)]
print("equilibrium levels:", [round(x, 5) for x in eq])
xs = np.concatenate([np.geomspace(1e-6, .3, 60), np.linspace(.3, 5, 60)])
sg = np.sign([G(x)-x for x in xs]); print("sign changes of G(J)-J on (0,5]:", int((sg[1:] != sg[:-1]).sum()))
# positive control: the unperturbed equilibria on the time grid
for J in eq[::2]:
    V, _ = run(life(J), 70); print(f"control: start at the equilibrium {J:.5f}, level after 70 years {V[-1]:.5f}, largest drift {abs(V-J).max():.1e}")
rng = np.random.default_rng(1)
def starts(P, eps):
    """extreme states within eps of P: 0 <= s,i,r, sum 1, every |difference| <= eps"""
    s, i, r = P
    d = np.minimum(eps, i); y = np.minimum(d, eps); yield "fewer infected, now immune", (s, i-y, r+y)
    yield "fewer infected, now susceptible", (s+y, i-y, r)
    u = np.minimum(eps, s+r); us = np.minimum(u, s); yield "more infected", (s-us, i+u, r-(u-us))
    ur = np.minimum(u, r); yield "more infected, from the immune", (s-(u-ur), i+u, r-ur)
    for m in range(4):
        q = np.repeat(rng.uniform(-eps, eps, (2, 140)), n//2, axis=1)
        j = np.clip(i+q[0], 0, 1); t = np.clip(s+q[1], 0, 1-j); z = 1-j-t
        ok = np.abs(z-r) <= eps
        yield f"random {m}", tuple(np.where(ok, p, o) for p, o in zip((t, j, z), (s, i, r)))
for name, J, eps, lo, hi in (("low", eq[0], 1/1100, 1/50, 1/20), ("high", eq[2], 1/7, 3, 5)):
    P = life(J)
    for lab, st in starts(P, eps):
        assert max(abs(x-y).max() for x, y in zip(st, P)) <= eps+1e-12 and min(x.min() for x in st) >= -1e-12
        V, _ = run(st, 350)
        print(f"{name}, {lab}: level in [{V.min():.4f}, {V.max():.4f}], inside window {bool(V.min() >= lo and V.max() <= hi)}, at the end {V[-1]:.5f}")
# outside the regions the limit can differ: the sizes matter
for name, J, e in (("low", eq[0], .3), ("high", eq[2], .95)):
    for lab, st in starts(life(J), e):
        if lab.startswith("random"): continue
        V, _ = run(st, 1400); print(f"control, {name} with deviation {e}, {lab}: level at the end {V[-1]:.5f}")
