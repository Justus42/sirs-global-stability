"""Independent recomputation for pull request 312, written before opening the author's code.
The rates are typed in from the table and the definitions in lean/SIRS/AgeStructure/LevelsStatement.lean.
State: shares s, i, r of the people of each age, on age nodes k*h. One step of length h moves everybody one node
up and solves the linear ODE of the age class exactly, with the level averaged over the step.
"""
import sys
import numpy as np


OMEGA = 70


def suscept(a):
    if a < 20: return 1 / 20
    if a < 21: return 1e-8
    if a < 22: return 400.0
    if a < 24: return 1e-8
    if a < 44: return 1 / 20
    return 1e-8

def gamma(a): return 8.0 if 20 <= a < 21 or 23 <= a < 24 else 0.0
def delta(a): return 8.0 if 22 <= a < 23 else 0.0
def pop(a): return np.where(a < 44, 1.0, (70 - a) / 26)     # B = 1, survival from mu = 1/(70-a)


class Grid:
    def __init__(self, n):                                   # n steps per year
        self.n, self.h = n, 1 / n
        self.a = np.arange(OMEGA * n + 1) / n
        mid = (self.a[:-1] + self.a[1:]) / 2
        self.b = np.array([suscept(x) for x in mid])
        self.g = np.array([gamma(x) for x in mid])
        self.d = np.array([delta(x) for x in mid])
        self.N = pop(self.a)
        trap = np.full(len(self.a), self.h); trap[[0, -1]] /= 2
        self.w_all = trap * self.N
        self.total = self.w_all.sum()
        w = np.zeros(len(self.a))
        w[22 * n:23 * n + 1] += 1 / 40 * self.h; w[[22 * n, 23 * n]] -= 1 / 40 * self.h / 2
        v = np.zeros(len(self.a))
        v[44 * n:] += 4 / 13 * self.h; v[[44 * n, -1]] -= 4 / 13 * self.h / 2
        self.w22, self.w44 = w * self.N, v * self.N
        self.w_level = self.w22 + self.w44

    def advance(self, s, i, r, J):
        """s, i, r at the start of each age interval -> at its end, for the constant level J."""
        h, l, g, d = self.h, self.b * J, self.g, self.d
        el, eg, ed = np.exp(-l * h), np.exp(-g * h), np.exp(-d * h)
        # recovery and loss of immunity never act at the same age
        s1 = s * el + np.where(d > 0, r * d * (el - ed) / np.where(d > 0, d - l, 1), 0)
        r1 = np.where(d > 0, r * ed, r)
        i1 = 1 - s1 - r1
        ig = i * eg + s * l * (el - eg) / np.where(g > 0, g - l, 1)
        i1 = np.where(g > 0, ig, i1)
        r1 = np.where(g > 0, 1 - s1 - ig, r1)
        return s1, i1, r1

    def stationary(self, J):
        s, i, r = [1.0], [0.0], [0.0]
        el, eg, ed = np.exp(-self.b * J * self.h), np.exp(-self.g * self.h), np.exp(-self.d * self.h)
        for k in range(len(self.b)):
            l, g, d, S, I, R = self.b[k] * J, self.g[k], self.d[k], s[-1], i[-1], r[-1]
            if g > 0:
                S1 = S * el[k]; I1 = I * eg[k] + S * l * (el[k] - eg[k]) / (g - l); R1 = 1 - S1 - I1
            elif d > 0:
                R1 = R * ed[k]; S1 = S * el[k] + R * d * (el[k] - ed[k]) / (d - l); I1 = 1 - S1 - R1
            else:
                S1 = S * el[k]; R1 = R; I1 = 1 - S1 - R1
            s.append(S1); i.append(I1); r.append(R1)
        return np.array(s), np.array(i), np.array(r)


def equilibria(G):
    f = lambda J: G.w_level @ G.stationary(J)[1] / J - 1
    Js = np.geomspace(1e-4, 6, 160)
    v = [f(J) for J in Js]
    out = []
    for x, y, p, q in zip(Js, Js[1:], v, v[1:]):
        if p * q < 0:
            for _ in range(45):
                m = (x * y) ** .5
                if f(m) * p > 0: x = m
                else: y = m
            out.append(x)
    return out, f(1e-9) + 1


def run(G, start, T):
    s = np.full(len(G.a), 1 - start); i = np.full(len(G.a), start); r = np.zeros(len(G.a))
    s[0], i[0] = 1, 0
    J = G.w_level @ np.full(len(G.a), start)
    share, level = [start * 100], [J]
    for _ in range(int(T * G.n)):
        K = J
        for _ in range(3):
            s1, i1, r1 = G.advance(s[:-1], i[:-1], r[:-1], (J + K) / 2)
            K = G.w_level[1:] @ i1
        s = np.concatenate([[1], s1]); i = np.concatenate([[0], i1]); r = np.concatenate([[0], r1]); J = K
        share.append(100 * (G.w_all @ i) / G.total); level.append(J)
    return np.array(share), np.array(level), i, r


def inside70(G, level, lo, hi):
    """first time t0+70 with the level in [lo, hi] on [t0, t0+70], and whether it stays inside afterwards"""
    bad = np.flatnonzero((level < lo) | (level > hi))
    last = bad[-1] if len(bad) else -1
    c = 0
    for k, x in enumerate(level):
        c = c + 1 if lo <= x <= hi else 0
        if c == 70 * G.n + 1: return k / G.n, last / G.n
    return None, last / G.n


if __name__ == '__main__':
    for n in [int(x) for x in sys.argv[1:]] or [50, 100, 200]:
        G = Grid(n)
        eq, R0 = equilibria(G)
        print(f'steps per year {n}: population/B {G.total:.4f}, R0 {R0:.4f}')
        prof = []
        for J in eq:
            s, i, r = G.stationary(J); prof.append((i, r))
            at = lambda x: round(100 * i[int(x * n)], 2)
            print(f'  equilibrium level {J:.5f}: infected {100 * (G.w_all @ i) / G.total:.2f} %, part of the level from '
                  f'age 22: {G.w22 @ i / J:.3f}; infected in % at age 10,20,20.5,21,21.5,22.5,23,24,30,44,60:',
                  [at(x) for x in (10, 20, 20.5, 21, 21.5, 22.5, 23, 24, 30, 44, 60)])
            print('     immune in % at age 20,21,22,23,24,60:', [round(100 * r[int(x * n)], 2) for x in (20, 21, 22, 23, 24, 60)])
        for start, (lo, hi), (ie, re) in ((.01, (1/50, 1/20), prof[0]), (.20, (3, 5), prof[-1])):
            sh, lv, i, r = run(G, start, 300)
            print(f'  start {start:.0%}: infected % at years 0,1,10,25,37,50,75,100,150,200,250,300:',
                  [round(float(sh[t * n]), 2) for t in (0, 1, 10, 25, 37, 50, 75, 100, 150, 200, 250, 300)])
            print(f'     level at the same times:', [round(float(lv[t * n]), 4) for t in (0, 1, 10, 25, 37, 50, 75, 100, 150, 200, 250, 300)])
            print(f'     70 years in [{lo:.2f},{hi:.2f}] since year %s, last outside at year %s' % inside70(G, lv, lo, hi),
                  f'; at year 300 largest distance to the equilibrium: i {abs(i - ie).max():.1e}, r {abs(r - re).max():.1e}')
    G = Grid(50)
    print('end after 400 years for other starts (same share at every age, nobody immune):',
          {f'{p}%': round(float(run(G, p / 100, 400)[0][-1]), 1) for p in (.1, 1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 50, 90, 100)})
