"""Reads the curves back from the pixels of zwei-bevoelkerungen.png and compares them with recompute.py.
Usage: python3 compare_picture.py <picture>"""
import sys
import numpy as np
from PIL import Image
from recompute import Grid, equilibria, run

px = np.asarray(Image.open(sys.argv[1]).convert('RGB')).astype(int)
dark = px.sum(2) < 150
COL = {'orange': (0xc2, 0x61, 0x1a), 'blue': (0x1f, 0x6f, 0xb4)}
mask = {k: np.abs(px - np.array(c)).sum(2) < 40 for k, c in COL.items()}
H, W = dark.shape

def runs(v):
    k = np.flatnonzero(np.diff(np.r_[0, v.astype(int), 0]))
    return [((p + q - 1) / 2) for p, q in zip(k[::2], k[1::2])]

def axes(x_lo, x_hi):
    """tick positions: axis lines are the longest dark column and row, ticks stick out by some pixels"""
    sub = dark[:, x_lo:x_hi]
    col = x_lo + int(np.argmax(sub.sum(0))); row = int(np.argmax(sub.sum(1)))
    return runs(dark[row + 5, col:x_hi]), runs(dark[:row + 4, col - 5]), col

G = Grid(50); eq, _ = equilibria(G)
for name, lo, hi, xt, yt in (('a', 60, 1110, (0, 250), (100, 0)), ('b', 1200, W, (0, 70), (100, 0))):
    xs, ys, off = axes(lo, hi)
    x0, x1, y0, y1 = xs[0] + off, xs[-1] + off, ys[-1], ys[0]
    print(name, 'ticks found: x', len(xs), 'y', len(ys))
    X = lambda c: xt[0] + (c - x0) / (x1 - x0) * (xt[1] - xt[0])
    Y = lambda r: (y0 - r) / (y0 - y1) * 100
    for col, start, J in (('orange', .20, eq[-1]), ('blue', .01, eq[0])):
        if name == 'a':
            xx = np.arange(250 * G.n + 1) / G.n; yy = run(G, start, 250)[0]
        else:
            xx = G.a; yy = 100 * G.stationary(J)[1]
        d = []
        for c in range(int(x0) + 6, int(x1) - 3):
            x = X(c); y = np.interp(x, xx, yy)
            if name == 'a' and min(abs(x - 143), abs(x - 168.2)) < 4: continue         # the two circles
            if name == 'b' and (19.8 < x < 24.2 or x > 46): continue                   # vertical parts and labels, seen by eye
            if abs(np.interp(x + .4, xx, yy) - np.interp(x - .4, xx, yy)) > 4: continue       # steep: a column is no value
            r = [q for q in runs(mask[col][:, c]) if abs(Y(q) - y) < 6]
            if r: d.append(min((Y(q) - y for q in r), key=abs))
        print(f'  {col}: {len(d)} pixel columns, largest difference {max(map(abs, d)):.2f}, mean {np.mean(d):+.2f} percentage points')
