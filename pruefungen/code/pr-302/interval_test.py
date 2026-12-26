"""Interval primitives of region.cpp (+, -, *, /, exp) against exact fractions and Arb, 100000 random cases.
usage: python interval_test.py DIRECTORY_WITH_region.cpp"""
import os
import random
import subprocess
import sys
import tempfile
from fractions import Fraction as F

from flint import arb, ctx

ctx.prec = 200
MAIN = r'''
int main() { std::fesetround(FE_UPWARD); std::string s; while (std::cin >> s) { double v[4]; v[0] = strtod(s.c_str(), 0);
  for (int i = 1; i < 4; i++) { std::cin >> s; v[i] = strtod(s.c_str(), 0); } I a = mk(v[0], v[1]), b = mk(v[2], v[3]);
  auto p = [](I x) { printf("%a %a ", x.lo(), x.hi()); }; p(a + b); p(a - b); p(a * b);
  if (b.lo() > 0 || b.hi() < 0) p(a / b); else printf("nan nan "); p(expi(a)); puts(""); } }'''
random.seed(7)


def iv():
    a = random.choice([random.uniform(-3, 3), random.gauss(0, 1) * 10 ** random.uniform(-12, 1), 0.0])
    return a, max(a, a + random.choice([0, random.random() * 10 ** random.uniform(-16, 0)]))


L = [(*iv(), *iv()) for _ in range(100000)]
L = [l for l in L if -40 < l[0] and l[1] < 40]
with tempfile.TemporaryDirectory() as d:
    s = open(os.path.join(sys.argv[1], "region.cpp")).read()
    open(d + "/t.cpp", "w").write(s[:s.index("// ---------------------------------------------------------------- model")] + MAIN)
    subprocess.run("g++ -O3 -std=c++17 -frounding-math -ffp-contract=off t.cpp -o t".split(), cwd=d, check=True)
    out = subprocess.run([d + "/t"], input="\n".join(" ".join(x.hex() for x in l) for l in L), text=True, capture_output=True).stdout.split("\n")
bad = [0] * 5
for l, r in zip(L, out):
    x = [None if "nan" in q else float.fromhex(q) for q in r.split()]
    a, b = [F(q) for q in l[:2]], [F(q) for q in l[2:]]
    m = [p * q for p in a for q in b]
    true = [(a[0] + b[0], a[1] + b[1]), (a[0] - b[1], a[1] - b[0]), (min(m), max(m)), None]
    if x[6] is not None:
        m = [p / q for p in a for q in b]
        true[3] = min(m), max(m)
    for k, t in enumerate(true):
        bad[k] += bool(t) and not (F(x[2 * k]) <= t[0] and t[1] <= F(x[2 * k + 1]))
    bad[4] += not (arb(x[8]) <= arb(l[0]).exp() and arb(l[1]).exp() <= arb(x[9]))
print(len(L), "cases, violations of + - * / exp:", bad)
