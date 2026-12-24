"""Counts from results/cities_1.txt."""
import re

n = {}
city = {}
for l in open("results/cities_1.txt"):
    if l[0] == "#":
        continue
    opp = l.split()[2]
    for e, alone, net in re.findall(r"eps=([\d.]+): (\[\[.*?\]\]) -> (\[.*?\])", l):
        alone, net = eval(alone), eval(net)
        c = n.setdefault((opp, e), [0] * 5)
        c[0] += 1
        c[1] += any(a != [1] for a in alone)
        c[2] += net != [1]
        c[3] += net != [1] and all(a == [1] for a in alone)
        c[4] += len(net) > 1
        k = city.setdefault(e, [0, 0, 0, 0])
        k[0] += len(alone)
        k[1] += sum(a != [1] for a in alone)
        k[2] += net != [1]
        k[3] += all(a == [1] for a in alone)
    if "TWO" in l:
        print("two yearly rhythms:", l[:20])
print("opposite seasons, eps: networks | some city alone not only yearly | network not only yearly | network not yearly although all cities alone are | several periods")
for k, v in sorted(n.items()):
    print(*k, v)
print("eps: cities | cities alone not only yearly | networks (of 30) not only yearly | networks with all cities yearly alone")
for k, v in city.items():
    print(k, v)
