"""Counts for the report from results/scan*.txt."""
import sys
for name in ("scan", "scan_leaky"):
    rows = []
    for l in open(f"results/{name}.txt").read().splitlines()[1:]:
        p = l.split("|"); k = tuple(map(float, p[0].split())); rows.append((k, [tuple(map(float, q.split())) for q in p[1:]]))
    print("==", name, len(rows), "combinations")
    end = [r for r in rows if r[1][0][0] > 0]
    print("endemic with random intervals:", len(end))
    lower = sum(r[1][3][0] < r[1][0][0] for r in end)
    print("regular (cv 0.1) gives fewer infected in", lower, "of these; eliminated by regular:", sum(r[1][3][0] == 0 for r in end))
    for i, cv in enumerate(("1", "0.5", "0.25", "0.1")):
        print(f" cv {cv}: endemic {sum(r[1][i][0] > 0 for r in rows)}, unstable {sum(r[1][i][1] > 0 for r in rows)}")
    print(" cx: both endemic / unstable random / unstable regular / regular only / random only")
    for cx in (1, .7, .5, .35, .25):
        s = [r for r in rows if r[0][2] == cx and r[1][0][0] > 0 and r[1][3][0] > 0]
        a = [r[1][0][1] > 0 for r in s]; b = [r[1][3][1] > 0 for r in s]
        print("  ", cx, len(s), sum(a), sum(b), sum(y and not x for x, y in zip(a, b)), sum(x and not y for x, y in zip(a, b)))
    print(" cases with cx >= 0.5, regular unstable (R0, T, cx, doses): infected random -> regular")
    for r in rows:
        if r[0][2] >= .5 and r[1][3][1] > 0:
            print("  ", r[0], f"{r[1][0][0]:.3f} -> {r[1][3][0]:.3f}", "random unstable" if r[1][0][1] else "")
