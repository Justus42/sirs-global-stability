"""Repeat every case of the scan whose eigenvalue count was not clean (after winding() learned to extend
its path until the determinant is close to its limit) and replace the line in results/scan."""
import glob
import os
import subprocess
import sys

jobs = []
for f in sorted(glob.glob("results/scan/*.tsv")):
    lines = open(f).read().splitlines()
    for i, l in enumerate(lines):
        if "ok=1\t" not in l or "count_ok=1" not in l:
            jobs.append((f, i, l.split("\t")[:3]))
print(len(jobs), "cases to repeat")
P = {}
for w in range(0, len(jobs), 4):
    run = [subprocess.Popen([sys.executable, "scan.py", s, seed, str(int(q) + 1), q], stdout=subprocess.PIPE, text=True)
           for _, _, (s, seed, q) in jobs[w:w + 4]]
    for (f, i, key), r in zip(jobs[w:w + 4], run):
        new = r.communicate()[0].splitlines()[0]
        lines = open(f).read().splitlines()
        assert lines[i].split("\t")[:3] == key == new.split("\t")[:3]
        lines[i] = new
        open(f, "w").write("\n".join(lines) + "\n")
