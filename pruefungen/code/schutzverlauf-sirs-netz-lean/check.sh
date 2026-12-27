#!/usr/bin/env bash
# Usage: check.sh PATH/TO/lean. Compiles Plain.lean.txt and Extra.lean.txt, prints their axioms, runs the axiom audit over
# all modules of `SIRS` that `SIRS.InfectionNetwork.Controls` uses, and `leanchecker` for the seven new files.
# Needs `lean` 4.37.1 and a finished `lake build SIRS.InfectionNetwork.Controls`. About a minute.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cp "$here/Plain.lean.txt" "$T/Plain.lean"; cp "$here/Extra.lean.txt" "$T/Extra.lean"; cd "$1"
export LEAN_PATH=$(ls -d "$PWD"/.lake/packages/*/.lake/build/lib/lean | paste -sd:):$PWD/.lake/build/lib/lean:$T
for f in Plain Extra; do lean -R "$T" -o "$T/$f.olean" -i "$T/$f.ilean" "$T/$f.lean"; done
{ echo "import Extra"
  for t in exactlyOneCourse endemicLevel settling onePopulation constantCourse exampleTheorem; do
    echo "#print axioms SIRS.InfectionNetwork.$t"; done
  for t in one_course settles supercritical_iff ordinary rest_unique two_cities; do echo "#print axioms PrueferNetz.$t"; done
} > "$T/A.lean"; lean "$T/A.lean"
mods=$(python3 -I - "$PWD" <<'P'
import re, sys
seen, todo = set(), ['SIRS.InfectionNetwork.Controls']
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m)
    for l in open(sys.argv[1] + '/' + m.replace('.', '/') + '.lean'):
        g = re.match(r'\s*(?:public |private |meta )*import (?:all )?(SIRS\S*)', l)
        if g: todo.append(g.group(1))
print(*sorted(seen))
P
)
lean --run scripts/AxiomAudit.lean $mods
for m in Statement Existence Spread Core Convergence Main Controls; do
  leanchecker "SIRS.InfectionNetwork.$m" && echo "leanchecker $m: ok"; done
