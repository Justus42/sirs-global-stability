#!/usr/bin/env bash
# Usage: check.sh PATH/TO/lean. Compiles Plain.lean.txt and Extra.lean.txt, prints their axioms, runs the axiom audit over
# all modules of `SIRS` that `SIRS.MixedProtection.MainAll` uses, and `leanchecker` for the five new files.
# Needs `lean` 4.37.1 and a finished `lake build SIRS.MixedProtection.MainAll`. About a minute.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cp "$here/Plain.lean.txt" "$T/Plain.lean"; cp "$here/Extra.lean.txt" "$T/Extra.lean"; cd "$1"
export LEAN_PATH=$(ls -d "$PWD"/.lake/packages/*/.lake/build/lib/lean | paste -sd:):$PWD/.lake/build/lib/lean:$T
for f in Plain Extra; do lean -R "$T" -o "$T/$f.olean" -i "$T/$f.ilean" "$T/$f.lean"; done
{ echo "import Extra"
  echo "#check (SIRS.MixedProtection.settlingAlways : SIRS.MixedProtection.SettlingAlways)"
  for t in settlingAlways gap_always later_bound pointwise; do echo "#print axioms SIRS.MixedProtection.$t"; done
  for t in prot_eq mean_eq settles ordinary contains_settling not_empty rare_new infected_needed; do echo "#print axioms PrueferMix.$t"; done
} > "$T/A.lean"; lean "$T/A.lean"
mods=$(python3 -I - "$PWD" <<'P'
import re, sys
seen, todo = set(), ['SIRS.MixedProtection.MainAll']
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
for m in Pointwise Shape StatementAll EnergyAll MainAll; do
  leanchecker "SIRS.MixedProtection.$m" && echo "leanchecker $m: ok"; done
