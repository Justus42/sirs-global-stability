#!/usr/bin/env bash
# Changed statements must make the proofs fail. Usage: controls.sh LEAN_DIR (with everything built) WORK_DIR
# Every control changes only Statement.lean, in a copy, and builds SIRS.InfectionResponse.Controls.
src="$1"; w="$2"; S=SIRS/InfectionResponse/Statement.lean
rm -rf "$w"; mkdir -p "$w/.lake"
cp -r "$src"/{SIRS,SIRS.lean,lakefile.toml,lake-manifest.json,lean-toolchain} "$w/"; cp -a "$src/.lake/build" "$w/.lake/"
ln -s "$(readlink -f "$src/.lake/packages")" "$w/.lake/packages"; cd "$w"; cp $S /tmp/Statement.orig
try() { # try accept|reject name python-replacement-old new
  cp /tmp/Statement.orig $S
  python3 - "$S" "$3" "$4" <<'P' || { echo "CONTROL BROKEN: $2"; return; }
import sys
f, old, new = sys.argv[1:]
t = open(f).read()
if old not in t: sys.exit(1)
open(f, 'w').write(t.replace(old, new))
P
  if out=$(lake build SIRS.InfectionResponse.Controls 2>&1); then r=accept; else r=reject; fi
  [ $r = "$1" ] && ok=ok || ok="UNEXPECTED"
  echo "$ok, ${r}ed: $2 | $(grep -m1 -E 'error: SIRS' <<<"$out" | cut -c1-170)"
}
try accept 'control of the controls: only a comment changed' 'Only the values at `0 ≤ x` matter.' 'Only the values at `0 ≤ x` matter!'
try reject 'EndemicLevel and Settling with 1 ≤ R0' 'IsIrreducible → 1 < N.R0' 'IsIrreducible → 1 ≤ N.R0'
try reject 'EndemicLevel and Settling without irreducibility' 'N.net.nextGen.IsIrreducible → 1 < N.R0' 'True → 1 < N.R0'
try reject 'Settling without infection at the start' '(∃ i, (A i).Infected) →' 'True →'
try reject 'R0 without the slopes r i' 'N.r i * N.net.nextGen i j' 'N.net.nextGen i j'
try reject 'OnePopulation: susceptible fraction with F₁ in the place of g F₁' '(𝓝 (1 / (1 + P.duration * g F₁)))' '(𝓝 (1 / (1 + P.duration * F₁)))'
try reject 'OnePopulation: F tends to g F₁' 'Tendsto F atTop (𝓝 F₁) ∧' 'Tendsto F atTop (𝓝 (g F₁)) ∧'
try reject 'course: infections with F in the place of g F in the equation of F' '(1 - y j s - z j s) * N.g j (F j s)' '(1 - y j s - z j s) * F j s'
try reject 'course: F may be negative' $'  /-- The responses are given for `0 ≤ F` only. -/\n  F_nonneg : ∀ i t, 0 ≤ t → 0 ≤ F i t' '  F_nonneg : True'
try reject 'response may decrease' '  mono : MonotoneOn g (Ici 0)' '  mono : True'
try reject 'effect per infectious person may grow' 'g y * x ≤ g x * y' 'True'
try reject 'slope 0 allowed' 'slope_pos : 0 < r' 'slope_pos : 0 ≤ r'
try reject 'slope not tied to g' 'slope : HasDerivWithinAt g r (Ici 0) 0' 'slope : True'
cp /tmp/Statement.orig $S
