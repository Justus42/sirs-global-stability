#!/usr/bin/env bash
# Counter-checks for (c+), `threeGroups_miss`. Usage: gegenproben-miss.sh PATH/TO/lean [PATH/TO/Miss.lean]
# Needs `lean` 4.37.1 in the path and a finished `lake build SIRS.AgeGroups.Main`.
# "unchanged" and "planted-sorry" compile (the second must show `sorryAx`), all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); M=$(realpath "${2:-$L/SIRS/AgeGroups/Miss.lean}"); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export LEAN_PATH=$L/.lake/build/lib/lean:$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
run() {
  local f=$T/$1.lean
  cp "$M" "$f"; [ -z "$2" ] || perl -0pi -e "$2" "$f"
  if [ -n "$2" ] && cmp -s "$M" "$f"; then echo "$1: CHANGED NOTHING"; return; fi
  printf '\n#print axioms SIRS.AgeGroups.threeGroups_miss\n' >> "$f"
  if lean "$f" > "$f.out" 2>&1; then echo "$1: ok; $(grep 'depends on' "$f.out")"
  else echo "$1: FAILS: $(grep -m1 error "$f.out" | sed 's#.*/##' | cut -c1-110)"; fi
}
( run unchanged ''
  run solutions-tend 's/dist \(u 0\) s < η ∧ ¬ Tendsto/dist (u 0) s < η ∧ Tendsto/' ) &
( run planted-sorry 's/(growing \(u T - v T\) ≤ 0 := by\n).*?\n\nopen SIRS/$1  sorry\n\nopen SIRS/s'
  run distance-0-allowed 's/∀ s ∈ box 3, ∀ η > 0, ∃ u/∀ s ∈ box 3, ∀ η ≥ 0, ∃ u/' ) &
( run starts-outside-B 's/∀ s ∈ box 3, ∀ η > 0, ∃ u/∀ s, ∀ η > 0, ∃ u/'
  run starts-without-infection 's/u 0 ∈ box 3 \\ healthy 3 ∧ dist/u 0 ∈ healthy 3 ∧ dist/' ) &
( run ball-too-large 's/1 \/ 10 \^ 15/1 \/ 10 ^ 3/g'
  run every-equilibrium 's/∀ e ∈ threeGroups\.interiorEquilibria, ∀ s/∀ e, ∀ s/' ) &
wait
