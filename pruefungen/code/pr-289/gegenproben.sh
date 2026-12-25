#!/usr/bin/env bash
# Counter-checks for pull request 289. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.AgeStructure.LevelsMain`. Works on copies in a temporary folder.
# "unchanged" must pass, "gap" must compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/AgeStructure
ORDER="LevelsStatement LevelsChain LevelsCohort LevelsRates LevelsWindow LevelsMain"
# run NAME PERL_SCRIPT "CHANGED FILES"
run() {
  local name=$1 script=$2 files=$3 d=$T/$1 r="" m src o on=0
  mkdir -p "$d/src/$A" "$d/lib/$A"; cp "$L/.lake/build/lib/lean/$A"/* "$d/lib/$A/"
  export LEAN_PATH=$d/lib:$PKG
  for m in $files; do
    cp "$A/$m.lean" "$d/src/$A/"; perl -0pi -e "$script" "$d/src/$A/$m.lean"
    if cmp -s "$A/$m.lean" "$d/src/$A/$m.lean"; then echo "$name: CHANGED NOTHING in $m"; return; fi
  done
  for m in $ORDER; do rm -f "$d/lib/$A/$m".*; done
  for m in $ORDER; do
    src=$d/src/$A/$m.lean; o=$d/lib/$A/$m; [ -e "$src" ] || cp "$A/$m.lean" "$src"
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [ "$name" = gap ]; then
    mapfile -t mods < <(ls "$A"/*.lean | sed 's/\.lean$//; s#/#.#g')
    lean --run scripts/AxiomAudit.lean "${mods[@]}" > "$d/audit" 2>&1
    echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit" | head -20
  fi
}
( run unchanged '' ''
  run near-low-one-in-1000 's/1 \/ 1100/1 \/ 1000/g' "LevelsStatement LevelsWindow"
  run middle-level-below-a-fifth 's/level B I ∈ Ioo \(1 \/ 20\) 3/level B I ∈ Ioo (1 \/ 20) (1 \/ 5)/' LevelsStatement ) &
( run gap 's/(theorem Life\.int_six .*?:= by\n).*?(\ntheorem low_window)/$1  sorry\n$2/s' LevelsWindow
  run near-high-one-in-6 's/1 \/ 7\)/1 \/ 6)/g' "LevelsStatement LevelsWindow"
  run R0-above-14.54 's/14\.5 < r/14.54 < r/' "LevelsStatement LevelsRates" ) &
( run stable-from-time-zero 's/∀ t₀ > 0, P\.Near/∀ t₀ ≥ 0, P.Near/' LevelsStatement
  run level-in-window-at-one-time 's/∀ t ∈ Icc t₀ \(t₀ \+ 70\), level B \(I t\) ∈ Icc x y/level B (I t₀) ∈ Icc x y/' LevelsStatement
  run no-loss-of-immunity 's/(δ a := if 22 ≤ a ∧ a < 23 then) 8/$1 0/' LevelsStatement ) &
wait
