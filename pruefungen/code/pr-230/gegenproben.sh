#!/usr/bin/env bash
# Counter-checks for pull request 230. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.TwoVariants.Persistence`. Works on copies in a temporary folder.
# Each line changes one file and compiles it and what follows. "unchanged" must pass, "sorry" must
# compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)

# run NAME CHANGED_FILE PERL_SCRIPT MODULE...
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m src o; shift 3
  mkdir -p "$d/src/SIRS/TwoVariants"; cp -r "$L/.lake/build/lib/lean" "$d/lib"
  export LEAN_PATH=$d/lib:$PKG
  for m in "$@"; do
    src=$d/src/SIRS/TwoVariants/$m.lean; o=$d/lib/SIRS/TwoVariants/$m
    cp "SIRS/TwoVariants/$m.lean" "$src"; rm -f "$o".*
    if [ "$m" = "$file" ] && [ -n "$script" ]; then
      perl -0pi -e "$script" "$src"
      if cmp -s "SIRS/TwoVariants/$m.lean" "$src"; then echo "$name: CHANGED NOTHING"; return; fi
    fi
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-90)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [ "$name" = sorry ]; then
    lean --run scripts/AxiomAudit.lean $(cd "$d/lib" && find SIRS -name '*.olean' | sed 's/\.olean$//; s#/#.#g' | sort) \
      > "$d/audit" 2>&1; echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit"
  fi
}

S=PersistenceStatement
( run unchanged "$S" '' $S Persistence
  run sorry Persistence 's/(hinv₁ : P\.Invades₁ e₂\) : P\.BothPersist := by\n).*?(\n\/-- \*\*Two variants persist)/$1  sorry\n$2/s' Persistence ) &
( run time-before-solution $S 's/∃ η > 0, ∀ s : ℝ → State ι, (.*?)∃ T, 0 ≤ T ∧ /∃ η > 0, ∃ T, 0 ≤ T ∧ ∀ s : ℝ → State ι, $1/s' $S Persistence
  run without-variant-2-at-start $S 's/\(s 0\)\.v ≠ 0 →\n/True →\n/' $S Persistence
  run without-invasion-by-variant-1 $S 's/\(P\.Invades₂ e₁ → P\.Invades₁ e₂ → /(P.Invades₂ e₁ → True → /' $S Persistence ) &
( run without-R0-of-variant-2 $S 's/1 < P\.single₂\.R0 →\n/True →\n/' $S Persistence
  run no-doubling Semiflow 's/2 \* h /1 * h /g' Semiflow
  run invasion-number-equal-1 Presence 's/\(h : 1 < P\.invasionNumber₁ e\)/(h : 1 ≤ P.invasionNumber₁ e)/' Presence ) &
wait
