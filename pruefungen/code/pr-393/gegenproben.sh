#!/usr/bin/env bash
# Counter-checks for SIRS.FixedProtection. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.FixedProtection.Main SIRS.FixedProtection.Compare`. Works on copies in a temporary folder.
# "unchanged" must pass, "gap" and "axiom" must compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/FixedProtection
ALL="Elliptic Profile Root Numbers WaveFacts Statement Main Compare"
# run NAME PERL_SCRIPT CHANGED_FILE   (compiles from the changed file on; Main and Compare do not need each other)
run() {
  local name=$1 script=$2 file=$3 d=$T/$1 r="" m src o order
  order=$(echo "$ALL" | sed "s/.*\b$file\b/$file/")
  mkdir -p "$d/src/$A" "$d/lib/SIRS/AgeStructure"
  cp -r "$L/.lake/build/lib/lean/$A" "$L/.lake/build/lib/lean/SIRS/InfectionAge" "$d/lib/SIRS/"
  cp "$L/.lake/build/lib/lean/SIRS/AgeStructure/AEDeriv".* "$d/lib/SIRS/AgeStructure/"
  export LEAN_PATH=$d/lib:$PKG
  for m in $order; do cp "$A/$m.lean" "$d/src/$A/"; rm -f "$d/lib/$A/$m".*; done
  if [ -n "$script" ]; then
    perl -0pi -e "$script" "$d/src/$A/$file.lean"
    if cmp -s "$A/$file.lean" "$d/src/$A/$file.lean"; then echo "$name: CHANGED NOTHING"; return; fi
  fi
  for m in $order; do
    src=$d/src/$A/$m.lean; o=$d/lib/$A/$m
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110);"; [ "$m" = Main ] || break; fi
  done
  echo "$name:$r"
  case $name in unchanged|gap|axiom)
    lean --run scripts/AxiomAudit.lean SIRS.AgeStructure.AEDeriv \
      $(ls SIRS/InfectionAge/*.lean "$A"/*.lean | sed 's/\.lean$//; s#/#.#g') > "$d/audit" 2>&1
    echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit" | cut -c1-160 | head -12 ;;
  esac
}
S=Statement
( run unchanged '' Elliptic
  run gap 's/(theorem exists_gap_eq_zero .*?:=\n).*?(\ntheorem excess_le_time)/$1  sorry\n$2/s' Root
  run axiom 's/theorem exists_gap_eq_zero (.*?) :=\n.*?(\ntheorem excess_le_time)/axiom exists_gap_eq_zero $1\n$2/s' Root
  run past-fits-before-minus-r 's/past_fits : ∀ u ∈ Ioo \(-r\) 0/past_fits : ∀ u ∈ Iio 0/' $S
  run past-fits-half-period 's/\(u \+ k \* p\)/(u + k * (p \/ 2))/g' $S ) > "$T/1" 2>&1 &
( run n-zero-allowed 's/∀ n : ℕ, 1 ≤ n →/∀ n : ℕ,/' $S
  run other-period 's/IsWave r R \(\(r \+ 1\) \/ n\) q/IsWave r R (r \/ n) q/' $S
  run R0-smaller 's/Icc \(3\.2 : ℝ\) 3\.6/Icc (3.2 : ℝ) 3.3/' $S
  run other-susceptible-limit 's/\(𝓝 \(1 \/ R\)\)/(𝓝 (2 \/ R))/' $S
  run comparison-with-fixed-time 's/IsCourse P\.stillProtected \(oneUnit R\) J₀ S\x27 F\x27 →/IsCourse (fixedTime r) (oneUnit R) J₀ S\x27 F\x27 →/' $S
  run comparison-with-other-mean 's/⟨2 \/ r, 2 \/ r, 0, oneUnit R⟩/⟨1 \/ r, 1 \/ r, 0, oneUnit R⟩/' $S ) > "$T/2" 2>&1 &
( run protection-one-longer 's/if a < r then 1 else 0/if a < r + 1 then 1 else 0/' $S
  run infectious-two-units 's/if a < 1 then R else 0/if a < 2 then R else 0/' $S
  run past-missing-in-S 's/S t = 1 - \(∫ u in Iio 0, Q \(t - u\) \* J₀ u\) - /S t = 1 - /' $S
  run unbounded-infectivity 's/\(∃ C, ∀ a, 0 ≤ a → \|lam a\| ≤ C\) →/True →/' $S
  run ordinary-case-with-deaths 's/P\.Valid → P\.m = 0 →/P.Valid → 0 ≤ P.m →/' $S
  run start-without-second-stage 's/\(P\.stillProtected \(-u\) - Real\.exp \(-P\.c \* -u\)\) \* J₀ u/0 * J₀ u/' $S ) > "$T/3" 2>&1 &
wait; cat "$T/1" "$T/2" "$T/3"
