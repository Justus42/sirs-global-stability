#!/usr/bin/env bash
# Counter-checks for pull request 290. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.AgeStructure.ExistenceMain`. Works on copies in a temporary folder.
# Each line changes one file by a perl script, then compiles the listed modules in order until one fails.
# "unchanged" must pass, "gap" must compile and be reported by the axiom audit, all others must fail.
# (Same method as code/pr-273/gegenproben.sh.)
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/AgeStructure

# run NAME PERL_SCRIPT CHANGED_FILE MODULE...
run() {
  local name=$1 script=$2 f=$3 d=$T/$1 r="" m src o; shift 3
  mkdir -p "$d/src/$A" "$d/lib/$A"; cp "$L/.lake/build/lib/lean/$A"/* "$d/lib/$A/"
  export LEAN_PATH=$d/lib:$PKG
  if [ -n "$f" ]; then
    cp "$A/$f.lean" "$d/src/$A/"; perl -0pi -e "$script" "$d/src/$A/$f.lean"
    if cmp -s "$A/$f.lean" "$d/src/$A/$f.lean"; then echo "$name: CHANGED NOTHING in $f"; return; fi
  fi
  for m in "$@"; do rm -f "$d/lib/$A/$m".*; done
  for m in "$@"; do
    src=$d/src/$A/$m.lean; o=$d/lib/$A/$m; [ -e "$src" ] || cp "$A/$m.lean" "$src"
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [ "$name" = gap ]; then
    lean --run scripts/AxiomAudit.lean $(ls $A/*.lean | sed 's/\.lean$//; s#/#.#g') > "$d/audit" 2>&1
    echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit"
  fi
}

X=ExistenceStatement
S="$X ModelMild ExistenceMain"
M="Mild MildProperties ModelMild ExistenceMain"
( run unchanged '' '' $X $M
  run start-age-0-exempt 's/(def StartsAt.*?)∀ a ∈ Ico 0/$1∀ a ∈ Ioo 0/s' $X $S
  run starts-at-fixed-age 's/Tendsto \(fun t => ([SIR]) t \(a \+ t\)\)/Tendsto (fun t => $1 t a)/g' $X $S ) &
( run gap 's/(theorem Mild\.unique .*?:= by\n).*?(\n\/-! ### Existence)/$1  sorry\n$2/s' Mild $M
  run start-not-measurable 's/AEMeasurable ([SIR]₀) \(volume\.restrict \(Ioo 0 P\.ω\)\)/$1 = $1/g' $X $S
  run start-smaller-than-population 's/S₀ a \+ I₀ a \+ R₀ a = P\.pop a/S₀ a + I₀ a + R₀ a ≤ P.pop a/' $X $S ) &
( run unique-also-at-time-0 's/(def ExistenceTheorem.*?)∀ t > 0, EqOn/$1∀ t ≥ 0, EqOn/s' $X $S
  run null-set-invisible 's/∀ t > 0, \(∀ᵐ a ∂volume\.restrict \(Ioo 0 P\.ω\), S t a/∀ t > 0, (∀ a ∈ Icc 0 P.ω, S t a/' $X $S
  run settling-without-infection 's/0 < ∫ a in 0\.\.P\.ω, I₀ a →/0 ≤ ∫ a in 0..P.ω, I₀ a →/' $X $S ) &
( run weight-too-small 's/:= 4 \* \(C \* ω \+ C\) \+ 1/:= 1 * (C * ω + C) + 1/' Mild $M
  run no-cut-off 's/def cl \(x : ℝ\) : ℝ := max 0 \(min 1 x\)/def cl (x : ℝ) : ℝ := x/' Mild $M
  run starts-differ-anywhere 's/\(hv : ∀ᵐ x, v x = v\x27 x\)/(hv : ∀ᵐ x, v x = v x)/' Mild $M ) &
wait
