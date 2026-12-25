#!/usr/bin/env bash
# Counter-checks for pull request 252. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.FatalNetwork.WiderExample`. Works on copies in a temporary folder. Each line changes
# one place in one file and compiles this file and what follows. "unchanged" and "sorry" must compile, "sorry" must show
# up in the axioms, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
F=SIRS/FatalNetwork
LEAN=${LEAN:-lean}

# run NAME CHANGED_FILE PERL_SCRIPT MODULE...
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m src o; shift 3
  mkdir -p "$d/src/$F"; cp -rl "$L/.lake/build/lib/lean" "$d/lib"   # hard links: old files are removed, never written
  export LEAN_PATH=$d/lib:$PKG
  for m in Shift WiderStatement WiderMain WiderExample; do cp "$F/$m.lean" "$d/src/$F/"; done
  if [ -n "$script" ]; then
    perl -CSD -Mutf8 -0pi -e "$script" "$d/src/$F/$file.lean"
    if cmp -s "$F/$file.lean" "$d/src/$F/$file.lean"; then echo "$name: CHANGED NOTHING"; return; fi
  fi
  for m in "$@"; do
    src=$d/src/$F/$m.lean; o=$d/lib/$F/$m; rm -f "$o".*
    if "$LEAN" -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [ "$name" = sorry ]; then
    printf 'import SIRS.FatalNetwork.WiderMain\n#print axioms SIRS.FatalNetwork.widerFatalTheorem\n#print axioms SIRS.FatalNetwork.widerExtinctionTheorem\n' > "$d/Ax.lean"
    "$LEAN" "$d/Ax.lean" | sed "s/^/$name: /"
  fi
}

S=WiderStatement; M=WiderMain
( run unchanged $S '' Shift $S $M WiderExample
  run sorry Shift 's/(theorem field_toShift .*? := by\n).*?(\n\/-- \*\*The change of coordinates)/$1  sorry\n$2/s' Shift $M
  run statement-only-first-stage $S 's/P\.dZ i ≤ P\.dA i ∧ P\.dZ i ≤ P\.dY i/P.dZ i ≤ P.dA i/' $S $M
  run statement-only-second-stage $S 's/P\.dZ i ≤ P\.dA i ∧ P\.dZ i ≤ P\.dY i/P.dZ i ≤ P.dY i/' $S $M
  run statement-old-second-inequality $S 's/\(P\.δ i \+ P\.dZ i\)/P.δ i/' $S $M ) &
( run statement-no-inequality $S 's/\(P\.Milder i ∧\n.*?P\.α i \* P\.γ i\)\)\)/P.Milder i)/s' $S $M
  run statement-no-recovery-allowed $S 's/  0 < P\.γ i ∧ \(P\.ν i = 0/  0 ≤ P.γ i ∧ (P.ν i = 0/' $S $M
  run statement-extinction-no-condition $S 's/P\.R0 ≤ 1 → \(∀ i, .*?Milder i\) →/P.R0 ≤ 1 →/' $S $M
  run statement-extinction-any-R0 $S 's/P\.Valid → P\.R0 ≤ 1 →/P.Valid →/' $S $M ) &
( run rate-recovery-not-scaled Shift 's/  γ i := k i \* P\.γ i/  γ i := P.γ i/' Shift
  run rate-births-not-shifted Shift 's/  μ i := P\.μ i \+ f i/  μ i := P.μ i/' Shift
  run rate-infection-not-scaled Shift 's/WA := Matrix\.of fun i j => P\.WA i j \/ P\.unit f k j/WA := P.WA/' Shift
  run rate-infection-wrong-city Shift 's/WI := Matrix\.of fun i j => P\.WI i j \/ P\.unit f k j/WI := Matrix.of fun i j => P.WI i j \/ P.unit f k i/' Shift
  run rate-no-size-factor Shift 's/:= \(1 \+ f i \/ P\.μ i\) \/ P\.births k i/:= 1/' Shift
  run shift-without-first-death-rate Shift 's/  le_dA : ∀ i, f i ≤ P\.dA i\n//' Shift ) &
wait
