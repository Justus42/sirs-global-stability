#!/usr/bin/env bash
# Counter-checks for pull request 232. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.FatalNetwork.Counterexample.Final`. Works on copies in a temporary folder.
# Each line changes one file and compiles it and what follows. "unchanged" and "sorry" must compile, "sorry" must
# show up in the axioms, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
F=SIRS/FatalNetwork/Counterexample

# run NAME CHANGED_FILE PERL_SCRIPT MODULE...
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m src o; shift 3
  mkdir -p "$d/src/$F"; cp -rl "$L/.lake/build/lib/lean" "$d/lib"   # hard links: old files are removed, never written
  export LEAN_PATH=$d/lib:$PKG
  for m in "$@"; do
    src=$d/src/$F/$m.lean; o=$d/lib/$F/$m
    cp "$F/$m.lean" "$src"; rm -f "$o".*
    if [ "$m" = "$file" ] && [ -n "$script" ]; then
      perl -0pi -e "$script" "$src"
      if cmp -s "$F/$m.lean" "$src"; then echo "$name: CHANGED NOTHING"; return; fi
    fi
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-100)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [ "$name" = sorry ]; then
    printf 'import %s\n#print axioms SIRS.FatalNetwork.Counterexample.counterexample\n#print axioms SIRS.FatalNetwork.Counterexample.not_thresholdLaw\n' \
      SIRS.FatalNetwork.Counterexample.Final > "$d/Ax.lean"
    lean "$d/Ax.lean" | sed "s/^/$name: /"
  fi
}

( run unchanged Statement '' Statement Reduced Network Main Final
  run sorry Reduced 's/(∀ k j, r 0 k j = r 0 k \(σ j\) := by\n).*?(\nend Field)/$1  sorry\n$2/s' Reduced Network Main Final ) &
( run statement-no-deaths-of-immune Statement 's/0 < P\.ν i ∧ 0 < P\.dZ i\)/0 < P.ν i ∧ P.dZ i = 0)/' Statement Network Main Final
  run statement-vaccinated-newborn Statement 's/P\.p i = 0 ∧ P\.dA/0 < P.p i ∧ P.dA/' Statement Network Main Final
  run rate-no-deaths-of-immune Network 's/dZ a := Sum\.elim \(fun _ => m \* K \^ 2\)/dZ a := Sum.elim (fun _ => 0)/' Network Main ) &
( run rate-vaccination-K3 Network 's/ν a := Sum\.elim \(fun _ => K \^ 4\)/ν a := Sum.elim (fun _ => K ^ 3)/' Network Main
  run law-with-conditions Final 's/P\.Valid →\n/P.Valid → (∀ i, P.CondA i ∨ P.CondB i ∨ P.CondC i) →\n/' Final ) &
wait
