#!/usr/bin/env bash
# Counter-checks for pull request 317. Usage: gegenproben.sh PATH/TO/lean
# Needs `lean` 4.37.1 in the path and a finished `lake build SIRS.AgeGroups.Main`. Works on copies in a temporary
# folder. Each line changes one file by a perl script, then compiles the folder in order until something fails.
# "unchanged" and "planted-sorry" compile (the axiom audit must reject the second), all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:); A=SIRS/AgeGroups
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m
  mkdir -p "$d/src/SIRS" "$d/lib/SIRS"; cp -r "$A" "$d/src/SIRS/"
  cp -rs "$L/.lake/build/lib/lean/SIRS/." "$d/lib/SIRS/"; rm -rf "$d/lib/$A"; cp -r "$L/.lake/build/lib/lean/$A" "$d/lib/$A"
  export LEAN_PATH=$d/lib:$PKG
  [ -z "$script" ] || perl -0pi -e "$script" "$d/src/$A/$file.lean"
  if [ -n "$script" ] && cmp -s "$A/$file.lean" "$d/src/$A/$file.lean"; then echo "$name: CHANGED NOTHING"; return; fi
  local todo="Statement Unique Dynamics Examples Instability Main"; todo="$file${todo#*$file}"   # files before the changed one stay
  for m in $todo; do rm -f "$d/lib/$A/$m".*; done
  for m in $todo; do
    if lean -R "$d/src" -o "$d/lib/$A/$m.olean" -i "$d/lib/$A/$m.ilean" "$d/src/$A/$m.lean" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-90)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = planted-sorry ]; then
    printf 'import SIRS.AgeGroups.Main\n#print axioms SIRS.AgeGroups.conjecture_fails\n#print axioms SIRS.AgeGroups.at_most_three\n' > "$d/A.lean"
    lean "$d/A.lean" | sed 's/^/   /'
  fi
}
( run unchanged Statement ''
  run four-groups-in-a Statement 's/∀ n ≤ 3, ∀ P : Params n, P.Valid/∀ n ≤ 4, ∀ P : Params n, P.Valid/'
  run a-without-lifelong Statement 's/P\.Valid → P\.Lifelong →/P.Valid →/' ) &
( run planted-sorry Unique 's/(theorem no_signs.*?: False := by\n).*?\n\nend Compare/$1  sorry\n\nend Compare/s'
  run halves-swapped Statement 's/¬ UniqueHalf 4 ∧ ¬ StableHalf 3/¬ UniqueHalf 3 ∧ ¬ StableHalf 4/' ) &
( run three-groups-stable Statement 's/\{e\} ∧ ¬ StableIn/{e} ∧ StableIn/'
  run growth-one-third Instability 's/1 \/ 5 \*/1 \/ 3 */g'
  run contacts-3701 Statement 's/, 3700\]/, 3701]/' ) &
( run sizes-ignored Statement 's/P\.ρ j \* P\.N j \* s\.1 j/P.ρ j * s.1 j/'
  run contacts-transposed Statement 's/P\.lam i j \* \(P\.N j \/ P\.N i\) \* I j/P.lam j i * (P.N j \/ P.N i) * I j/'
  run infection-in-one-group-only Statement 's/\(∀ i, 0 < s\.2 i\) → \(∀ i, 0 < s\x27\.2 i\)/(∃ i, 0 < s.2 i) → (∃ i, 0 < s\x27.2 i)/' ) &
wait
