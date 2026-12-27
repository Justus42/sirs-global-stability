#!/usr/bin/env bash
# Counter-checks for lean/SIRS/InfectionNetwork. Usage: gegenproben.sh PATH/TO/lean PATH/TO/Plain.lean.txt
# Needs `lean` 4.37.1 in the path and a finished `lake build SIRS.InfectionNetwork.Controls`. Works on copies in a
# temporary folder. Each line changes one file by a perl script, then compiles the folder in order until something fails,
# at last the independent statement `Plain`. "unchanged" and "planted-sorry" compile (the axiom check must show the
# second), all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); PLAIN=$(realpath "$2"); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:); A=SIRS/InfectionNetwork
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m s o
  mkdir -p "$d/src/SIRS" "$d/lib/SIRS"; cp -r "$A" "$d/src/SIRS/"; cp "$PLAIN" "$d/src/Plain.lean"
  cp -rs "$L/.lake/build/lib/lean/SIRS/." "$d/lib/SIRS/"; rm -rf "$d/lib/$A"; cp -r "$L/.lake/build/lib/lean/$A" "$d/lib/$A"
  export LEAN_PATH=$d/lib:$PKG
  [ -z "$script" ] || perl -0pi -e "$script" "$d/src/$A/$file.lean"
  if [ -n "$script" ] && cmp -s "$A/$file.lean" "$d/src/$A/$file.lean"; then echo "$name: CHANGED NOTHING"; return; fi
  local todo="Statement Existence Spread Core Convergence Main Controls"; todo="$file${todo#*$file}"
  for m in $todo; do rm -f "$d/lib/$A/$m".*; done
  for m in $todo Plain; do
    s=$A/$m; [ $m = Plain ] && s=Plain
    if lean -R "$d/src" -o "$d/lib/$s.olean" -i "$d/lib/$s.ilean" "$d/src/$s.lean" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-90)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = planted-sorry ] || [ "$name" = unchanged ]; then
    printf 'import Plain\n#print axioms SIRS.InfectionNetwork.settling\n#print axioms PrueferNetz.settles\n' > "$d/A.lean"
    lean "$d/A.lean" | sed 's/^/   /'
  fi
  rm -rf "$d"
}
( run unchanged Statement ''
  run settling-without-irreducible Statement 's/(def Settling : Prop :=\n.*?)N\.nextGen\.IsIrreducible/$1(∀ i j, 0 ≤ N.nextGen i j)/s'
  run R0-at-least-1 Statement 's/1 < N\.R0/1 ≤ N.R0/g'
  run settling-without-infection Statement 's/\(∃ i, \(A i\)\.Infected\) →\n/(∀ i, (A i).Valid) →\n/'
  run infection-ignores-m Statement 's/⟨N\.c j, N\.d j, N\.m j, N\.lam i j⟩/⟨N.c j, N.d j, 0, N.lam i j⟩/'
  run weights-transposed Core 's/∑ i, v i \* k i j = v j/∑ i, v i * k j i = v j/' ) &
( run planted-sorry Core 's/(theorem store_bound.*?H \* C \/ κ := by\n).*?\n\n(\/-- One city: if)/$1  sorry\n\n$2/s'
  run infection-transposed Statement 's/\(N\.link i j\)\.kernel \(t - s\) \* \(\(1/(N.link j i).kernel (t - s) * ((1/'
  run rates-of-the-infected-city Statement 's/⟨N\.c j, N\.d j, N\.m j, N\.lam i j⟩/⟨N.c i, N.d i, N.m i, N.lam i j⟩/'
  run zero-state-is-endemic Statement 's/F_ne_zero : F ≠ 0/F_ne_zero : F = F/'
  run endemic-without-deaths Statement 's/(1 - y i - z i\) \* F i = \()N\.c i \+ N\.m i/$1N.c i/'
  run storage-half Core 's/≤ K \* \(∫ s in a\.\.t, h s\) \+ H \* C \/ κ := by/≤ K \/ 2 * (∫ s in a..t, h s) + H * C \/ κ := by/' ) &
( run wrong-limit Statement 's/Tendsto \(y i\) atTop \(𝓝 \(y₁ i\)\)/Tendsto (y i) atTop (𝓝 (z₁ i))/'
  run force-always-positive Statement 's/0 ≤ F i t\)/0 < F i t)/'
  run negative-matrices Statement 's/\(∀ i j, 0 ≤ K i j\) → /(∀ i j, K i j = K i j) → /'
  run second-stage-lost Statement 's/N\.c i \* y i s - \(N\.d i/N.d i * y i s - (N.d i/'
  run one-city-other-R0 Statement 's/ENNReal\.ofReal \|P\.R0\|/ENNReal.ofReal (2 * |P.R0|)/'
  run course-without-first-stage-deaths Statement 's/F i s - \(N\.c i \+ N\.m i\)/F i s - (N.c i)/' ) &
wait
