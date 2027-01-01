#!/usr/bin/env bash
# Counter-checks for lean/SIRS/PartialProtectionNetwork. Usage: gegenproben.sh PATH/TO/lean PATH/TO/Plain.lean.txt
# Needs `lean` 4.37.1 in the path and a finished `lake build SIRS.PartialProtectionNetwork.Controls`. Works on copies in a
# temporary folder. Each line changes one file by a perl script, then compiles the folder in order until something fails,
# at last the independent statement `Plain`. "unchanged" and "planted-sorry" compile (the axiom check must show the
# second), all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); PLAIN=$(realpath "$2"); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:); A=SIRS/PartialProtectionNetwork
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m s
  mkdir -p "$d/src/SIRS" "$d/lib/SIRS"; cp -r "$A" "$d/src/SIRS/"; cp "$PLAIN" "$d/src/Plain.lean"
  cp -rs "$L/.lake/build/lib/lean/SIRS/." "$d/lib/SIRS/"; rm -rf "$d/lib/$A"; cp -r "$L/.lake/build/lib/lean/$A" "$d/lib/$A"
  export LEAN_PATH=$d/lib:$PKG
  [ -z "$script" ] || perl -0pi -e "$script" "$d/src/$A/$file.lean"
  if [ -n "$script" ] && cmp -s "$A/$file.lean" "$d/src/$A/$file.lean"; then echo "$name: CHANGED NOTHING"; return; fi
  local todo="Statement Existence Spread Convergence Main Controls"; todo="$file${todo#*$file}"
  for m in $todo; do rm -f "$d/lib/$A/$m".*; done
  for m in $todo Plain; do
    s=$A/$m; [ $m = Plain ] && s=Plain
    if lean -R "$d/src" -o "$d/lib/$s.olean" -i "$d/lib/$s.ilean" "$d/src/$s.lean" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-90)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = planted-sorry ] || [ "$name" = unchanged ]; then
    printf 'import Plain\n#print axioms SIRS.PartialProtectionNetwork.settling\n#print axioms PrueferZwei.settles\n' > "$d/A.lean"
    lean "$d/A.lean" | sed 's/^/   /'
  fi
  rm -rf "$d"
}
( run unchanged Statement ''
  run settling-without-irreducible Statement 's/(def Settling : Prop :=\n.*?)N\.nextGen\.IsIrreducible/$1(∀ i j, 0 ≤ N.nextGen i j)/s'
  run R0-at-least-1 Statement 's/1 < N\.R0/1 ≤ N.R0/g'
  run settling-without-infection Statement 's/\(∃ i, \(A i\)\.Infected\) →\n/(∀ i, (A i).Valid) →\n/'
  run settling-without-valid-data Statement 's/(def Settling : Prop :=\n.*?)N\.Valid →/$1(∀ i, 0 < N.c i) →/s'
  run weights-transposed Convergence 's/∀ j, ∑ i, v i \* \(ρ i \* N\.nextGen i j\) = v j/∀ j, ∑ i, v i * (ρ i * N.nextGen j i) = v j/'
  run latency-for-ever Statement 's/∀ a ∈ Ico 0 \(τ i j\)/∀ a ∈ Ioi 0/' ) &
( run planted-sorry Convergence 's/(theorem IsEndemic\.level.*?:= by\n).*?\n\n(namespace Regular)/$1  sorry\n\n$2/s'
  run infectivity-transposed Statement 's/N\.lam i j \(t - s\)/N.lam j i (t - s)/'
  run susceptibility-of-the-wrong-city Statement 's/\(N\.susceptibility j \(p j s\)/(N.susceptibility i (p j s)/'
  run rates-of-the-infected-city Statement 's/⟨N\.c j, N\.d j, N\.σ j, N\.lam i j⟩/⟨N.c i, N.d i, N.σ i, N.lam i j⟩/'
  run zero-state-is-endemic Statement 's/F_ne_zero : F ≠ 0/F_ne_zero : F = F/'
  run negative-fractions-allowed Statement 's/z_nonneg : ∀ i, 0 ≤ z i/z_nonneg : ∀ i, z i = z i/'
  run constant-course-without-decay Statement 's/∫ a in Ioi t, N\.lam i j a/∫ a in Ioi 0, N.lam i j a/' ) &
( run wrong-limit Statement 's/Tendsto \(z i\) atTop \(𝓝 \(zE i\)\)/Tendsto (z i) atTop (𝓝 (pE i))/'
  run force-always-positive Statement 's/0 ≤ F i t\)/0 < F i t)/'
  run negative-matrices Statement 's/\(∀ i j, 0 ≤ K i j\) → /(∀ i j, K i j = K i j) → /'
  run partially-protected-never-infected Statement 's/N\.d i \* p i s - N\.σ i \* F i s \* p i s/N.d i * p i s/'
  run equilibrium-without-partial-infections Statement 's/N\.d i \* p i \+ N\.σ i \* F i \* p i/N.d i * p i/'
  run one-city-other-R0 Statement 's/ENNReal\.ofReal \|P\.R0\|/ENNReal.ofReal (2 * |P.R0|)/'
  run response-with-equal-rates Main 's/N.\.net\.c i = 2 \* N\.c i/N\x27.net.c i = N.c i/' ) &
wait
