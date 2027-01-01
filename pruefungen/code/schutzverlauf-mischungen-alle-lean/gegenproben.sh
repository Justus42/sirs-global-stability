#!/usr/bin/env bash
# Counter-checks for the five new files in lean/SIRS/MixedProtection. Usage: gegenproben.sh PATH/TO/lean PATH/TO/Plain.lean.txt
# Needs `lean` 4.37.1 in the path and a finished `lake build SIRS.MixedProtection.MainAll`. Works on copies in a temporary
# folder. Each line changes one file by a perl script, then compiles the files in order until something fails, at last the
# independent statement `Plain`. "unchanged" and "planted-sorry" compile (the axiom check must show the second), all others
# must fail.
set -uo pipefail
L=$(cd "$1" && pwd); PLAIN=$(realpath "$2"); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:); A=SIRS/MixedProtection
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m s
  mkdir -p "$d/src/SIRS" "$d/lib/SIRS"; cp -r "$A" "$d/src/SIRS/"; cp "$PLAIN" "$d/src/Plain.lean"
  cp -rs "$L/.lake/build/lib/lean/SIRS/." "$d/lib/SIRS/"; rm -rf "$d/lib/$A"; cp -r "$L/.lake/build/lib/lean/$A" "$d/lib/$A"
  export LEAN_PATH=$d/lib:$PKG
  [ -z "$script" ] || perl -0pi -e "$script" "$d/src/$A/$file.lean"
  if [ -n "$script" ] && cmp -s "$A/$file.lean" "$d/src/$A/$file.lean"; then echo "$name: CHANGED NOTHING"; return; fi
  local todo="Pointwise Shape StatementAll EnergyAll MainAll"; todo="$file${todo#*$file}"
  for m in $todo; do rm -f "$d/lib/$A/$m".*; done
  for m in $todo Plain; do
    s=$A/$m; [ $m = Plain ] && s=Plain
    if lean -R "$d/src" -o "$d/lib/$s.olean" -i "$d/lib/$s.ilean" "$d/src/$s.lean" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-90)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = planted-sorry ] || [ "$name" = unchanged ]; then
    printf 'import Plain\n#print axioms SIRS.MixedProtection.settlingAlways\n#print axioms PrueferMix.settles\n' > "$d/A.lean"
    lean "$d/A.lean" | sed 's/^/   /'
  fi
  rm -rf "$d"
}
( run unchanged Pointwise ''
  run factor-8-instead-of-1-8 Pointwise 's/\(1 - Z - y - ρ\) \^ 2 \/ 8/(1 - Z - y - ρ) ^ 2 * 8/'
  run equilibrium-not-assumed Pointwise 's/\(h1 : b \+ θ \* e = 1\)/(h1 : b + θ * e ≤ 1)/'
  run Z-free-if-theta-is-0 Pointwise 's/ \(hZθ : θ = 0 → Z = 0\)//' ) &
( run planted-sorry EnergyAll 's/(theorem gap_always.*?:= by\n).*?\n\n(end SIRS)/$1  sorry\n\n$2/s'
  run statement-without-valid-data StatementAll 's/P\.Valid → ∀ lam/0 < P.c → ∀ lam/'
  run statement-without-infection StatementAll 's/GammaProtection\.Infected lam J₀ →/(∀ u < 0, 0 ≤ J₀ u) →/'
  run statement-R0-at-least-1 StatementAll 's/1 < GammaProtection\.R0 lam →/1 ≤ GammaProtection.R0 lam →/'
  run statement-any-infectivity StatementAll 's/IsInfectivity P\.stillProtected lam/Measurable lam/'
  run statement-any-past StatementAll 's/IsPast P\.stillProtected J₀/Measurable J₀/'
  run statement-wrong-limit-of-S StatementAll 's/𝓝 \(1 \/ GammaProtection\.R0 lam\)/𝓝 (2 \/ GammaProtection.R0 lam)/'
  run statement-wrong-limit-of-F StatementAll 's/- 1\) \/ P\.duration/- 1) * P.duration/' ) &
( run logconvexity-reversed Shape 's/\(hst : s ≤ t\)/(hst : t ≤ s)/'
  run negative-shares Shape 's/\(hp : ∀ i, 0 ≤ p i\)/(hp : ∀ i, p i = p i)/'
  run nobody-protected-later Shape 's/ \(hσ : 0 < ∑ i, p i\)/ (hσ : 0 ≤ ∑ i, p i)/'
  run shares-above-1 EnergyAll 's/p_sum : ∑ i, p i ≤ 1/p_sum : ∑ i, p i ≤ 2/'
  run jensen-reversed EnergyAll 's/-∑ i, p i \* \(y \/ u i - 1\) ≤ 1 -/-∑ i, p i * (y \/ u i - 1) ≥ 1 -/'
  run energy-other-sign EnergyAll 's/late p g κ u t\) \+ e \^ 2 \/ b \*/late p g κ u t) - e ^ 2 \/ b */'
  run no-equilibrium EnergyAll 's/(all : .*?) = 1/$1 ≤ 1/'
  run susceptibles-may-reach-0 EnergyAll 's/δ_pos : 0 < δ/δ_pos : 0 ≤ δ/' ) &
wait
