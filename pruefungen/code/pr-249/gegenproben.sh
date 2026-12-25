#!/bin/bash
# Controls for pull request 249. Usage: gegenproben.sh LEAN_DIR   (lean/ of the reviewed commit, built)
# Works on copies in a temporary folder. The unchanged copy must pass, every changed copy must fail.
# "one": only the changed file is compiled. "chain": the statement is changed, everything after it is rebuilt.
set -u
src=$(realpath "$1"); here=$(dirname "$(realpath "$0")"); tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
copy() { mkdir -p "$tmp/$1/.lake"; (cd "$src" && cp -r SIRS SIRS.lean scripts lakefile.toml lake-manifest.json lean-toolchain "$tmp/$1/")
  cp -r "$src/.lake/build" "$tmp/$1/.lake/"; ln -s "$src/.lake/packages" "$tmp/$1/.lake/packages"; }
change() { # DIR FILE OLD NEW: replaces every occurrence, complains if there is none
  python3 -I - "$tmp/$1/SIRS/LateWaning/$2" "$3" "$4" <<'P' || { echo "PATTERN MISSING in $2: $3"; exit 1; }
import sys
f, a, b = sys.argv[1:]; s = open(f).read()
if a not in s: sys.exit(1)
open(f, 'w').write(s.replace(a, b))
P
}
verdict() { # NAME WANT RC OUTPUT
  local got=fails; [ "$3" = 0 ] && got=passes
  local first; first=$(grep -m1 -E 'error' <<<"$4" | sed "s#$tmp/[^/]*/##" | cut -c1-120)
  [ "$got" = "$2" ] && echo "ok     $1: $got  $first" || echo "WRONG  $1: $got  $first"; }
one() { # NAME FILE OLD NEW
  local d="one$RANDOM$RANDOM" out; copy $d; change $d "$2" "$3" "$4"
  out=$(cd "$tmp/$d" && lake env lean "SIRS/LateWaning/$2" 2>&1); verdict "$1" fails $? "$out"; rm -rf "${tmp:?}/$d"; }
chain() { # NAME OLD NEW
  local d="chain$RANDOM$RANDOM" out; copy $d; change $d Statement.lean "$2" "$3"
  out=$(cd "$tmp/$d" && lake build SIRS.LateWaning.Main 2>&1); verdict "$1" fails $? "$out"; rm -rf "${tmp:?}/$d"; }

copy base; echo '-- touched' >> "$tmp/base/SIRS/LateWaning/Statement.lean"
out=$(cd "$tmp/base" && lake build SIRS.LateWaning.Example 2>&1); verdict "unchanged copy, rebuilt" passes $? "$out"

{ one "early_quad without d <= e" City.lean 'theorem early_quad {e c d X a b : ℝ} (hc : 0 < c) (hd : 0 < d) (hde : d ≤ e)' 'theorem early_quad {e c d X a b : ℝ} (hc : 0 < c) (hd : 0 < d) (hde : 0 < e)'
one "earlyRate_lt with weight 1/(c+d) instead of e/(c+d)" City.lean 'earlyRate (e / (c + d))' 'earlyRate (1 / (c + d))'
one "singleLoss_nonneg without the sum 1" City.lean '(r0 : 0 < r) (hE : X + N = 1)' '(r0 : 0 < r) (hE : X + N = 2)'
one "earlyV_pos without R > 0" City.lean '(y0 : 0 < y) (P0 : 0 < x + y - Y) (R0 : 0 < R) :
    0 ≤ earlyV' '(y0 : 0 < y) (P0 : 0 < x + y - Y) (R0 : R ≠ 0) :
    0 ≤ earlyV'
one "wrong derivative in earlyRate" City.lean 'k * ((1 - X / R) * r)' 'k * ((1 + X / R) * r)' ; } &
{ one "region without the bound on surplus₂" LyapunovV.lean '(P.δ₂ i ≤ P.ε i → surplus e s i ≤ h i ∧ surplus₂ P e s i ≤ k i) ∧
    (P.ε i' '(P.δ₂ i ≤ P.ε i → surplus e s i ≤ h i ∧ surplus₂ P e s i ≤ k i + 1) ∧
    (P.ε i'
one "Box: drift condition only <= γ X" Box.lean 'P.γ i * e.x i
    < (P.γ i + P.ε i) * h i' 'P.γ i * e.x i - 1
    < (P.γ i + P.ε i) * h i'
one "Box: h < k not required" Box.lean 'lt : ∀ i, h i < k i' 'lt : ∀ i, 0 < k i'
one "Main: weights c i = 1" Main.lean 'exact exists_balancing_weights (A := fun i j => e.x i * P.W i j * e.y j) hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (he'"'"' i).1.le (hP.W_nonneg i j)) (he'"'"' j).2.1.le)
    fun i j h => mul_pos (mul_pos (he'"'"' i).1 h) (he'"'"' j).2.1' 'refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
  simp only [one_mul]
  exact Finset.sum_congr rfl fun j _ => by ring'
one "Main: extinction up to R0 <= 2" Main.lean 'theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1)' 'theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 2)' ; } &
wait
{ chain "statement with δ₂ ≥ 0" 'δ₂_pos : ∀ i, 0 < P.δ₂ i' 'δ₂_pos : ∀ i, 0 ≤ P.δ₂ i'
chain "statement for all starts, also without infection" '(infected (Fin n)) (diseaseFree' 'Set.univ (diseaseFree' ; } &
{ chain "statement with threshold 2" 'P.W i j / P.γ j' 'P.W i j / (2 * P.γ j)' ; } &
wait

# A gap and an extra axiom compile, so the axiom audit has to reject them. The source check rejects only the gap;
# it lets a declared `axiom` through and leaves that to the audit.
copy gap; change gap Main.lean 'theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdLaw hP' 'theorem thresholdTheorem : ThresholdTheorem := sorry'
copy ax; change ax Main.lean 'theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdLaw hP' 'axiom gap : ThresholdTheorem
theorem thresholdTheorem : ThresholdTheorem := gap'
for d in gap ax; do
  out=$(cd "$tmp/$d" && python3 -I scripts/source_check.py . 2>&1); rc=$?; want=fails; [ $d = ax ] && want=passes; verdict "$d: source check" $want $rc "error: $(tail -1 <<<"$out")"
  out=$(cd "$tmp/$d" && lake build SIRS.LateWaning.Main 2>&1); verdict "$d: compiles" passes $? ""
  mods=$(grep -v 'LateWaning.Example' "$here/results/modules.txt")
  out=$(cd "$tmp/$d" && lake env lean --run scripts/AxiomAudit.lean $mods 2>&1); rc=$?
  verdict "$d: axiom audit" fails $rc "error: $(grep -m1 -E 'sorryAx|LateWaning.gap' <<<"$out")"
done
