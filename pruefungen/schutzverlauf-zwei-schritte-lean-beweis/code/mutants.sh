# Counter-checks: change one place, build, the build must fail. Base control must build.
# usage: mut.sh <from> <to>   (range of numbers below)
set -u
cd /tmp/m436/lean; D=SIRS/PartialProtection; N=0; FROM=$1; TO=$2
m(){ N=$((N+1)); [ $N -ge $FROM ] && [ $N -le $TO ] || return 0
  name=$1; file=$2; old=$3; new=$4
  find .lake/build -path '*PartialProtection*' -type f -delete
  for f in $D/*.lean; do rm $f; cp /tmp/f436/lean/$f $f; done
  python3 - "$D/$file" "$old" "$new" <<'P' || { echo "$N $name: PATTERN"; return; }
import sys
f,o,n=sys.argv[1:]; s=open(f).read(); assert s.count(o)==1,(o,s.count(o)); open(f,'w').write(s.replace(o,n))
P
  if lake build SIRS.PartialProtection.Controls > /tmp/p436/logs/$name.log 2>&1; then echo "$N $name: BUILT"; else echo "$N $name: fails  $(grep -m1 '^error: SIRS' /tmp/p436/logs/$name.log | cut -c1-120)"; fi; }
m base Statement.lean "(statement)" "(the statement)"
m sigma_one Statement.lean "σ_lt_one : P.σ < 1" "σ_lt_one : P.σ ≤ 1"
m sigma_two Statement.lean "σ_lt_one : P.σ < 1" "σ_lt_one : P.σ < 2"
m sigma_zero Statement.lean "σ_pos : 0 < P.σ" "σ_pos : 0 ≤ P.σ"
m d_zero Statement.lean "d_pos : 0 < P.d" "d_pos : 0 ≤ P.d"
m R_one Statement.lean "  ∀ P : Params, P.Valid → 1 < P.R0 → ∀ pE zE FE : ℝ, IsEquilibrium P pE zE FE → 0 < FE →
    ∀ A" "  ∀ P : Params, P.Valid → 1 ≤ P.R0 → ∀ pE zE FE : ℝ, IsEquilibrium P pE zE FE → 0 < FE →
    ∀ A"
m noinf Statement.lean "A.Valid → A.Infected → ∀ p" "A.Valid → True → ∀ p"
m F0_int Statement.lean "F₀_integrable : IntegrableOn A.F₀ (Ioi 0)" "F₀_integrable : True"
m F0_lim Statement.lean "F₀_tendsto : Tendsto A.F₀ atTop (𝓝 0)" "F₀_tendsto : True"
m decay Statement.lean "P.lam a ≤ C * Real.exp (-P.c * a)" "P.lam a ≤ C * Real.exp (-P.c / 2 * a)"
m limit Statement.lean "Tendsto p atTop (𝓝 pE) ∧ Tendsto z atTop (𝓝 zE)" "Tendsto p atTop (𝓝 zE) ∧ Tendsto z atTop (𝓝 pE)"
m FE_ne Statement.lean "IsEquilibrium P pE zE FE → 0 < FE →
    ∀ A" "IsEquilibrium P pE zE FE → FE ≠ 0 →
    ∀ A"
m F_ne Statement.lean "IsEquilibrium P p' z' F' → 0 < F' →" "IsEquilibrium P p' z' F' → F' ≠ 0 →"
m no_reinf Statement.lean "(P.c * z s - P.d * p s - P.σ * F s * p s)" "(P.c * z s - P.d * p s)"
m susc Statement.lean ":= 1 - p - z + P.σ * p" ":= 1 - p - z"
