import SIRS.Unified.SpecialCases
import SIRS.Unified.Example
import SIRS.Demography.Main
import SIRS.Threshold.Main
import SIRS.Global.Main
import Lean

/-!
Review of pull request 71. Two cities, vaccination faster than recovery in both, the first with three
different death rates, the second closed, and four different saturation curves, one per ordered pair.
The assumptions hold on both sides of the threshold: `R0 ≤ 1` for `w = 1/2`, `1 < R0` for `w = 100`.
At the end: which of the main theorems of the repository each special case uses.

Run on commit 6f201be from `lean/`, after a build: `lake env lean ../pruefungen/code/pr071_beispiele.lean`
-/

open Set Filter Topology SIRS.Unified SIRS.Unified.Examples

namespace Review

noncomputable def pairs (w : ℝ) : Params (Fin 2) where
  W := Matrix.of fun _ _ => w
  g i j := if i = 0 then (if j = 0 then fun y => y else fun y => min y 1)
    else (if j = 0 then fun y => y / (1 + |y|) else fun y => 2 * min (y / 2) 1)
  γ _ := 1
  δ _ := 1
  ν _ := 2
  μS := ![1, 0]
  μI := ![3, 0]
  μR := ![2, 0]

theorem sat_two : IsSaturating fun y => 2 * min (y / 2) 1 := by
  have h : (fun y : ℝ => 2 * min (y / 2) 1) = fun y => min y 2 := by
    funext y
    rw [mul_min_of_nonneg _ _ zero_le_two]; congr 1 <;> ring
  rw [h]
  refine ⟨by simp, fun _ _ _ _ h => min_le_min_right 2 h, fun a ha b hb hab => ?_, ?_,
    (LipschitzWith.id.min_const 2).locallyLipschitz⟩
  · have ha : 0 < a := ha
    have hb : 0 < b := hb
    simp only
    rw [div_le_div_iff₀ hb ha]
    rcases le_total b 2 with h1 | h1 <;> rcases le_total a 2 with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;> nlinarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT two_pos] with a ha
    rw [min_eq_left ha.2.le, div_self ha.1.ne']

theorem pairs_valid {w : ℝ} (hw : 0 < w) : (pairs w).Valid where
  irreducible := by
    refine ⟨fun _ _ => hw.le, fun i j => ?_⟩
    let _ : Quiver (Fin 2) := Matrix.toQuiver (pairs w).W
    exact ⟨Quiver.Hom.toPath (PLift.up hw), Nat.one_pos⟩
  saturating i j := by
    fin_cases i <;> fin_cases j
    · exact isSaturating_id
    · exact isSaturating_min
    · exact isSaturating_ratio
    · exact sat_two
  γ_pos _ := one_pos
  δ_pos _ := one_pos
  ν_nonneg _ := zero_le_two
  μS_nonneg i := by fin_cases i <;> norm_num [pairs]
  μS_le_μI i := by fin_cases i <;> norm_num [pairs]
  μS_le_μR i := by fin_cases i <;> norm_num [pairs]
  μR_le_μI i _ := by fin_cases i <;> norm_num [pairs]
  closed i h := by
    fin_cases i
    · norm_num [pairs] at h
    · exact ⟨rfl, rfl⟩

theorem pairs_x₀ (w : ℝ) : (pairs w).x₀ = ![3 / 7, 1 / 3] := by
  funext i
  fin_cases i <;> norm_num [Params.x₀, pairs]

theorem pairs_small : (pairs (1 / 2)).R0 ≤ 1 := by
  have hP := pairs_valid (w := 1 / 2) (by norm_num)
  rw [hP.R0_eq]
  refine (SIRS.R0_le_one_iff hP.linear_valid).2 ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
  simp only [Params.Valid.linear, pairs_x₀, Matrix.of_apply]
  fin_cases i <;> norm_num [pairs, Fin.sum_univ_two]

theorem pairs_large : 1 < (pairs 100).R0 := by
  by_contra! h
  obtain ⟨v, hv, h1⟩ := (pairs_valid (by norm_num)).exists_subinvariant h
  rw [pairs_x₀] at h1
  have a0 := h1 0
  have b0 := hv 0
  have b1 := hv 1
  norm_num [pairs, Fin.sum_univ_two] at a0
  linarith

end Review

#print axioms Review.pairs_large
#print axioms Review.pairs_small

/-! Which main theorems does each special case use, directly or not? -/
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mains := [``SIRS.Unified.thresholdLaw, ``SIRS.Demography.thresholdLaw,
    ``SIRS.Demography.thresholdTheorem, `SIRS.thresholdBehaviour, `SIRS.thresholdTheorem,
    ``SIRS.globalStabilityConjecture]
  for m in mains do
    if (env.find? m).isNone then logInfo m!"MISSING {m}"
  for c in [``gattiComo_thresholdTheorem, ``demography_thresholdTheorem, ``thresholdLaw_vaccination,
      ``thresholdLaw_deaths, ``thresholdLaw_saturation, ``SIRS.Unified.thresholdTheorem] do
    let mut seen : NameSet := {}
    let mut todo := #[c]
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      if let some i := env.find? x then
        todo := todo ++ i.type.getUsedConstants
        if let some v := i.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    logInfo m!"{c} uses {mains.filter seen.contains}"
