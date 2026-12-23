module

public import SIRS.VaccinatedNetwork.Main

@[expose] public section

/-!
# Two infectious stages and vaccination: condition (e''), an example with different cities, a limit

* `condE_of_condE''`: (e) follows from `κ i ≤ γ i ≤ α i + κ i`, vaccination not faster than recovery, and
  `x* i ≤ x₀ i / 2`.
* `Examples.mixed`: two cities. One satisfies (e) but neither (d) nor (e'), the other one has births,
  vaccination faster than recovery, and (d). Its equilibrium with infection is globally stable.
* `Examples.short_not_covered`: a city without vaccination that satisfies none of the conditions, although
  the theorem of `SIRS/TwoStage/Main.lean` covers it.

These proofs were written in the review of the target statement (`pruefungen/pr-158.md`,
`pruefungen/code/pr-158/abschnitt8a_beispiel.lean.txt`) and are taken over from there.
-/

open Real

namespace SIRS.VaccinatedNetwork

/-- A bound for `Λ` that gives (e). -/
theorem condE_of_Λ_le {U : Units} (h : U.Valid)
    (h1 : U.Λ ^ 2 * U.P ≤ (1 + U.δ) ^ 2 * U.R)
    (h2 : U.Λ ≤ U.P * (U.ν + U.δ) + U.ν * (1 + U.δ)) : U.CondE := by
  have hδ := h.δ_pos
  have hR := h.R_pos
  have hA := h.A_pos
  have hP := h.P_pos
  have hΞ : U.Ξ ≤ 1 := by unfold Units.Ξ; rw [div_le_one (by positivity)]; exact h1
  refine ⟨by linarith [h.B_le], ?_⟩
  have h3 : U.δ * U.B = U.δ * (U.P * (U.ν + U.δ) + U.ν * (1 + U.δ)) / ((U.ν + U.δ) * U.R) := by
    unfold Units.B Units.n Units.ℓ; field_simp
  have h4 : U.Λ * U.δ / ((U.ν + U.δ) * U.R) ≤ U.δ * U.B := by
    rw [h3]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith [sqrt_nonneg ((1 + 2 * U.n) * (1 - U.Ξ / 2))]

/-- **(e'')** in the rates of the model, with `ξ = x* / x₀`. -/
theorem condE_of_condE'' {ι : Type*} {P : Params ι} (hP : P.Valid) (i : ι) {ξ : ℝ} (h0 : 0 < ξ)
    (h1 : ξ ≤ 1 / 2) (hκ : P.κ i ≤ P.γ i) (hν : P.ν i + P.μ i ≤ P.Γ i)
    (hγ : P.γ i ≤ P.α i + P.κ i) : P.CondE i ξ := by
  have h1' : ξ < 1 := by linarith
  have hU := hP.units_valid i hκ hν h0 h1'
  refine (hP.condE_iff i h0 h1').2 ⟨hκ, hν, ?_⟩
  have hδ := hU.δ_pos
  have hν0 := hU.ν_nonneg
  have hΛ0 := hU.Λ_nonneg
  have hP1 : 1 ≤ (P.units i ξ).P := by
    change 1 ≤ (1 - ξ) / ξ
    rw [le_div_iff₀ h0]; linarith
  have hΛ : (P.units i ξ).Λ ≤ (P.units i ξ).δ := by
    rw [hP.units_Λ]
    have hg := hP.γμ_pos i
    have hΓ := hP.Γ_pos i
    unfold Params.Λ
    rw [min_eq_right (by linarith)]
    change _ ≤ P.δ i / P.Γ i
    rw [div_le_div_iff₀ (by positivity) hΓ]
    have : P.γ i - P.κ i ≤ P.γ i + P.μ i := by linarith [hP.κ_nonneg i, hP.μ_nonneg i]
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (hP.δ_pos i).le hΓ.le)
    linarith
  refine condE_of_Λ_le hU ?_ ?_
  · have hR : (P.units i ξ).P ≤ (P.units i ξ).R := by unfold Units.R; linarith
    have := pow_le_pow_left₀ hΛ0 (hΛ.trans (by linarith : _ ≤ 1 + (P.units i ξ).δ)) 2
    exact mul_le_mul this hR (by linarith) (by positivity)
  · nlinarith [mul_nonneg hν0 (by linarith : 0 ≤ 1 + (P.units i ξ).δ),
      mul_le_mul_of_nonneg_right hP1 (by linarith : 0 ≤ (P.units i ξ).ν + (P.units i ξ).δ)]

namespace Examples

/-! ### Two cities, one with (e) alone, one with fast vaccination, births and (d) -/

/-- City 0 gets immune for a short time only; city 1 has births and fast vaccination. -/
noncomputable def mixed : Params (Fin 2) :=
  { WA := !![0, 0; 18 / 5, 0], WI := !![0, 41 / 12; 18 / 5, 0], α := ![1, 1], κ := ![0, 0],
    γ := ![1, 1], δ := ![10, 1], μ := ![0, 1], ν := ![1 / 4, 1] }

/-- The equilibrium with infection of `mixed`. -/
noncomputable def mixedEq : State (Fin 2) := (![5 / 21, 2 / 7], ![5 / 21, 1 / 7], ![31 / 861, 5 / 21])

/-- Two cities that infect each other form an irreducible network. -/
theorem ring2 {A : Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ i j, 0 ≤ A i j) (h01 : 0 < A 0 1)
    (h10 : 0 < A 1 0) : A.IsIrreducible where
  nonneg := h
  connected i j := by
    let e01 : @Quiver.Hom _ (Matrix.toQuiver A) 0 1 := ⟨h01⟩
    let e10 : @Quiver.Hom _ (Matrix.toQuiver A) 1 0 := ⟨h10⟩
    let _ := Matrix.toQuiver A
    let p0 : @Quiver.Path _ (Matrix.toQuiver A) 0 1 := Quiver.Path.nil.cons e01
    let p1 : @Quiver.Path _ (Matrix.toQuiver A) 1 0 := Quiver.Path.nil.cons e10
    fin_cases i <;> fin_cases j
    · exact ⟨p0.cons e10, Nat.succ_pos _⟩
    · exact ⟨p0, Nat.succ_pos _⟩
    · exact ⟨p1, Nat.succ_pos _⟩
    · exact ⟨p1.cons e01, Nat.succ_pos _⟩

theorem mixed_valid : mixed.Valid where
  WA_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [mixed]
  WI_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [mixed]
  irreducible := ring2 (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [mixed])
    (by norm_num [mixed]) (by norm_num [mixed])
  α_pos i := by fin_cases i <;> norm_num [mixed]
  κ_nonneg i := by fin_cases i <;> norm_num [mixed]
  γ_nonneg i := by fin_cases i <;> norm_num [mixed]
  δ_pos i := by fin_cases i <;> norm_num [mixed]
  ν_nonneg i := by fin_cases i <;> norm_num [mixed]
  μ_nonneg i := by fin_cases i <;> norm_num [mixed]
  γμ_pos i := by fin_cases i <;> norm_num [mixed]

theorem mixed_endemic : mixed.IsEndemic mixedEq := by
  refine ⟨fun i => ?_, ⟨0, Or.inl ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [mixedEq, Latency.State.x, Latency.State.a, Latency.State.y, Latency.State.z]
  · norm_num [mixedEq, Latency.State.a]
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
    · fin_cases i <;>
        norm_num [mixed, mixedEq, Params.field, TwoStage.Params.da, TwoStage.Params.dy, Params.dz,
          TwoStage.Params.force, Latency.State.x, Latency.State.a, Latency.State.y,
          Latency.State.z, Fin.sum_univ_two]

/-- City 0: only (e). City 1: (d), with vaccination faster than recovery. -/
theorem mixed_conditions :
    (mixed.CondE 0 (mixedEq.x 0 / mixed.x₀ 0) ∧ ¬ mixed.CondD 0 ∧ ¬ mixed.CondE' 0) ∧
    (mixed.CondD 1 ∧ mixed.Γ 1 < mixed.ν 1 + mixed.μ 1) := by
  have h0 : mixedEq.x 0 / mixed.x₀ 0 = 1 / 2 := by
    norm_num [mixedEq, mixed, Params.x₀, Latency.State.x, Latency.State.a, Latency.State.y,
      Latency.State.z]
  refine ⟨⟨?_, fun h => ?_, fun h => ?_⟩, ⟨?_, ?_, fun _ => ?_⟩, ?_⟩
  · rw [h0]
    exact condE_of_condE'' mixed_valid 0 (by norm_num) le_rfl (by norm_num [mixed])
      (by norm_num [mixed, Params.Γ]) (by norm_num [mixed])
  · have := h.2.1; norm_num [mixed, Params.Γ] at this
  · have := h.2.2.2; norm_num [mixed, Params.Γ] at this
  · norm_num [mixed]
  · norm_num [mixed, Params.Γ]
  · norm_num [mixed, Params.Γ]
  · norm_num [mixed, Params.Γ]

theorem mixed_R0 : 1 < mixed.R0 := by
  have h1 := spectralRadius_div_eq_R0 mixed.nextGen (g := fun _ => (1 : ℝ)) (fun _ => one_ne_zero)
    fun _ => 1
  have h2 : (Matrix.of fun i j => mixed.nextGen i j / 1) = mixed.nextGen := by ext; simp
  rw [h2] at h1
  have h00 : mixed.nextGen 0 0 = 0 := by norm_num [mixed, Params.nextGen, Params.x₀]
  have h01 : mixed.nextGen 0 1 = 5 / 6 := by norm_num [mixed, Params.nextGen, Params.x₀]
  have h10 : mixed.nextGen 1 0 = 24 / 5 := by norm_num [mixed, Params.nextGen, Params.x₀]
  have h11 : mixed.nextGen 1 1 = 0 := by norm_num [mixed, Params.nextGen, Params.x₀]
  have hV : (SIRS.Params.mk mixed.nextGen (fun _ => 1) fun _ => 1).Valid :=
    { irreducible := ring2 (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11] <;> norm_num)
        (show 0 < mixed.nextGen 0 1 by rw [h01]; norm_num)
        (show 0 < mixed.nextGen 1 0 by rw [h10]; norm_num)
      γ_pos := fun _ => one_pos
      δ_pos := fun _ => one_pos }
  rw [Params.R0, h1]
  by_contra! h
  obtain ⟨v, hv, h3⟩ := (R0_le_one_iff hV).1 h
  have a0 := h3 0
  have a1 := h3 1
  simp only [Fin.sum_univ_two, h00, h01, h10, h11] at a0 a1
  linarith [hv 0, hv 1]

/-- **The theorem applies**: the equilibrium of this network is globally stable. -/
theorem mixed_globallyStable : mixed.GloballyStable mixedEq :=
  ((networkTheorem 2 mixed mixed_valid).2 mixed_R0).2 mixedEq mixed_endemic fun i => by
    fin_cases i
    · exact Or.inr mixed_conditions.1.1
    · exact Or.inl mixed_conditions.2.1

/-! ### A city of the existing theorem without vaccination that satisfies none of the conditions -/

/-- Immunity is 20 times shorter than the infection, `x* / x₀ = 9 / 10`, no vaccination. -/
noncomputable def short : Params (Fin 1) :=
  { WA := 0, WI := !![10 / 9], α := ![1], κ := ![0], γ := ![1], δ := ![10], μ := ![0], ν := ![0] }

theorem short_not_covered : ¬ short.CondD 0 ∧ ¬ short.CondE 0 (9 / 10) ∧ ¬ short.CondE' 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.2.1; norm_num [short, Params.Γ] at this
  · have h1 := h.2.2.2
    have h2 : √((1 + 2 * short.nE 0 (9 / 10)) * (1 - short.ΞE 0 (9 / 10) / 2)) ≤ 1 := by
      refine sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
      norm_num [short, Params.Γ, Params.nE, Params.ΞE, Params.Λ]
    have h3 := h1.trans (add_le_add_right h2 _)
    norm_num [short, Params.Γ, Params.nE, Params.Λ] at h3
  · have := h.2.2.2; norm_num [short, Params.Γ] at this

end Examples

end SIRS.VaccinatedNetwork
