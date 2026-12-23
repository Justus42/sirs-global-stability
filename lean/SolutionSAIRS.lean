module

public import SIRS.VaccinatedStages.Main

/-!
# The proofs for `ChallengeSAIRS.lean`

The proof development is the folder `SIRS/VaccinatedStages/` of this project. It proves the theorem in other
letters and for the three fractions `a`, `y`, `z` (here `A`, `I`, `R`), with `x = 1 - a - y - z` (here `S`):
`VaccinatedStages.conjecture15`. This file repeats the definitions of `ChallengeSAIRS.lean` word for word and
translates.
-/

@[expose] public section

open Set Filter Topology

namespace SAIRS

/-! ## The model -/

/-- The rates of system (1). -/
structure Rates where
  /-- Infection rate from people in stage `A`. -/
  βA : ℝ
  /-- Infection rate from people in stage `I`. -/
  βI : ℝ
  /-- Rate of the step from stage `A` to stage `I`. -/
  α : ℝ
  /-- Recovery rate from stage `A`. -/
  δA : ℝ
  /-- Recovery rate from stage `I`. -/
  δI : ℝ
  /-- Rate at which immunity is lost. For `γ = 0` it lasts for life. -/
  γ : ℝ
  /-- Vaccination rate of the susceptible. -/
  ν : ℝ
  /-- Birth rate, equal to the death rate. -/
  μ : ℝ

namespace Rates

/-- The assumptions on the rates: no rate is negative, people in stage `A` can reach stage `I`, and people
leave stage `I`, by recovery or by death. -/
structure Valid (r : Rates) : Prop where
  βA_nonneg : 0 ≤ r.βA
  βI_nonneg : 0 ≤ r.βI
  α_pos : 0 < r.α
  δA_nonneg : 0 ≤ r.δA
  δI_nonneg : 0 ≤ r.δI
  γ_nonneg : 0 ≤ r.γ
  ν_nonneg : 0 ≤ r.ν
  μ_nonneg : 0 ≤ r.μ
  leave_I : 0 < r.δI + r.μ

/-- The basic reproduction number, formula (5) in Lemma 2 of the paper. It is the number of infections caused
by one newly infected person during both stages, when nobody else is infected. The factor
`(γ + μ) / (ν + γ + μ)` is the fraction of susceptible people then.

Division by `0` gives `0` here. It occurs only for `γ = ν = μ = 0`, so `1 < R0` excludes this case. -/
noncomputable def R0 (r : Rates) : ℝ :=
  (r.βA + r.α * r.βI / (r.δI + r.μ)) *
    ((r.γ + r.μ) / ((r.α + r.δA + r.μ) * (r.ν + r.γ + r.μ)))

/-- Right-hand side of the equation for `S`, the susceptible. -/
def dS (r : Rates) (S A I R : ℝ) : ℝ :=
  r.μ - (r.βA * A + r.βI * I) * S - (r.μ + r.ν) * S + r.γ * R

/-- Right-hand side of the equation for `A`, the first stage of the infection. -/
def dA (r : Rates) (S A I _R : ℝ) : ℝ :=
  (r.βA * A + r.βI * I) * S - (r.α + r.δA + r.μ) * A

/-- Right-hand side of the equation for `I`, the second stage of the infection. -/
def dI (r : Rates) (_S A I _R : ℝ) : ℝ :=
  r.α * A - (r.δI + r.μ) * I

/-- Right-hand side of the equation for `R`, the immune. -/
def dR (r : Rates) (S A I R : ℝ) : ℝ :=
  r.δA * A + r.δI * I + r.ν * S - (r.γ + r.μ) * R

/-- The four functions of time `S A I R` solve system (1) for all `t ≥ 0`. At `t = 0` the derivative is
one-sided, and values at `t < 0` play no role. -/
def Solves (r : Rates) (S A I R : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt S (r.dS (S t) (A t) (I t) (R t)) (Ici 0) t ∧
    HasDerivWithinAt A (r.dA (S t) (A t) (I t) (R t)) (Ici 0) t ∧
    HasDerivWithinAt I (r.dI (S t) (A t) (I t) (R t)) (Ici 0) t ∧
    HasDerivWithinAt R (r.dR (S t) (A t) (I t) (R t)) (Ici 0) t

/-- A state in which nothing changes: all four right-hand sides are `0`. -/
def IsEquilibrium (r : Rates) (S A I R : ℝ) : Prop :=
  r.dS S A I R = 0 ∧ r.dA S A I R = 0 ∧ r.dI S A I R = 0 ∧ r.dR S A I R = 0

/-- Somebody can still infect others. The second case asks for `0 < βI`: if stage `I` does not infect and
nobody is in stage `A`, the infection dies out without a single new case. -/
def Infectious (r : Rates) (A I : ℝ) : Prop :=
  0 < A ∨ (0 < I ∧ 0 < r.βI)

end Rates

/-- The set `Γ̄` of the paper: fractions of a population, none negative, with sum `1`. -/
def Admissible (S A I R : ℝ) : Prop :=
  0 ≤ S ∧ 0 ≤ A ∧ 0 ≤ I ∧ 0 ≤ R ∧ S + A + I + R = 1

namespace Rates

/-- **Stability** of the state `(Sₑ, Aₑ, Iₑ, Rₑ)`: a solution that starts in `Γ̄` close enough to this state
stays as close to it as desired at all times `t ≥ 0`. -/
def Stable (r : Rates) (Sₑ Aₑ Iₑ Rₑ : ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ S A I R : ℝ → ℝ, r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) →
    |S 0 - Sₑ| < η → |A 0 - Aₑ| < η → |I 0 - Iₑ| < η → |R 0 - Rₑ| < η →
    ∀ t, 0 ≤ t → |S t - Sₑ| < ε ∧ |A t - Aₑ| < ε ∧ |I t - Iₑ| < ε ∧ |R t - Rₑ| < ε

/-- **Attraction**: every solution that starts in `Γ̄` with somebody who can still infect others converges to
the state `(Sₑ, Aₑ, Iₑ, Rₑ)`. All starts in the interior of `Γ̄` are among them. -/
def Attracts (r : Rates) (Sₑ Aₑ Iₑ Rₑ : ℝ) : Prop :=
  ∀ S A I R : ℝ → ℝ, r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) → r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ)

end Rates

/-! ## Translation to the library -/

open SIRS (Solves)
open SIRS.VaccinatedStages (Params State)

namespace Rates

/-- The same rates in the letters of the library. -/
def toParams (r : Rates) : Params := ⟨r.βA, r.βI, r.α, r.δA, r.δI, r.γ, r.ν, r.μ⟩

theorem Valid.toParams {r : Rates} (h : r.Valid) : r.toParams.Valid :=
  ⟨h.βA_nonneg, h.βI_nonneg, h.α_pos, h.δA_nonneg, h.δI_nonneg, h.γ_nonneg, h.ν_nonneg, h.μ_nonneg,
    h.leave_I⟩

theorem R0_toParams {r : Rates} (h : r.Valid) (hR0 : 1 < r.R0) : 1 < r.toParams.R0 := by
  have h1 := h.leave_I
  have h2 : 0 < r.α + r.δA + r.μ := by linarith [h.α_pos, h.δA_nonneg, h.μ_nonneg]
  have h3 : 0 < r.ν + r.γ + r.μ := by
    refine lt_of_le_of_ne (by linarith [h.ν_nonneg, h.γ_nonneg, h.μ_nonneg]) fun h3 => ?_
    rw [R0, ← h3, mul_zero, div_zero, mul_zero] at hR0
    linarith
  have h4 : r.γ + r.μ + r.ν ≠ 0 := by linarith
  refine hR0.trans_eq ?_
  simp only [R0, toParams, Params.R0, Params.x₀]
  field_simp
  ring

variable {r : Rates} {S A I R : ℝ → ℝ}

/-- The sum of the fractions stays `1`. -/
theorem Solves.sum_eq (h : r.Solves S A I R) (h0 : S 0 + A 0 + I 0 + R 0 = 1) :
    ∀ t, 0 ≤ t → S t + A t + I t + R t = 1 := by
  intro t ht
  let g : ℝ → ℝ := fun t => (S t + A t + I t + R t - 1) * Real.exp (r.μ * t)
  have hg : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) x := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := h x hx
    have he : HasDerivWithinAt (fun t => Real.exp (r.μ * t)) (Real.exp (r.μ * x) * r.μ) (Ici 0) x := by
      simpa using ((hasDerivAt_id x).const_mul r.μ).exp.hasDerivWithinAt
    exact ((((h1.add h2).add h3).add h4).sub_const 1 |>.mul he).congr_deriv (by
      simp only [Pi.add_apply, dS, dA, dI, dR]; ring)
  have h1 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := g)
    (fun x hx => (hg x hx).differentiableWithinAt)
    (fun x hx => by
      have := (hg x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 x hx)
      rw [this]; ext; simp)
    (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) (show t ∈ Ici 0 from ht)
  have h2 : g 0 = 0 := by simp [g, h0]
  rw [h2] at h1
  have h3 := (mul_eq_zero.1 h1.symm).resolve_right (Real.exp_pos _).ne'
  linarith

/-- A solution of the four equations gives a solution in the library. -/
theorem Solves.toLibrary (h : r.Solves S A I R) (h0 : S 0 + A 0 + I 0 + R 0 = 1) :
    SIRS.Solves r.toParams.field fun t => (A t, I t, R t) := by
  intro t ht
  obtain ⟨-, h2, h3, h4⟩ := h t ht
  have hs : S t = 1 - A t - I t - R t := by linarith [h.sum_eq h0 t ht]
  refine (h2.prodMk (h3.prodMk h4)).congr_deriv ?_
  simp only [toParams, dA, dI, dR, Params.field, Params.newInfections, State.x, State.a, State.y, State.z, hs]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- A solution in the library gives a solution of the four equations. -/
theorem solves_of_library {u : ℝ → State} (h : SIRS.Solves r.toParams.field u) :
    r.Solves (fun t => (u t).x) (fun t => (u t).a) (fun t => (u t).y) fun t => (u t).z := by
  intro t ht
  have h1 := h t ht
  obtain ⟨f, hf⟩ : ∃ f, f = r.toParams.field (u t) := ⟨_, rfl⟩
  rw [← hf] at h1
  have ha : HasDerivWithinAt (fun t => (u t).1) f.1 (Ici 0) t := h1.fst
  have hy : HasDerivWithinAt (fun t => (u t).2.1) f.2.1 (Ici 0) t := h1.snd.fst
  have hz : HasDerivWithinAt (fun t => (u t).2.2) f.2.2 (Ici 0) t := h1.snd.snd
  refine ⟨(((ha.const_sub 1).sub hy).sub hz).congr_deriv ?_, ha.congr_deriv ?_, hy.congr_deriv ?_,
    hz.congr_deriv ?_⟩ <;>
  simp only [hf, toParams, dS, dA, dI, dR, Params.field, Params.newInfections, State.x, State.a, State.y,
    State.z] <;> ring

end Rates

/-- An admissible state in the library. -/
theorem Admissible.toLibrary {s a i q : ℝ} (h : Admissible s a i q) :
    ((a, i, q) : State) ∈ SIRS.VaccinatedStages.admissible := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  exact ⟨by simp only [State.x, State.a, State.y, State.z]; linarith, g2, g3, g4⟩

/-! ## The two theorems -/

theorem solutions (r : Rates) (hr : r.Valid) (s a i q : ℝ) (h : Admissible s a i q) :
    ∃ S A I R : ℝ → ℝ, (S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = q) ∧ r.Solves S A I R ∧
      (∀ t, 0 ≤ t → Admissible (S t) (A t) (I t) (R t)) ∧
      ∀ S' A' I' R' : ℝ → ℝ, S' 0 = s ∧ A' 0 = a ∧ I' 0 = i ∧ R' 0 = q → r.Solves S' A' I' R' →
        ∀ t, 0 ≤ t → S' t = S t ∧ A' t = A t ∧ I' t = I t ∧ R' t = R t := by
  have hx : State.x (a, i, q) = s := by
    simp only [State.x, State.a, State.y, State.z]; linarith [h.2.2.2.2]
  obtain ⟨u, hu0, hu, hadm, huni⟩ := Params.hasSolutions hr.toParams (a, i, q) h.toLibrary
  refine ⟨fun t => (u t).x, fun t => (u t).a, fun t => (u t).y, fun t => (u t).z,
    ⟨by simp only [hu0, hx], by simp only [hu0]; rfl, by simp only [hu0]; rfl,
      by simp only [hu0]; rfl⟩, Rates.solves_of_library hu, fun t ht => ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hadm t ht
    exact ⟨a1, a2, a3, a4, by simp only [State.x]; ring⟩
  · rintro S' A' I' R' ⟨b1, b2, b3, b4⟩ hS t ht
    have hsum : S' 0 + A' 0 + I' 0 + R' 0 = 1 := by rw [b1, b2, b3, b4]; exact h.2.2.2.2
    have h1 := huni _ (by simp only [b2, b3, b4]) (hS.toLibrary hsum) t ht
    have hs := hS.sum_eq hsum t ht
    simp only [← h1, State.x, State.a, State.y, State.z]
    exact ⟨by linarith, trivial, trivial, trivial⟩

theorem conjecture15 (r : Rates) (hr : r.Valid) (hR0 : 1 < r.R0) :
    ∃ Sₑ Aₑ Iₑ Rₑ : ℝ,
      (Admissible Sₑ Aₑ Iₑ Rₑ ∧ r.IsEquilibrium Sₑ Aₑ Iₑ Rₑ) ∧
      (0 < Sₑ ∧ 0 < Aₑ ∧ 0 < Iₑ ∧ (0 < r.δA ∨ 0 < r.δI ∨ 0 < r.ν → 0 < Rₑ)) ∧
      (∀ S A I R : ℝ, Admissible S A I R → r.IsEquilibrium S A I R → A ≠ 0 ∨ I ≠ 0 →
        S = Sₑ ∧ A = Aₑ ∧ I = Iₑ ∧ R = Rₑ) ∧
      r.Stable Sₑ Aₑ Iₑ Rₑ ∧ r.Attracts Sₑ Aₑ Iₑ Rₑ := by
  obtain ⟨e, he, hinf, hfe, huni, hst, hconv⟩ :=
    (SIRS.VaccinatedStages.conjecture15 _ hr.toParams).2 (Rates.R0_toParams hr hR0)
  have hI := hr.leave_I
  have hA : 0 < r.α + r.δA + r.μ := by linarith [hr.α_pos, hr.δA_nonneg, hr.μ_nonneg]
  have E1 : e.x * (r.βA * e.a + r.βI * e.y) - (r.α + r.δA + r.μ) * e.a = 0 :=
    congrArg (fun s : State => s.1) hfe
  have E2 : r.α * e.a - (r.δI + r.μ) * e.y = 0 := congrArg (fun s : State => s.2.1) hfe
  have E3 : r.δA * e.a + r.δI * e.y + r.ν * e.x - (r.γ + r.μ) * e.z = 0 :=
    congrArg (fun s : State => s.2.2) hfe
  have Es : e.x = 1 - e.a - e.y - e.z := rfl
  obtain ⟨p1, p2, p3, p4⟩ := he
  have pa : 0 < e.a := by
    refine lt_of_le_of_ne p2 fun h => ?_
    rcases hinf with h' | ⟨h', -⟩
    · exact h' h.symm
    · rw [← h] at E2
      exact h' ((mul_eq_zero.1 (by linarith : (r.δI + r.μ) * e.y = 0)).resolve_left hI.ne')
  have py : 0 < e.y := by
    refine lt_of_le_of_ne p3 fun h => ?_
    rw [← h] at E2
    linarith [mul_pos hr.α_pos pa]
  have px : 0 < e.x := by
    refine lt_of_le_of_ne p1 fun h => ?_
    rw [← h] at E1
    linarith [mul_pos hA pa]
  refine ⟨e.x, e.a, e.y, e.z, ⟨⟨p1, p2, p3, p4, by rw [Es]; ring⟩, ?_, ?_, E2, E3⟩,
    ⟨px, pa, py, ?_⟩, ?_, ?_, ?_⟩
  · rw [Es] at E1 E3 ⊢
    simp only [Rates.dS]
    linear_combination -E1 - E2 - E3
  · simp only [Rates.dA]
    linarith
  · intro h
    refine lt_of_le_of_ne p4 fun hz => ?_
    rw [← hz] at E3
    have q1 := mul_nonneg hr.δA_nonneg p2
    have q2 := mul_nonneg hr.δI_nonneg p3
    have q3 := mul_nonneg hr.ν_nonneg p1
    rcases h with h | h | h
    · linarith [mul_pos h pa]
    · linarith [mul_pos h py]
    · linarith [mul_pos h px]
  · rintro s a i q hadm ⟨-, f2, f3, f4⟩ hne
    simp only [Rates.dA, Rates.dI, Rates.dR] at f2 f3 f4
    have hs : s = 1 - a - i - q := by linarith [hadm.2.2.2.2]
    have ha : a ≠ 0 := by
      rintro rfl
      rcases hne with h | h
      · exact h rfl
      · exact h ((mul_eq_zero.1 (by linarith : (r.δI + r.μ) * i = 0)).resolve_left hI.ne')
    have h := huni (a, i, q) hadm.toLibrary (Or.inl ha) (by
      subst hs
      simp only [Rates.toParams, Params.field, Params.newInfections, State.x, State.a, State.y, State.z]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change _ = (0 : ℝ); linarith
      · change _ = (0 : ℝ); linarith
      · change _ = (0 : ℝ); linarith)
    rw [← h]
    exact ⟨hs, rfl, rfl, rfl⟩
  · intro ε hε
    obtain ⟨η, hη, H⟩ := hst (ε / 3) (by positivity)
    refine ⟨η, hη, fun S A I R hS hG d1 d2 d3 d4 t ht => ?_⟩
    have hd := H _ (hS.toLibrary hG.2.2.2.2) hG.toLibrary (by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact ⟨d2, d3, d4⟩) t ht
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
      Real.dist_eq] at hd
    obtain ⟨k1, k2, k3⟩ := hd
    change |A t - e.a| < ε / 3 at k1
    change |I t - e.y| < ε / 3 at k2
    change |R t - e.z| < ε / 3 at k3
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    have hs := hS.sum_eq hG.2.2.2.2 t ht
    have : S t - e.x = -((A t - e.a) + (I t - e.y) + (R t - e.z)) := by rw [Es]; linarith
    rw [this, abs_neg]
    linarith [abs_add_three (A t - e.a) (I t - e.y) (R t - e.z)]
  · intro S A I R hS hG hinf
    have h := hconv _ (hS.toLibrary hG.2.2.2.2) hG.toLibrary (by
      rcases hinf with h | ⟨h, hβ⟩
      · exact Or.inl h.ne'
      · exact Or.inr ⟨h.ne', hβ⟩)
    have t1 : Tendsto A atTop (𝓝 e.a) := (continuous_fst.tendsto e).comp h
    have t2 : Tendsto I atTop (𝓝 e.y) := ((continuous_fst.comp continuous_snd).tendsto e).comp h
    have t3 : Tendsto R atTop (𝓝 e.z) := ((continuous_snd.comp continuous_snd).tendsto e).comp h
    refine ⟨?_, t1, t2, t3⟩
    have t0 := ((t1.const_sub 1).sub t2).sub t3
    rw [← Es] at t0
    refine t0.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    linarith [hS.sum_eq hG.2.2.2.2 t ht]

end SAIRS
