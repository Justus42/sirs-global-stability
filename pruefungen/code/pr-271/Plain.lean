module

public import SIRS.AgeStructure.Main

public section

/-!
Counter-reading for pull request 271: the counterexample with single functions `S, I, R` of age, all rates
written out as numbers and no definition of the author in the statements of `plain_equilibria` and `plain_R0`.
The proofs use `counterexample` and lemmas about the population of the example.
-/

open Set MeasureTheory

namespace Plain

/-- The population: `B` up to age 24, then linearly down to `0` at age 27. -/
noncomputable def N (B a : ℝ) : ℝ := if a ≤ 24 then B else B * (27 - a) / 3

/-- The pressure that the infected of the ages from 24 to 27 exert. -/
noncomputable def press (B : ℝ) (I : ℝ → ℝ) : ℝ := 200 / (3 * B) * ∫ σ in (24 : ℝ)..27, I σ

/-- An equilibrium with infection, range of age by range of age, up to finitely many ages. -/
structure Eq (B : ℝ) (S I R : ℝ → ℝ) : Prop where
  cont : ContinuousOn S (Icc 0 27) ∧ ContinuousOn I (Icc 0 27) ∧ ContinuousOn R (Icc 0 27)
  nonneg : ∀ a ∈ Icc (0 : ℝ) 27, 0 ≤ S a ∧ 0 ≤ I a ∧ 0 ≤ R a
  sum : ∀ a ∈ Icc (0 : ℝ) 27, S a + I a + R a = N B a
  start : S 0 = B ∧ I 0 = 0 ∧ R 0 = 0
  infected : ∃ a ∈ Ioo (0 : ℝ) 27, 0 < I a
  ode : ∃ F : Set ℝ, F.Finite ∧ ∀ a, a ∉ F →
    (a ∈ Ioo (0 : ℝ) 20 → HasDerivAt S (-(press B I * S a)) a ∧
      HasDerivAt I (press B I * S a - 10 * I a) a ∧ HasDerivAt R (10 * I a) a) ∧
    (a ∈ Ioo (20 : ℝ) 21 → HasDerivAt S (-(2000 * press B I * S a)) a ∧
      HasDerivAt I (2000 * press B I * S a) a ∧ HasDerivAt R 0 a) ∧
    (a ∈ Ioo (21 : ℝ) 22 → HasDerivAt S (-(press B I * S a) + 10 * R a) a ∧
      HasDerivAt I (press B I * S a) a ∧ HasDerivAt R (-(10 * R a)) a) ∧
    (a ∈ Ioo (22 : ℝ) 24 → HasDerivAt S (-(press B I * S a)) a ∧
      HasDerivAt I (press B I * S a - 10 * I a) a ∧ HasDerivAt R (10 * I a) a) ∧
    (a ∈ Ioo (24 : ℝ) 27 → HasDerivAt S (-(press B I * S a) - S a / (27 - a)) a ∧
      HasDerivAt I (press B I * S a - 10 * I a - I a / (27 - a)) a ∧
      HasDerivAt R (10 * I a - R a / (27 - a)) a)

open SIRS.AgeStructure

theorem N_eq {B a : ℝ} (ha : a ∈ Icc (0 : ℝ) 27) : (rates B).pop a = N B a := by
  rw [pop_eq B ha.1 ha.2, N]
  split_ifs with h
  · rw [dens_young h, mul_one]
  · rw [dens_old (not_le.1 h).le]; ring

theorem force_plain (B : ℝ) (I : ℝ → ℝ) (a : ℝ) :
    (rates B).force I a = (if 20 ≤ a ∧ a < 21 then 2000 else 1) * press B I := by
  have h : ∀ σ, (rates B).β a σ * I σ = (if 20 ≤ a ∧ a < 21 then 2000 else 1) *
      (if 24 ≤ σ then 200 / (3 * B) * I σ else 0) := fun σ => by
    simp only [rates]; split_ifs <;> ring
  have h' : (rates B).ω = 27 := rfl
  rw [Params.force, h']
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_cut, intervalIntegral.integral_const_mul, press]

theorem eq_of {B : ℝ} {S I R : ℝ → ℝ} (h : (rates B).IsEndemic S I R) : Eq B S I R := by
  obtain ⟨⟨h1, h2, h3, -, h5, F, hF, h6⟩, h7⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 27 := by constructor <;> norm_num
  refine ⟨h1, h2, fun a ha => (h3 a ha).trans (N_eq ha), ⟨?_, h5⟩, h7, F, hF, fun a haF => ?_⟩
  · have := (h3 0 h0).trans (N_eq h0)
    rw [h5.1, h5.2, N, ite_eq_left (by norm_num)] at this
    linarith
  · simp only [force_plain] at h6
    simp only [rates] at h6
    refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_⟩ <;>
    · obtain ⟨u, v⟩ := ha
      have := h6 a ⟨by linarith, by linarith⟩ haF
      have c1 : (20 ≤ a) ∨ ¬ (20 ≤ a) := em _
      obtain ⟨p, q, r⟩ := this
      refine ⟨p.congr_deriv ?_, q.congr_deriv ?_, r.congr_deriv ?_⟩ <;>
      · split_ifs <;> first | (exfalso; grind) | ring

/-- Three equilibria with infection, with strictly increasing pressure. -/
theorem plain_equilibria {B : ℝ} (hB : 0 < B) : ∃ S₁ I₁ R₁ S₂ I₂ R₂ S₃ I₃ R₃ : ℝ → ℝ,
    Eq B S₁ I₁ R₁ ∧ Eq B S₂ I₂ R₂ ∧ Eq B S₃ I₃ R₃ ∧
    0 < press B I₁ ∧ press B I₁ < press B I₂ ∧ press B I₂ < press B I₃ := by
  obtain ⟨-, -, -, S₁, I₁, R₁, S₂, I₂, R₂, S₃, I₃, R₃, e₁, e₂, e₃, h⟩ := counterexample B hB
  have h0 := h 0 ⟨le_rfl, by simp only [rates]; norm_num⟩
  simp only [force_plain, show ¬ ((20 : ℝ) ≤ 0 ∧ (0 : ℝ) < 21) by norm_num, ite_false, one_mul] at h0
  exact ⟨_, _, _, _, _, _, _, _, _, eq_of e₁, eq_of e₂, eq_of e₃, h0⟩

/-- `R0`: *every* bounded operator on `L¹(0, 27)` that is given by (3.14), with the rates written out, has
a spectral radius between 10 and 10.001. -/
theorem plain_R0 {B : ℝ} (hB : 0 < B)
    (K : Lp ℂ 1 (volume.restrict (Ioo (0 : ℝ) 27)) →L[ℂ] Lp ℂ 1 (volume.restrict (Ioo (0 : ℝ) 27)))
    (hK : ∀ φ : Lp ℂ 1 (volume.restrict (Ioo (0 : ℝ) 27)),
      K φ =ᵐ[volume.restrict (Ioo (0 : ℝ) 27)] fun a => ∫ σ in (0 : ℝ)..27,
        (((if 20 ≤ a ∧ a < 21 then 2000 else 1) * (if 24 ≤ σ then 200 / (3 * B) else 0) * N B σ : ℝ) : ℂ) *
        ∫ η in 0..σ, ((Real.exp (-∫ ξ in η..σ, if ξ < 20 ∨ 22 ≤ ξ then (10 : ℝ) else 0) : ℝ) : ℂ) * φ η) :
    ENNReal.ofReal 10 < spectralRadius ℂ K ∧ spectralRadius ℂ K < ENNReal.ofReal 10.001 := by
  obtain ⟨-, -, ⟨r, ⟨h0, K', hK', hr⟩, h1, h2⟩, -⟩ := counterexample B hB
  have e : K = K' := by
    ext1 φ
    refine Lp.ext ((hK φ).trans (.trans (.of_forall fun a => ?_) (hK' φ).symm))
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le (by norm_num)] at hσ
    simp only [← N_eq (B := B) hσ]
    rfl
  have hr' : spectralRadius ℂ K = ENNReal.ofReal r := (congrArg (spectralRadius ℂ) e).trans hr
  rw [hr']
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h1, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h2⟩

/-- Two of the equilibria differ within the ages. -/
theorem plain_not_unique {B : ℝ} (hB : 0 < B) : ∃ S I R S' I' R' : ℝ → ℝ,
    Eq B S I R ∧ Eq B S' I' R' ∧ ∃ a ∈ Icc (0 : ℝ) 27, I a ≠ I' a := by
  obtain ⟨S₁, I₁, R₁, S₂, I₂, R₂, _, _, _, e₁, e₂, -, -, h, -⟩ := plain_equilibria hB
  refine ⟨_, _, _, _, _, _, e₁, e₂, ?_⟩
  by_contra hc
  push Not at hc
  refine h.ne ?_
  rw [press, press]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le (by norm_num)] at hσ
  exact hc σ ⟨by linarith [hσ.1], hσ.2⟩

/-- `UniquenessClaim` is not refuted by an empty assumption: the example satisfies all of them, and the two
equilibria already differ in the infected. -/
theorem claim_not_empty : ∃ P : Params, P.Valid ∧ P.Separable ∧ (∃ r, P.HasR0 r ∧ 1 < r) ∧
    ∃ S I R S' I' R' : ℝ → ℝ, P.IsEndemic S I R ∧ P.IsEndemic S' I' R' ∧
      ¬ EqOn I I' (Icc 0 P.ω) := by
  obtain ⟨hV, hS, ⟨r, hr, h1, -⟩, S₁, I₁, R₁, S₂, I₂, R₂, _, _, _, e₁, e₂, -, h⟩ := counterexample 1 one_pos
  refine ⟨_, hV, hS, ⟨r, hr, by linarith⟩, _, _, _, _, _, _, e₁, e₂, fun he => ?_⟩
  exact (h 0 ⟨le_rfl, hV.ω_pos⟩).2.1.ne (force_congr _ hV.ω_pos.le he 0)

#print axioms plain_equilibria
#print axioms plain_R0
#print axioms plain_not_unique
#print axioms claim_not_empty

end Plain
