module

public import SIRS.AgeStructure.ShortStatement
public import SIRS.AgeStructure.ShortCohort
public import SIRS.AgeStructure.SharpMain

@[expose] public section

/-!
# SIRS with age structure: short infections and long immunity

`low_level`, `low_transmission`, `low_level_numbers`, `low_transmission_numbers` and `short_example` prove the
statements of `SIRS/AgeStructure/ShortStatement.lean`.
-/

open Set MeasureTheory

namespace SIRS.AgeStructure

namespace Setting

variable {C T ℓ : ℝ} {g w b H : ℝ → ℝ}

/-- `(1 + c) * δ₀ + (1 + 1 / c) * F = γ₀` for `F = (√γ₀ - √δ₀) ^ 2` and the best `c`. -/
theorem best_factor {γ₀ δ₀ : ℝ} (h0 : 0 < δ₀) (h : δ₀ < γ₀) : ∃ c > 0,
    (1 + c) * δ₀ + (1 + c⁻¹) * (√γ₀ - √δ₀) ^ 2 = γ₀ := by
  have hy := Real.sqrt_pos.2 h0
  have hx : 0 < √γ₀ - √δ₀ := sub_pos.2 (Real.sqrt_lt_sqrt h0.le h)
  have e1 := Real.sq_sqrt h0.le
  have e2 := Real.sq_sqrt (h0.trans h).le
  refine ⟨(√γ₀ - √δ₀) / √δ₀, div_pos hx hy, ?_⟩
  generalize √δ₀ = y at *
  generalize √γ₀ = z at *
  rw [← e1, ← e2, inv_div]
  field_simp
  ring

/-- Below the bound, more pressure by the same factor gives less than proportionally more infected. -/
theorem lt_of_lt_low (S : Setting C T ℓ g w b H) {γ₀ δ₀ : ℝ} (h0 : 0 ≤ δ₀) (hδ : δ₀ ≤ γ₀)
    (rates : ∀ᵐ t, t ∈ Ioo 0 T → γ₀ ≤ g t ∧ w t ≤ δ₀) {J J' : ℝ} (hJ0 : 0 < J) (hJ : J < J')
    (low : ∀ᵐ t, t ∈ Ioo 0 T → J' * b t ≤ (√γ₀ - √δ₀) ^ 2) {i r i' r' : ℝ → ℝ}
    (h : Cohort g w (fun t => J * b t) T i r) (h' : Cohort g w (fun t => J' * b t) T i' r') :
    J * ∫ t in 0..T, H t * i' t < J' * ∫ t in 0..T, H t * i t := by
  have hJ' := hJ0.trans hJ
  have h1 : 1 ≤ max J' 1 := le_max_right _ _
  have hk : 1 < J' / J := (one_lt_div hJ0).2 hJ
  have e : (fun t => J' / J * (J * b t)) = fun t => J' * b t := by funext t; field_simp
  have hg := S.up S.hg h1
  have hw := S.up S.hw h1
  have hl := S.rate hJ0.le (hJ.le.trans (le_max_left _ _)) h1
  have hl' : Rate (C * max J' 1) fun t => J' / J * (J * b t) := by
    rw [e]; exact S.rate hJ'.le (le_max_left _ _) h1
  have hlow : ∀ t ∈ Ioo 0 T, J * ℓ ≤ J * b t := fun t ht => mul_le_mul_of_nonneg_left (S.low t ht) hJ0.le
  have key : ∀ t ∈ Ioo 0 T, i' t < J' / J * i t := by
    intro t ht
    rcases h0.eq_or_lt with h0 | h0
    · refine Cohort.lt_of_lifelong hg hw hl hl' hk (mul_pos hJ0 S.ℓ_pos) hlow h (by rwa [e]) ?_ ⟨ht.1, ht.2.le⟩
      filter_upwards [rates] with t h2 ht
      exact le_antisymm ((h2 ht).2.trans h0.ge) (S.hw.nonneg t)
    · have hlt : δ₀ < γ₀ := by
        refine hδ.lt_of_ne fun h3 => ?_
        obtain ⟨t, ht, h4⟩ := exists_of_ae S.T_pos low
        rw [h3, sub_self, zero_pow two_ne_zero] at h4
        exact absurd h4 (not_le.2 (mul_pos hJ' (S.ℓ_pos.trans_le (S.low t ht))))
      obtain ⟨c, hc, hcF⟩ := best_factor h0 hlt
      refine Cohort.lt_of_fast hg hw hl hl' hk (mul_pos hJ0 S.ℓ_pos) hlow h (by rwa [e]) hc ?_ ⟨ht.1, ht.2.le⟩
      filter_upwards [rates, low] with t h2 h3 ht
      have e' : J' / J * (J * b t) = J' * b t := congr_fun e t
      rw [e']
      have hci := inv_pos.2 hc
      have b1 := mul_le_mul_of_nonneg_left (h2 ht).2 (by linarith : 0 ≤ 1 + c)
      have b2 := mul_le_mul_of_nonneg_left (h3 ht) (by linarith : 0 ≤ 1 + c⁻¹)
      linarith [(h2 ht).1]
  have := S.integral_lt (h'.dx.continuousOn S.T_pos.le) ((h.dx.continuousOn S.T_pos.le).const_mul (J' / J)) key
  have e2 : ∫ t in 0..T, H t * (J' / J * i t) = J' / J * ∫ t in 0..T, H t * i t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [e2, div_mul_eq_mul_div, lt_div_iff₀ hJ0] at this
  linarith

/-- **At most one low level.** -/
theorem unique_low (S : Setting C T ℓ g w b H) {γ₀ δ₀ : ℝ} (h0 : 0 ≤ δ₀) (hδ : δ₀ ≤ γ₀)
    (rates : ∀ᵐ t, t ∈ Ioo 0 T → γ₀ ≤ g t ∧ w t ≤ δ₀) {J J' : ℝ} (hJ : 0 < J) (hJ' : 0 < J')
    (low : ∀ᵐ t, t ∈ Ioo 0 T → J * b t ≤ (√γ₀ - √δ₀) ^ 2)
    (low' : ∀ᵐ t, t ∈ Ioo 0 T → J' * b t ≤ (√γ₀ - √δ₀) ^ 2) {i r i' r' : ℝ → ℝ}
    (h : Cohort g w (fun t => J * b t) T i r) (h' : Cohort g w (fun t => J' * b t) T i' r')
    (e : ∫ t in 0..T, H t * i t = J) (e' : ∫ t in 0..T, H t * i' t = J') : J = J' := by
  rcases lt_trichotomy J J' with h1 | h1 | h1
  · have := S.lt_of_lt_low h0 hδ rates hJ h1 low' h h'
    rw [e, e'] at this; linarith
  · exact h1
  · have := S.lt_of_lt_low h0 hδ rates hJ' h1 low h' h
    rw [e, e'] at this; linarith

/-- If transmission is weak, every pressure that reproduces itself is low. -/
theorem low_of_weak (S : Setting C T ℓ g w b H) {γ₀ K : ℝ} (h0 : 0 ≤ γ₀)
    (rates : ∀ᵐ t, t ∈ Ioo 0 T → γ₀ ≤ g t) (weak : ∀ᵐ t, t ∈ Ioo 0 T → (∫ σ in 0..T, H σ) * b t ≤ K)
    {J : ℝ} (hJ : 0 < J) {i r : ℝ → ℝ} (h : Cohort g w (fun t => J * b t) T i r)
    (e : ∫ t in 0..T, H t * i t = J) : ∀ᵐ t, t ∈ Ioo 0 T → J * b t ≤ K - γ₀ := by
  have hT := S.T_pos.le
  have h1 : (1 : ℝ) ≤ max J 1 := le_max_right _ _
  set H₀ := ∫ σ in 0..T, H σ with hH₀
  have hpos : 0 < H₀ := by
    have := S.integral_lt (f₁ := fun _ => 0) (f₂ := fun _ => 1) continuousOn_const continuousOn_const
      fun _ _ => one_pos
    simpa only [mul_zero, mul_one, intervalIntegral.integral_zero] using this
  -- `X` bounds the pressure
  set X := J * K / H₀ with hX
  have hXH : X * H₀ = J * K := div_mul_cancel₀ _ hpos.ne'
  have hbX : ∀ᵐ t, t ∈ Ioo 0 T → J * b t ≤ X := by
    filter_upwards [weak] with t h2 ht
    rw [hX, le_div_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left (h2 ht) hJ.le]
  have hX0 : 0 < X := by
    obtain ⟨t, ht, h2⟩ := exists_of_ae S.T_pos hbX
    exact (mul_pos hJ (S.ℓ_pos.trans_le (S.low t ht))).trans_le h2
  have hi : ∀ a ∈ Icc 0 T, (X + γ₀) * i a ≤ X := fun a ha => by
    have := (((AEDeriv.const X 0 T).sub (h.dx.const_mul (X + γ₀))).mono le_rfl ha.1 ha.2).nonneg_of_nonneg
      ha.1 (K := X + γ₀) (by
        filter_upwards [rates, hbX] with t h2 h3 ht
        have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le ha.2⟩
        obtain ⟨n1, n2, n3⟩ := h.shares_nonneg (S.up S.hg h1) (S.up S.hw h1)
          (S.rate hJ.le (le_max_left _ _) h1) (Ioo_subset_Icc_self ht')
        have b1 := mul_le_mul_of_nonneg_right (h3 ht') n3
        have b2 := mul_le_mul_of_nonneg_right (h2 ht') n1
        have b3 := mul_nonneg hX0.le n2
        have b4 : J * b t - J * b t * (i t + r t) - g t * i t ≤ X - (X + γ₀) * i t := by linarith
        have b5 := mul_le_mul_of_nonneg_left b4 (by linarith : 0 ≤ X + γ₀)
        linarith) (by simp [h.x_zero, hX0.le])
    linarith
  have h2 := S.integral_mono ((h.dx.continuousOn hT).const_mul (X + γ₀)) (f₂ := fun _ => X) continuousOn_const
    fun t ht => hi t (Ioo_subset_Icc_self ht)
  have e1 : ∫ t in 0..T, H t * ((X + γ₀) * i t) = (X + γ₀) * J := by
    rw [← e, ← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [e1, intervalIntegral.integral_mul_const, ← hH₀, mul_comm H₀, hXH, mul_comm J K] at h2
  have h3 := le_of_mul_le_mul_right h2 hJ
  filter_upwards [hbX] with t h4 ht
  linarith [h4 ht]

end Setting

/-- The bounds of the rates cannot be negative. -/
theorem Params.RateBounds.nonneg {P : Params} (hV : P.Valid) {γ₀ δ₀ : ℝ} (hR : P.RateBounds γ₀ δ₀) : 0 ≤ δ₀ := by
  obtain ⟨C, hC⟩ := hV.bounded
  obtain ⟨a, ha, h⟩ := exists_of_ae hV.ω_pos ((ae_restrict_iff' measurableSet_Ioo).1 hR)
  exact (hC a ha).2.2.1.1.trans h.2

section

variable {P : Params} {C ℓ γ₀ δ₀ : ℝ} {b h : ℝ → ℝ}

theorem Mix.rateBounds (_M : Mix P C ℓ b h) (hR : P.RateBounds γ₀ δ₀) :
    ∀ᵐ t, t ∈ Ioo 0 P.ω → γ₀ ≤ cut P P.γ t ∧ cut P P.δ t ≤ δ₀ := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hR] with t h2 ht
  rw [cut_eq _ ht, cut_eq _ ht]; exact h2 ht

/-- Two pressures that reproduce themselves and are equal give the same equilibrium. -/
theorem Mix.eqOn (M : Mix P C ℓ b h) {J : ℝ} (hJ : 0 < J) {i r i' r' S I R S' I' R' : ℝ → ℝ}
    (H : Cohort (cut P P.γ) (cut P P.δ) (fun t => J * b t) P.ω i r)
    (H' : Cohort (cut P P.γ) (cut P P.δ) (fun t => J * b t) P.ω i' r')
    (hE : ∀ a ∈ Icc 0 P.ω, S a = P.pop a * (1 - i a - r a) ∧ I a = P.pop a * i a ∧ R a = P.pop a * r a)
    (hE' : ∀ a ∈ Icc 0 P.ω, S' a = P.pop a * (1 - i' a - r' a) ∧ I' a = P.pop a * i' a ∧ R' a = P.pop a * r' a) :
    EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω) := by
  obtain ⟨hg, hw, hl⟩ := M.rates hJ.le
  have hu := fun a (ha : a ∈ Icc 0 P.ω) => H.unique H' hg hw hl hl (ae_of_all _ fun _ _ => rfl) ha
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [(hE a ha).1, (hE' a ha).1, (hu a ha).1, (hu a ha).2]
  · rw [(hE a ha).2.1, (hE' a ha).2.1, (hu a ha).1]
  · rw [(hE a ha).2.2, (hE' a ha).2.2, (hu a ha).2]

/-- The force of infection of an equilibrium is its pressure times the susceptibility. -/
theorem Mix.force_level (M : Mix P C ℓ b h) {J : ℝ} {i I : ℝ → ℝ} (e : ∫ σ in 0..P.ω, h σ * P.pop σ * i σ = J)
    (hI : ∀ a ∈ Icc 0 P.ω, I a = P.pop a * i a) {a : ℝ} (ha : a ∈ Ioo 0 P.ω) : P.force I a = J * b a := by
  rw [M.force_eq I ha, ← e]
  congr 1
  exact M.integral_congr fun σ hσ => by rw [hI σ (Ioo_subset_Icc_self hσ)]; ring

end

/-- **At most one low level.** -/
theorem low_level : LowLevelTheorem := by
  intro P hV hS γ₀ δ₀ hδ hR S I R S' I' R' E E' hF hF'
  obtain ⟨C, ℓ, b, h, M⟩ := exists_mix hV hS
  obtain ⟨J, i, r, hJ, H, e, hE⟩ := M.balance E
  obtain ⟨J', i', r', hJ', H', e', hE'⟩ := M.balance E'
  have low : ∀ᵐ t, t ∈ Ioo 0 P.ω → J * b t ≤ (√γ₀ - √δ₀) ^ 2 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hF] with t h1 ht
    rw [← M.force_level e (fun a ha => (hE a ha).2.1) ht]; exact h1 ht
  have low' : ∀ᵐ t, t ∈ Ioo 0 P.ω → J' * b t ≤ (√γ₀ - √δ₀) ^ 2 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hF'] with t h1 ht
    rw [← M.force_level e' (fun a ha => (hE' a ha).2.1) ht]; exact h1 ht
  obtain rfl := M.setting.unique_low (hR.nonneg hV) hδ (M.rateBounds hR) hJ hJ' low low' H H' e e'
  exact M.eqOn hJ H H' hE hE'

/-- **Exactly one level if transmission is weak.** -/
theorem low_transmission : LowTransmissionTheorem := by
  intro P hV hS γ₀ δ₀ hδ hR hF ⟨ρ, hρ, h1⟩
  obtain ⟨C, ℓ, b, h, M⟩ := exists_mix hV hS
  have hC := M.setting.C_nonneg
  have h0 := hR.nonneg hV
  obtain ⟨A, y, hA⟩ : ∃ A y, Setting.First (cut P P.γ) (cut P P.δ) b P.ω A y :=
    exists_sys hV.ω_pos.le hC M.setting.hg M.setting.hw ⟨measurable_const, fun _ => le_rfl, fun _ => hC⟩
      M.setting.hb.measurable (D := C) fun t => by
        rw [abs_of_nonneg (M.setting.hb.nonneg t)]; exact M.setting.hb.le t
  obtain ⟨J, i, r, hJ, H, e⟩ := M.setting.exists_balance hA (hρ.unique (M.hasR0 hA) ▸ h1)
  have low : ∀ {J : ℝ} {i r : ℝ → ℝ}, 0 < J → Cohort (cut P P.γ) (cut P P.δ) (fun t => J * b t) P.ω i r →
      ∫ σ in 0..P.ω, h σ * P.pop σ * i σ = J → ∀ᵐ t, t ∈ Ioo 0 P.ω → J * b t ≤ (√γ₀ - √δ₀) ^ 2 := by
    intro J i r hJ H e
    have := M.setting.low_of_weak (h0.trans hδ) ((M.rateBounds hR).mono fun t h2 ht => (h2 ht).1)
      (K := γ₀ + (√γ₀ - √δ₀) ^ 2) (by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hF] with t h2 ht
        rw [← M.force_eq _ ht]; exact h2 ht) hJ H e
    simpa only [add_sub_cancel_left] using this
  refine ⟨_, _, _, M.isEndemicAE hJ H e, fun S' I' R' E' => ?_⟩
  obtain ⟨J', i', r', hJ', H', e', hE'⟩ := M.balance E'
  obtain rfl := M.setting.unique_low h0 hδ (M.rateBounds hR) hJ' hJ (low hJ' H' e') (low hJ H e) H' H e' e
  exact M.eqOn hJ H' H hE' fun a _ => ⟨rfl, rfl, rfl⟩

/-- `(√γ₀ - √2) ^ 2` is more than half of `γ₀` if the infection lasts at most 14 days. -/
theorem half_le_bound {γ₀ : ℝ} (h : 365 / 14 ≤ γ₀) : γ₀ / 2 ≤ (√γ₀ - √2) ^ 2 := by
  have h1 : √2 ≤ 1.415 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : (5.1 : ℝ) ≤ √γ₀ := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h3 : √γ₀ ^ 2 = γ₀ := Real.sq_sqrt (by linarith)
  have h4 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1), Real.sqrt_nonneg (2 : ℝ)]

theorem low_level_numbers : LowLevelNumbers := by
  intro P hV hS hR S I R S' I' R' E E' hF hF'
  have h1 : (13 : ℝ) ≤ (√(365 / 14) - √2) ^ 2 := by linarith [half_le_bound (le_refl (365 / 14 : ℝ))]
  exact low_level P hV hS _ _ (by norm_num) hR _ _ _ _ _ _ E E' (hF.mono fun _ h => h.trans h1)
    (hF'.mono fun _ h => h.trans h1)

theorem low_transmission_numbers : LowTransmissionNumbers := by
  intro P hV hS γ₀ hγ hR hF hr
  exact low_transmission P hV hS γ₀ 2 (by linarith) hR
    (hF.mono fun _ h => h.trans (by linarith [half_le_bound hγ])) hr

/-- **The assumptions can be satisfied together.** Susceptibility is `1` up to the age `2` and then `9 / 10`. Only people
from the age `3` on infect others, and nobody lives longer than `4` years. -/
theorem short_example : ShortExampleTheorem := by
  intro B hB
  set g : ℝ := 365 / 14 with hg
  have hS : StepAges 1 2 3 4 1 (9 / 10) g 2 B (3 * g) :=
    ⟨one_pos, one_lt_two, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num [hg], two_pos, hB,
      by norm_num [hg]⟩
  set P := stepRates 1 2 3 4 1 (9 / 10) g 2 B (3 * g) with hP
  have M := hS.mix
  have hC := M.setting.C_nonneg
  have hhalf : ∫ σ in (3 : ℝ)..4, reach 3 4 σ = 1 / 2 := by
    have h1 : ∫ σ in (3 : ℝ)..4, reach 3 4 σ = ∫ σ in (3 : ℝ)..4, (4 - σ) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le (by norm_num)] at hx
        rw [hS.reach_old hx.1]; norm_num
    rw [h1, intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const, integral_id]
    norm_num
  have hconst : ∀ c : ℝ, ∫ σ in (0 : ℝ)..4, oldInfect 3 B (3 * g) σ * P.pop σ * c = 3 / 2 * g * c := fun c => by
    rw [hS.integral_weight (f := fun _ => c) continuousOn_const, intervalIntegral.integral_mul_const, hhalf]; ring
  obtain ⟨A, y, hA⟩ : ∃ A y, Setting.First (cut P P.γ) (cut P P.δ) (steps 1 2 1 (9 / 10)) P.ω A y :=
    exists_sys M.valid.ω_pos.le hC M.setting.hg M.setting.hw ⟨measurable_const, fun _ => le_rfl, fun _ => hC⟩
      M.setting.hb.measurable (D := _) fun t => by
        rw [abs_of_nonneg (M.setting.hb.nonneg t)]; exact M.setting.hb.le t
  have hg0 : 0 < g := by norm_num [hg]
  -- the infected, if everybody is susceptible
  have hA3 : ∀ a ∈ Icc (3 : ℝ) 4, 4 / 5 / g ≤ A a := by
    intro a ha
    have ha' : a ∈ Icc 0 P.ω := ⟨by linarith [ha.1], ha.2⟩
    have h1 := ((hA.dx.sub (AEDeriv.const (9 / 10 / g) 0 P.ω)).mono le_rfl ha'.1 ha'.2).exp_le ha'.1 (K := g)
      (ae_of_all _ fun t ht => by
        have ht' : t ∈ Ioo 0 P.ω := ⟨ht.1, ht.2.trans_le ha.2⟩
        have h2 : cut P P.γ t = g := cut_eq _ ht'
        have h4 := (steps_mem (a₁ := 1) (a₂ := 2) (le_refl (1 : ℝ)) (by norm_num : (9 / 10 : ℝ) ≤ 1) t).1
        have h5 : g * (9 / 10 / g) = 9 / 10 := by field_simp
        rw [h2]
        linarith)
    rw [hA.x_zero, mul_zero, Real.exp_zero, mul_one, zero_sub] at h1
    have h2 : 10 ≤ Real.exp (g * a) := by
      have h4 := Real.add_one_le_exp (g * a)
      have h5 := mul_le_mul_of_nonneg_left ha.1 hg0.le
      have h6 : 9 ≤ g * 3 := by norm_num [hg]
      linarith
    by_contra hcon
    have h4 : A a - 9 / 10 / g < -(1 / 10 / g) := by
      have : 4 / 5 / g = 9 / 10 / g - 1 / 10 / g := by ring
      linarith [not_le.1 hcon]
    have h5 := mul_lt_mul_of_pos_right h4 (Real.exp_pos (g * a))
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / 10 / g)
    have h7 : 1 / 10 / g * 10 = 1 / g := by ring
    have h8 : 9 / 10 / g < 1 / g := div_lt_div_of_pos_right (by norm_num) hg0
    linarith
  refine ⟨P, hS.valid, hS.separable, rfl, fun _ => ⟨rfl, rfl⟩, ?_, ⟨_, M.hasR0 hA, ?_⟩, 2, ?_, 3, ?_, ?_⟩
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun a ha => ?_
    have h1 := hconst 1
    simp only [mul_one] at h1
    have h2 := (hS.steps_nonneg a).2
    rw [M.force_eq _ ha]
    change (∫ σ in (0 : ℝ)..4, _) * _ ≤ _
    rw [h1]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_one _)
  · have hAc : ContinuousOn A (Icc 0 4) := hA.dx.continuousOn M.valid.ω_pos.le
    have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 4) →
        IntervalIntegrable (fun σ => reach 3 4 σ * f σ) volume 3 4 := fun hf =>
      (StepAges.reach_continuous.continuousOn.mul (hf.mono (by
        rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num)))).intervalIntegrable
    have h1 : ∫ σ in (3 : ℝ)..4, reach 3 4 σ * (4 / 5 / g) ≤ ∫ σ in (3 : ℝ)..4, reach 3 4 σ * A σ :=
      intervalIntegral.integral_mono_on (by norm_num) (hint continuousOn_const) (hint hAc) fun σ hσ =>
        mul_le_mul_of_nonneg_left (hA3 σ hσ) (by rw [hS.reach_old hσ.1]; linarith [hσ.2])
    rw [intervalIntegral.integral_mul_const, hhalf] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * g)
    have h3 : 3 * g * (1 / 2 * (4 / 5 / g)) = 6 / 5 := by field_simp; norm_num
    have h4 := hS.integral_weight hAc
    rw [h3] at h2
    exact (lt_of_lt_of_le (by norm_num) h2).trans_eq h4.symm
  · exact ⟨by norm_num, by norm_num [hP, stepRates]⟩
  · exact ⟨by norm_num, by norm_num [hP, stepRates]⟩
  · intro a ha a' ha' σ hσ
    have h1 : steps 1 2 1 (9 / 10) a = 1 := by simp only [steps, ite_eq_left ha.2, ite_self]
    have h2 : steps 1 2 1 (9 / 10) a' = 9 / 10 := by
      rw [steps, ite_eq_right (not_lt.2 (by linarith [ha'.1])), ite_eq_right (not_lt.2 ha'.1.le)]
    have h3 : oldInfect 3 B (3 * g) σ = 3 * g / B := ite_eq_left hσ.1.le
    have h4 : 0 < 3 * g / B := by positivity
    change steps 1 2 1 (9 / 10) a' * oldInfect 3 B (3 * g) σ < steps 1 2 1 (9 / 10) a * oldInfect 3 B (3 * g) σ
    rw [h1, h2, h3]
    linarith

end SIRS.AgeStructure
