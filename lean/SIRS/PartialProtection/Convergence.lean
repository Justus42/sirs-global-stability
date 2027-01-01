module

public import SIRS.InfectionAge.Convergence
public import SIRS.PartialProtection.Core
public import SIRS.PartialProtection.Existence

@[expose] public section

/-!
# Every course with infection tends to the equilibrium

As in `SIRS/InfectionAge/Convergence.lean`: the mean susceptibility has a positive lower bound, the infection reaches everybody's
past, and then `state_tendsto` applies. At the end, convergence of the force of infection.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtection

open SIRS.AgeStructure SIRS.InfectionAge

/-- An equilibrium with infection, in the form that the Lyapunov function needs. -/
theorem IsEquilibrium.level {P : Params} {pE zE FE : ℝ} (hP : P.Valid) (hR : 1 < P.R0) (h : IsEquilibrium P pE zE FE)
    (hF : 0 < FE) : Level P.c P.d P.σ (1 - pE - zE) pE zE FE (1 / P.R0) := by
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hσ := hP.σ_pos
  have hR0 : 0 < P.R0 := one_pos.trans hR
  obtain ⟨h1, h2, h3⟩ := h
  have hS : P.susceptibility pE zE = 1 / P.R0 := by
    have : FE * (P.R0 * P.susceptibility pE zE - 1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hF.ne'
    field_simp
    linarith
  have hz : 0 < zE := by
    have : 0 < P.c * zE := by rw [← h2, hS]; positivity
    exact pos_of_mul_pos_right this hc.le
  have hp : 0 < pE := by
    have : 0 < (P.d + P.σ * FE) * pE := by
      have := mul_pos hc hz
      linarith
    exact pos_of_mul_pos_right this (by positivity)
  have e : P.d * pE = FE * (1 - pE - zE) := by
    unfold Params.susceptibility at h2
    linarith
  have hx : 0 < 1 - pE - zE := by
    have := mul_pos hd hp
    rw [e] at this
    exact pos_of_mul_pos_right this hF.le
  exact ⟨hc, hd, hσ, hP.σ_lt_one, hx, hp, hz, hF, by ring, by rw [← hS]; rfl, e, by rw [← h2, hS]⟩

namespace Regular

variable {P : Params} {A : Start} {p z F J : ℝ → ℝ} {M C κ : ℝ}

theorem dx (R : Regular P A p z F J M) {T : ℝ} (hT : 0 ≤ T) :
    AEDeriv (fun t => 1 - p t - z t) (fun t => P.d * p t - F t * (1 - p t - z t)) 0 T :=
  (((AEDeriv.const 1 0 T).sub (R.dp T hT)).sub (R.dz T hT)).congr' (ae_of_all _ fun t ht => by
    rw [R.J_eq t ht.1.le, Params.susceptibility]; ring)

theorem S_nonneg (R : Regular P A p z F J M) (hP : P.Valid) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.susceptibility (p t) (z t) :=
  add_nonneg (R.x_nonneg t ht) (mul_nonneg hP.σ_pos.le (R.p_nonneg t ht))

theorem J_nonneg (R : Regular P A p z F J M) (hP : P.Valid) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ J t := by
  rw [R.J_eq t ht]; exact mul_nonneg (R.S_nonneg hP ht) (R.F_nonneg t ht)

theorem M_nonneg (R : Regular P A p z F J M) : 0 ≤ M := (R.F_nonneg 0 le_rfl).trans (R.F_le 0 le_rfl)

theorem J_int (R : Regular P A p z F J M) {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable J volume a b :=
  intervalIntegrable_of_bounded R.J_meas hab fun t _ => R.J_bound t

/-- The equation for `F` with the infectivity set to `0` at negative times. -/
theorem F_eq (R : Regular P A p z F J M) (H : P.toAge.Decay C κ) {t : ℝ} (ht : 0 ≤ t) :
    F t = A.F₀ t + ∫ s in 0..t, P.toAge.past (t - s) * J s := by
  have h1 := H.past_integral J ht
  simp only [P.toAge_kernel] at h1
  rw [R.course.F_eq t ht, ← h1]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [R.J_eq s hs.1]

/-- From any positive time on, the mean susceptibility has a positive lower bound. -/
theorem exists_S_lower (R : Regular P A p z F J M) (hP : P.Valid) {τ : ℝ} (hτ : 0 < τ) :
    ∃ s₀ > 0, ∀ t, τ ≤ t → s₀ ≤ P.susceptibility (p t) (z t) := by
  have hc := hP.c_pos
  have hσ := hP.σ_pos
  have hσ1 := hP.σ_lt_one
  have hM := R.M_nonneg
  refine ⟨P.σ * (P.c / (P.c + M) * (1 - Real.exp (-((P.c + M) * τ)))),
    mul_pos hσ (mul_pos (by positivity) (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))))), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have h2 := linear_lower_bound (A := P.c) (B := P.c + M) ((AEDeriv.const 1 0 t).sub (R.dz t ht0)) ht0
    (by positivity) (ae_of_all _ fun s hs => by
      have h3 := R.p_nonneg s hs.1.le
      have h5 := mul_le_mul_of_nonneg_left (R.F_le s hs.1.le) (R.S_nonneg hP hs.1.le)
      have h6 : P.susceptibility (p s) (z s) ≤ 1 - z s := by
        have := mul_le_of_le_one_left h3 hσ1.le
        unfold Params.susceptibility
        linarith
      have h7 := mul_le_mul_of_nonneg_right h6 hM
      rw [R.J_eq s hs.1.le]
      linarith) (by linarith [R.x_nonneg 0 le_rfl, R.p_nonneg 0 le_rfl])
  have h3 : (P.c + M) * τ ≤ (P.c + M) * (t - 0) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : P.c / (P.c + M) * (1 - Real.exp (-((P.c + M) * τ))) ≤ 1 - z t :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.2 (neg_le_neg h3)]) (by positivity)).trans h2
  refine (mul_le_mul_of_nonneg_left h4 hσ.le).trans ?_
  have h5 := mul_le_of_le_one_left (R.x_nonneg t ht0) hσ1.le
  unfold Params.susceptibility
  linarith

/-- The force of infection by those infected after time `0`, for all times. -/
theorem N_props (R : Regular P A p z F J M) (H : P.toAge.Decay C κ) (hP : P.Valid) (hA : A.Valid) :
    UniformContinuous (fun t => ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s) ∧
    (∀ t, 0 ≤ t → ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s = ∫ s in 0..t, P.toAge.past (t - s) * J s) ∧
    (∀ t, 0 ≤ ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s) ∧
    (∀ t, ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s ≤ M) ∧
    ∀ t, 0 ≤ t → F t = A.F₀ t + ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s := by
  have h1 : ∀ t, 0 ≤ t → ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s = ∫ s in 0..t, P.toAge.past (t - s) * J s :=
    fun t ht => (conv_eq H.neg J ht).symm
  have h2 : ∀ t, 0 ≤ t → F t = A.F₀ t + ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s := fun t ht => by
    rw [h1 t ht]; exact R.F_eq H ht
  refine ⟨uniformContinuous_conv H.integrable (R.J_meas.indicator measurableSet_Ioi).aestronglyMeasurable (M := M)
    fun s => ?_, h1, fun t => integral_nonneg fun s => mul_nonneg (H.nonneg _)
      (indicator_nonneg (fun s hs => R.J_nonneg hP (le_of_lt hs)) s), fun t => ?_, h2⟩
  · by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs]; exact R.J_bound s
    · rw [indicator_of_notMem hs, abs_zero]; exact R.M_nonneg
  · rcases le_or_gt 0 t with ht | ht
    · linarith [h2 t ht, hA.F₀_nonneg t ht, R.F_le t ht]
    · refine le_of_eq_of_le (integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)) R.M_nonneg
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · have h3 : (0 : ℝ) < s := hs
        simp [H.neg (t - s) (by linarith)]
      · simp [indicator_of_notMem hs]

/-- Some of those infected after time `0` infect others. -/
theorem exists_pos (R : Regular P A p z F J M) (H : P.toAge.Decay C κ) (hP : P.Valid) (hA : A.Valid) (hI : A.Infected)
    (hR0 : 0 < P.R0) : ∃ τ > 0, 0 < ∫ s, P.toAge.past (τ - s) * (Ioi 0).indicator J s := by
  obtain ⟨-, h1, h0, -, h2⟩ := R.N_props H hP hA
  by_contra! hno
  have hzero : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioc 0 (n : ℝ)), A.F₀ t = 0 := by
    intro n
    set J' := (Ioc 0 (n : ℝ)).indicator J with hJ'
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hJi : IntegrableOn J (Ioc 0 (n : ℝ)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).1 (R.J_int hn)
    have hJ'i : Integrable J' := (integrable_indicator_iff measurableSet_Ioc).2 hJi
    have hJ0 : ∀ s, 0 ≤ (Ioi 0).indicator J s := indicator_nonneg fun s hs => R.J_nonneg hP (le_of_lt hs)
    have hJ'0 : ∀ s, 0 ≤ J' s := indicator_nonneg fun s hs => R.J_nonneg hP hs.1.le
    have hJ'le : ∀ s, J' s ≤ (Ioi 0).indicator J s := fun s => by
      by_cases hs : s ∈ Ioc 0 (n : ℝ)
      · rw [hJ', indicator_of_mem hs, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1)]
      · rw [hJ', indicator_of_notMem hs]; exact hJ0 s
    have h3 : ∀ t, ∫ s, P.toAge.past (t - s) * J' s = 0 := fun t => by
      refine le_antisymm ?_ (integral_nonneg fun s => mul_nonneg (H.nonneg _) (hJ'0 s))
      rcases le_or_gt t 0 with ht | ht
      · refine le_of_eq (integral_eq_zero_of_ae (ae_of_all _ fun s => ?_))
        by_cases hs : s ∈ Ioc 0 (n : ℝ)
        · simp [H.neg (t - s) (by linarith [hs.1])]
        · simp [hJ', indicator_of_notMem hs]
      · refine le_trans (integral_mono ?_ ?_ fun s => mul_le_mul_of_nonneg_left (hJ'le s) (H.nonneg _)) (hno t ht)
        · refine conv_integrable H.integrable hJ'i.aestronglyMeasurable (M := M) (fun s => ?_) t
          by_cases hs : s ∈ Ioc 0 (n : ℝ)
          · rw [hJ', indicator_of_mem hs]; exact R.J_bound s
          · rw [hJ', indicator_of_notMem hs, abs_zero]; exact R.M_nonneg
        · refine conv_integrable H.integrable (R.J_meas.indicator measurableSet_Ioi).aestronglyMeasurable (M := M)
            (fun s => ?_) t
          by_cases hs : s ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hs]; exact R.J_bound s
          · rw [indicator_of_notMem hs, abs_zero]; exact R.M_nonneg
    have h4 := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hJ'i H.integrable (μ := volume) (ν := volume)
    simp only [convolution_def, ContinuousLinearMap.mul_apply'] at h4
    have h5 : ∫ x, ∫ t, J' t * P.toAge.past (x - t) = 0 := by
      simp only [mul_comm (J' _), h3, integral_zero]
    rw [h5, H.integral_eq, P.toAge_R0] at h4
    have h6 : ∫ s, J' s = 0 := (mul_eq_zero.1 h4.symm).resolve_right hR0.ne'
    rw [hJ', integral_indicator measurableSet_Ioc] at h6
    have h7 := (setIntegral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using R.J_nonneg hP hs.1.le) hJi).1 h6
    filter_upwards [h7, ae_restrict_mem measurableSet_Ioc] with t ht1 ht2
    obtain ⟨s₀, hs₀, hS⟩ := R.exists_S_lower hP ht2.1
    have h8 : P.susceptibility (p t) (z t) * F t = 0 := by rw [← R.J_eq t ht2.1.le]; exact ht1
    have h9 : F t = 0 := (mul_eq_zero.1 h8).resolve_left (hs₀.trans_le (hS t le_rfl)).ne'
    linarith [h2 t ht2.1.le, h0 t, hA.F₀_nonneg t ht2.1.le]
  refine hI ?_
  have h3 : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 (n : ℝ) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun ht => (exists_nat_ge t).imp fun n hn => ⟨ht, hn⟩, fun ⟨n, h⟩ => h.1⟩
  rw [h3, ae_restrict_iUnion_iff]
  exact hzero

/-- The state tends to the equilibrium. -/
theorem state (R : Regular P A p z F J M) (hP : P.Valid) (hA : A.Valid) (hI : A.Infected) (hR : 1 < P.R0) {pE zE FE : ℝ}
    (hE : IsEquilibrium P pE zE FE) (hFE : 0 < FE) :
    Tendsto (fun t => (1 - p t - z t, p t)) atTop (𝓝 (1 - pE - zE, pE)) := by
  obtain ⟨C, H⟩ := hP.exists_decay
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hσ := hP.σ_pos
  have hσ1 := hP.σ_lt_one
  have hκ := H.κ_pos
  have hC := H.C_nonneg
  have hM := R.M_nonneg
  have hR0 : 0 < P.R0 := one_pos.trans hR
  obtain ⟨τ, hp, hNp⟩ := R.exists_pos H hP hA hI hR0
  obtain ⟨hN1, hN2, hN3, hN4, hN5⟩ := R.N_props H hP hA
  set N : ℝ → ℝ := fun t => ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s with hN
  obtain ⟨s₀, hs₀, hS⟩ := R.exists_S_lower hP (half_pos hp)
  have hNF : ∀ t, 0 ≤ t → N t ≤ F t := fun t ht => by linarith [hN5 t ht, hA.F₀_nonneg t ht]
  have hJN : ∀ t, τ / 2 ≤ t → s₀ * N t ≤ J t := fun t ht => by
    have ht0 : 0 ≤ t := by linarith
    rw [R.J_eq t ht0]
    exact mul_le_mul (hS t ht) (hNF t ht0) (hN3 t) (R.S_nonneg hP ht0)
  obtain ⟨t₁, ht₁, C₁, C₂, hlog⟩ := spread H.integrable H.neg H.nonneg H.le (by rw [H.integral_eq, P.toAge_R0]; exact hR0) hs₀
    hN1.continuous hN3 hN4 (τ := τ / 2) (p := τ) (fun t ht => by
      have ht0 : 0 ≤ t := by linarith
      have e : N t = ∫ s in 0..t, P.toAge.past (t - s) * J s := hN2 t ht0
      rw [e, ← intervalIntegral.integral_const_mul]
      have i1 : IntervalIntegrable (fun s => P.toAge.past (t - s) * J s) volume 0 (τ / 2) :=
        past_mul_integrable H R.J_meas (by linarith) fun s _ => R.J_bound s
      have i2 : IntervalIntegrable (fun s => P.toAge.past (t - s) * J s) volume (τ / 2) t :=
        past_mul_integrable H R.J_meas ht fun s _ => R.J_bound s
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      have h1 : 0 ≤ ∫ s in 0..τ / 2, P.toAge.past (t - s) * J s :=
        intervalIntegral.integral_nonneg (by linarith) fun s hs => mul_nonneg (H.nonneg _) (R.J_nonneg hP hs.1)
      have h2 : ∫ s in τ / 2..t, s₀ * (P.toAge.past (t - s) * N s) ≤ ∫ s in τ / 2..t, P.toAge.past (t - s) * J s := by
        refine intervalIntegral.integral_mono_on ht ((past_mul_integrable H hN1.continuous.measurable ht fun s _ => by
          rw [abs_of_nonneg (hN3 s)]; exact hN4 s).const_mul s₀) i2 fun s hs => ?_
        have := mul_le_mul_of_nonneg_left (hJN s hs.1) (H.nonneg (t - s))
        linarith
      linarith) (by linarith) hNp
  have ht₁0 : 0 < t₁ := by linarith
  have hM0 : 0 < M := (hlog (t₁ + 1) (by linarith)).1.trans_le (hN4 _)
  -- everybody can be found in all three groups
  have hz : ∀ t, t₁ < t → 0 < z t := fun t ht => by
    refine pos_of_source ((R.dz t (by linarith)).mono ht₁0.le ht.le le_rfl) ht hc
      (hN1.continuous.const_mul s₀).continuousOn (fun s hs => mul_pos hs₀ (hlog s hs.1).1) (fun s hs => ?_)
      (R.z_nonneg _ ht₁0.le)
    linarith [hJN s (by linarith [hs.1])]
  have hpp : ∀ t, t₁ < t → 0 < p t := fun t ht => by
    have h1 : t₁ < (t₁ + t) / 2 := by linarith
    refine pos_of_source (B := P.d + M) ((R.dp t (by linarith)).mono (c := (t₁ + t) / 2) (by linarith) (by linarith) le_rfl)
      (by linarith) (by positivity) (R.z_cont.const_mul P.c).continuousOn
      (fun s hs => mul_pos hc (hz s (h1.trans_le hs.1))) (fun s hs => ?_) (R.p_nonneg _ (by linarith))
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have h2 := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (R.F_nonneg s hs0) hσ1.le).trans (R.F_le s hs0))
      (R.p_nonneg s hs0)
    linarith
  have hxx : ∀ t, t₁ < t → 0 < 1 - p t - z t := fun t ht => by
    have h1 : t₁ < (t₁ + t) / 2 := by linarith
    refine pos_of_source (f := fun t => 1 - p t - z t) (a := (t₁ + t) / 2) (b := t) (B := M) ((R.dx (show 0 ≤ t by linarith)).mono (c := (t₁ + t) / 2) (by linarith) (by linarith) le_rfl)
      (by linarith) hM0 (R.p_cont.const_mul P.d).continuousOn
      (fun s hs => mul_pos hd (hpp s (h1.trans_le hs.1))) (fun s hs => ?_) (R.x_nonneg _ (by linarith))
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have h2 := mul_le_mul_of_nonneg_right (R.F_le s hs0) (R.x_nonneg s hs0)
    linarith
  set a := t₁ + 1 with ha
  have ha0 : 0 < a := by linarith
  have hFpos : ∀ t, a ≤ t → 0 < F t := fun t ht => (hlog t (by linarith)).1.trans_le (hNF t (by linarith))
  refine state_tendsto (ι := Unit) (a := a) (κ := P.c) (C := C / P.c / P.R0) (C₁ := fun _ => -Real.log s₀ + C₁)
    (C₂ := fun _ => C₂) (M := M) (G := fun _ _ u => P.toAge.past u / P.R0) (k := fun _ _ => 1) (v := fun _ => 1)
    (q := fun _ => 1 / P.R0 * FE) (x := fun _ t => 1 - p t - z t) (p := fun _ => p) (z := fun _ => z) (F := fun _ => F)
    (J := fun _ => J) (E := fun _ t => (A.F₀ t + C * M / P.c * Real.exp (-(P.c * (t - a)))) / P.R0)
    (fun _ => hE.level hP hR hFE) (fun _ => rfl) (fun _ => by simp) (fun _ => one_pos) (fun _ => by simp)
    (fun _ _ => H.integrable.div_const _) (fun _ _ u => div_nonneg (H.nonneg u) hR0.le)
    (fun _ _ u hu => by simp only [H.neg u hu, zero_div]) hc (fun _ => le_rfl) (by positivity) (fun _ _ u hu => ?_)
    (fun _ b hb => (R.dx (ha0.le.trans hb)).mono ha0.le hb le_rfl)
    (fun _ b hb => ((R.dp b (ha0.le.trans hb)).mono ha0.le hb le_rfl).congr_deriv fun t => by ring)
    (fun _ b hb => (R.dz b (ha0.le.trans hb)).mono ha0.le hb le_rfl) (fun _ t _ => by ring)
    (fun _ t ht => hxx t (by linarith)) (fun _ t ht => hpp t (by linarith)) (fun _ t ht => (hz t (by linarith)).le)
    (fun _ t ht => ⟨hFpos t ht, R.F_le t (by linarith)⟩) (fun _ => R.J_meas) (fun _ t ht => R.J_eq t (by linarith))
    (fun _ t ht => ?_) (fun _ => ?_) (fun _ t ht => ?_) ()
  · obtain ⟨h1, h2, h3⟩ := H.tail hu
    rw [P.toAge_R0] at h1
    have e : 1 - ∫ v in 0..u, P.toAge.past v / P.R0 = (∫ v in Ioi u, P.toAge.past v) / P.R0 := by
      rw [intervalIntegral.integral_div, ← h1]; field_simp
    rw [e]
    refine ⟨div_nonneg h2 hR0.le, ?_⟩
    calc _ ≤ C / P.c * Real.exp (-(P.c * u)) / P.R0 := div_le_div_of_nonneg_right h3 hR0.le
      _ = _ := by ring
  · obtain ⟨h1, h2⟩ := hlog t (by linarith)
    have h3 := Real.log_le_log (mul_pos hs₀ h1) (hJN t (by linarith))
    rw [Real.log_mul hs₀.ne' h1.ne'] at h3
    linarith
  · refine Integrable.div_const (Integrable.add (hA.F₀_integrable.mono_set (Ioi_subset_Ioi ha0.le)) ?_) _
    have h1 := (integrableOn_exp_mul_Ioi (a := -P.c) (neg_lt_zero.2 hc) a).const_mul (C * M / P.c * Real.exp (P.c * a))
    refine h1.congr (ae_of_all _ fun t => ?_)
    simp only []
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have ht0 : 0 ≤ t := by linarith
    have i1 : IntervalIntegrable (fun s => P.toAge.past (t - s) * J s) volume 0 a :=
      past_mul_integrable H R.J_meas ha0.le fun s _ => R.J_bound s
    have i2 : IntervalIntegrable (fun s => P.toAge.past (t - s) * J s) volume a t :=
      past_mul_integrable H R.J_meas ht fun s _ => R.J_bound s
    have e : 1 / P.R0 * F t - ∫ s in a..t, P.toAge.past (t - s) / P.R0 * J s =
        (A.F₀ t + ∫ s in 0..a, P.toAge.past (t - s) * J s) / P.R0 := by
      have e1 : ∫ s in a..t, P.toAge.past (t - s) / P.R0 * J s = (∫ s in a..t, P.toAge.past (t - s) * J s) / P.R0 := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      rw [e1, R.F_eq H ht0, ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      ring
    have h1 : 0 ≤ ∫ s in 0..a, P.toAge.past (t - s) * J s :=
      intervalIntegral.integral_nonneg ha0.le fun s hs => mul_nonneg (H.nonneg _) (R.J_nonneg hP hs.1)
    have h2 : ∫ s in 0..a, P.toAge.past (t - s) * J s ≤ C * M / P.c * Real.exp (-(P.c * (t - a))) := by
      have h3 : ∫ s in 0..a, P.toAge.past (t - s) * J s ≤
          ∫ s in 0..a, Real.exp (-(P.c * (t - a))) * (C * M * Real.exp (-(P.c * (a - s)))) := by
        refine intervalIntegral.integral_mono_on ha0.le i1 ((by fun_prop : Continuous fun s =>
          Real.exp (-(P.c * (t - a))) * (C * M * Real.exp (-(P.c * (a - s))))).intervalIntegrable _ _) fun s hs => ?_
        have h4 := mul_le_mul (H.le_exp (t - s) (by linarith [hs.2])) ((le_abs_self _).trans (R.J_bound s))
          (R.J_nonneg hP hs.1) (by positivity)
        have e2 : Real.exp (-(P.c * (t - s))) = Real.exp (-(P.c * (t - a))) * Real.exp (-(P.c * (a - s))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e2] at h4
        linarith
      rw [intervalIntegral.integral_const_mul] at h3
      have h5 := mul_le_mul_of_nonneg_left (integral_exp_le' (a := 0) (t := a) hc (mul_nonneg hC hM))
        (Real.exp_pos (-(P.c * (t - a)))).le
      linarith
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [e]
    exact ⟨div_nonneg (add_nonneg (hA.F₀_nonneg t ht0) h1) hR0.le, div_le_div_of_nonneg_right (by linarith) hR0.le⟩

/-- The force of infection tends to its value at the equilibrium. -/
theorem force (R : Regular P A p z F J M) (hP : P.Valid) (hA : A.Valid) {ρ z₁ : ℝ} (hρ : 0 < ρ)
    (hS : Tendsto (fun t => P.susceptibility (p t) (z t)) atTop (𝓝 ρ)) (hz : Tendsto z atTop (𝓝 z₁)) :
    Tendsto F atTop (𝓝 (P.c * z₁ / ρ)) := by
  obtain ⟨C, H⟩ := hP.exists_decay
  obtain ⟨hN1, -, hN3, hN4, hN5⟩ := R.N_props H hP hA
  set N : ℝ → ℝ := fun t => ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator J s with hN
  have h1 : Tendsto (fun t => ρ * N t - P.c * z₁) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv (f := z) R.dz hz ?_ ?_
    · exact ((Real.uniformContinuous_const_mul (x := ρ)).comp hN1).sub uniformContinuous_const
    · have h2 : Tendsto (fun t => (P.susceptibility (p t) (z t) - ρ) * N t) atTop (𝓝 0) := by
        have h3 : Tendsto (fun t => P.susceptibility (p t) (z t) - ρ) atTop (𝓝 0) := by simpa using hS.sub_const ρ
        refine h3.zero_mul_isBoundedUnder_le ⟨M, ?_⟩
        refine eventually_map.2 (Eventually.of_forall fun t => ?_)
        simp only [Function.comp, Real.norm_eq_abs]
        rw [abs_of_nonneg (hN3 t)]; exact hN4 t
      have h4 : Tendsto (fun t => P.susceptibility (p t) (z t) * A.F₀ t) atTop (𝓝 0) := by simpa using hS.mul hA.F₀_tendsto
      have h5 : Tendsto (fun t => P.c * (z t - z₁)) atTop (𝓝 0) := by
        simpa using (hz.sub_const z₁).const_mul P.c
      have h6 := (h2.add h4).sub h5
      rw [add_zero, sub_zero] at h6
      refine h6.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [R.J_eq t ht, hN5 t ht]
      ring
  have h2 : Tendsto (fun t => A.F₀ t + ((ρ * N t - P.c * z₁) + P.c * z₁) / ρ) atTop
      (𝓝 (0 + (0 + P.c * z₁) / ρ)) := hA.F₀_tendsto.add ((h1.add_const _).div_const ρ)
  rw [zero_add, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hN5 t ht]
  field_simp
  ring

end Regular

end SIRS.PartialProtection
