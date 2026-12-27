module

public import SIRS.InfectionAge.Existence
public import SIRS.InfectionAge.Spread

@[expose] public section

/-!
# Every course with infection tends to the equilibrium

Section 5 of `verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md`: the susceptible fraction has a positive lower bound, the infection
reaches everybody's past, and then `state_tendsto` applies. At the end, convergence of the force of infection.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

open SIRS.AgeStructure

/-- If `f' = φ - B * f` with a positive continuous lower bound for `φ`, and `f a ≥ 0`, then `f b > 0`. -/
theorem pos_of_source {f f' ψ : ℝ → ℝ} {a b B : ℝ} (H : AEDeriv f f' a b) (hab : a < b) (hB : 0 < B)
    (hψ : ContinuousOn ψ (Icc a b)) (hψ0 : ∀ t ∈ Icc a b, 0 < ψ t) (h : ∀ t ∈ Ioo a b, ψ t - B * f t ≤ f' t)
    (ha : 0 ≤ f a) : 0 < f b := by
  obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hψ
  have h1 := linear_lower_bound (A := ψ q) H hab.le hB (ae_of_all _ fun t ht => by
    have h2 : ψ q ≤ ψ t := hmin ⟨ht.1.le, ht.2.le⟩
    linarith [h t ht]) ha
  refine lt_of_lt_of_le (mul_pos (div_pos (hψ0 q hq) hB) (sub_pos.2 (Real.exp_lt_one_iff.2 ?_))) h1
  have := mul_pos hB (sub_pos.2 hab)
  linarith

/-- If `f` converges, `w` is uniformly continuous and `f' - w` tends to `0`, then `w` tends to `0`. -/
theorem tendsto_zero_of_deriv {f f' w : ℝ → ℝ} {ℓ : ℝ} (H : ∀ T, 0 ≤ T → AEDeriv f f' 0 T)
    (hf : Tendsto f atTop (𝓝 ℓ)) (hw : UniformContinuous w) (hd : Tendsto (fun t => f' t - w t) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ', hδ', hw1⟩ := Metric.uniformContinuous_iff.1 hw (ε / 4) hε4
  set δ := δ' / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hd (ε / 4) hε4
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.1 hf (ε / 4 * δ / 2) (by positivity)
  refine ⟨max 0 (max T₁ T₂), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht1 : T₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht2 : T₂ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have hD := (H (t + δ) (by linarith)).mono ht0 (show t ≤ t + δ by linarith) le_rfl
  have h1 := abs_sub_le_of_deriv (L := ε / 4 + ε / 4) (hD.sub (AEDeriv.id_mul (w t) t (t + δ))) (by linarith)
    fun s hs => by
      have h2 := hT₁ s (ht1.trans hs.1.le)
      have h3 := hw1 (a := s) (b := t) (by rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]; linarith [hs.2])
      rw [Real.dist_eq, sub_zero] at h2
      rw [Real.dist_eq] at h3
      calc |f' s - w t| = |(f' s - w s) + (w s - w t)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2.le h3.le)
  have h4 := hT₂ t ht2
  have h5 := hT₂ (t + δ) (by linarith)
  rw [Real.dist_eq] at h4 h5 ⊢
  rw [sub_zero]
  have h6 : |w t| * δ ≤ 3 / 4 * ε * δ := by
    have e : w t * δ = (f (t + δ) - ℓ) - (f t - ℓ) - (f (t + δ) - w t * (t + δ) - (f t - w t * t)) := by ring
    rw [← abs_of_pos hδ0, ← abs_mul, abs_of_pos hδ0, e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) h1).trans ?_)
    linarith
  have h7 := le_of_mul_le_mul_right h6 hδ0
  linarith

namespace Regular

variable {P : Params} {A : Start} {y z F J : ℝ → ℝ} {M C κ : ℝ}

theorem dS (R : Regular P A y z F J M) {T : ℝ} (hT : 0 ≤ T) :
    AEDeriv (fun t => 1 - y t - z t) (fun t => P.m * (1 - (1 - y t - z t)) + P.d * z t - (1 - y t - z t) * F t)
      0 T :=
  (((AEDeriv.const 1 0 T).sub (R.dy T hT)).sub (R.dz T hT)).congr' (ae_of_all _ fun t ht => by
    rw [R.J_eq t ht.1.le]; ring)

theorem dz' (R : Regular P A y z F J M) {T : ℝ} (hT : 0 ≤ T) :
    AEDeriv z (fun t => P.c * (1 - (1 - y t - z t)) - (P.c + P.d + P.m) * z t) 0 T :=
  (R.dz T hT).congr_deriv fun t => by ring

theorem J_nonneg (R : Regular P A y z F J M) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ J t := by
  rw [R.J_eq t ht]; exact mul_nonneg (R.S_nonneg t ht) (R.F_nonneg t ht)

theorem M_nonneg (R : Regular P A y z F J M) : 0 ≤ M := (R.F_nonneg 0 le_rfl).trans (R.F_le 0 le_rfl)

theorem J_int (R : Regular P A y z F J M) {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable J volume a b :=
  intervalIntegrable_of_bounded R.J_meas hab fun t _ => R.J_bound t

/-- The equation for `F` with the infectivity set to `0` at negative times. -/
theorem F_eq (R : Regular P A y z F J M) (H : P.Decay C κ) {t : ℝ} (ht : 0 ≤ t) :
    F t = A.F₀ t + ∫ s in 0..t, P.past (t - s) * J s := by
  rw [R.course.F_eq t ht, H.past_integral _ ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [R.J_eq s hs.1]

/-- From any positive time on, the susceptible fraction has a positive lower bound. -/
theorem exists_S_lower (R : Regular P A y z F J M) (hP : P.Valid) {τ : ℝ} (hτ : 0 < τ) :
    ∃ s₀ > 0, ∀ t, τ ≤ t → s₀ ≤ 1 - y t - z t := by
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hm := hP.m_nonneg
  have hM := R.M_nonneg
  set B := P.c / (P.c + M) * (1 - Real.exp (-((P.c + M) * (τ / 2)))) with hB
  have hexp : ∀ {x : ℝ}, 0 < x → 0 < 1 - Real.exp (-x) := fun hx => sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hB0 : 0 < B := mul_pos (by positivity) (hexp (by positivity))
  have h1 : ∀ t, τ / 2 ≤ t → B ≤ 1 - y t := fun t ht => by
    have ht0 : 0 ≤ t := by linarith
    have h2 := linear_lower_bound (A := P.c) (B := P.c + M) ((AEDeriv.const 1 0 t).sub (R.dy t ht0)) ht0
      (by positivity) (ae_of_all _ fun s hs => by
        have h3 := R.y_nonneg s hs.1.le
        have h4 := R.z_nonneg s hs.1.le
        have h5 := mul_le_mul_of_nonneg_left (R.F_le s hs.1.le) (R.S_nonneg s hs.1.le)
        have h6 := mul_nonneg hM h4
        have h7 := mul_nonneg hm h3
        rw [R.J_eq s hs.1.le]
        linarith) (by linarith [R.S_nonneg 0 le_rfl, R.z_nonneg 0 le_rfl])
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
    have h3 : (P.c + M) * (τ / 2) ≤ (P.c + M) * (t - 0) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [Real.exp_le_exp.2 (neg_le_neg h3)]
  refine ⟨P.d * B / (P.d + M) * (1 - Real.exp (-((P.d + M) * (τ / 2)))),
    mul_pos (by positivity) (hexp (by positivity)), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have h2 := linear_lower_bound (A := P.d * B) (B := P.d + M)
    ((R.dS ht0).mono (show 0 ≤ τ / 2 by positivity) (show τ / 2 ≤ t by linarith) le_rfl) (by linarith) (by positivity)
    (ae_of_all _ fun s hs => by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have h3 := R.S_nonneg s hs0
      have h4 := mul_le_mul_of_nonneg_left (R.F_le s hs0) h3
      have h5 := mul_le_mul_of_nonneg_left (h1 s hs.1.le) hd.le
      have h6 := mul_nonneg hm (add_nonneg (R.y_nonneg s hs0) (R.z_nonneg s hs0))
      linarith) (R.S_nonneg _ (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
  have h3 : (P.d + M) * (τ / 2) ≤ (P.d + M) * (t - τ / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [Real.exp_le_exp.2 (neg_le_neg h3)]

/-- The force of infection by those infected after time `0`, for all times. -/
theorem N_props (R : Regular P A y z F J M) (H : P.Decay C κ) (hA : A.Valid) :
    UniformContinuous (fun t => ∫ s, P.past (t - s) * (Ioi 0).indicator J s) ∧
    (∀ t, 0 ≤ t → ∫ s, P.past (t - s) * (Ioi 0).indicator J s = ∫ s in 0..t, P.past (t - s) * J s) ∧
    (∀ t, 0 ≤ ∫ s, P.past (t - s) * (Ioi 0).indicator J s) ∧
    (∀ t, ∫ s, P.past (t - s) * (Ioi 0).indicator J s ≤ M) ∧
    ∀ t, 0 ≤ t → F t = A.F₀ t + ∫ s, P.past (t - s) * (Ioi 0).indicator J s := by
  have h1 : ∀ t, 0 ≤ t → ∫ s, P.past (t - s) * (Ioi 0).indicator J s = ∫ s in 0..t, P.past (t - s) * J s :=
    fun t ht => (conv_eq H.neg J ht).symm
  have h2 : ∀ t, 0 ≤ t → F t = A.F₀ t + ∫ s, P.past (t - s) * (Ioi 0).indicator J s := fun t ht => by
    rw [h1 t ht]; exact R.F_eq H ht
  refine ⟨uniformContinuous_conv H.integrable (R.J_meas.indicator measurableSet_Ioi).aestronglyMeasurable (M := M)
    fun s => ?_, h1, fun t => integral_nonneg fun s => mul_nonneg (H.nonneg _)
      (indicator_nonneg (fun s hs => R.J_nonneg (le_of_lt hs)) s), fun t => ?_, h2⟩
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
theorem exists_pos (R : Regular P A y z F J M) (H : P.Decay C κ) (hP : P.Valid) (hA : A.Valid) (hI : A.Infected)
    (hR0 : 0 < P.R0) : ∃ p > 0, 0 < ∫ s, P.past (p - s) * (Ioi 0).indicator J s := by
  obtain ⟨-, h1, h0, -, h2⟩ := R.N_props H hA
  by_contra! hno
  have hzero : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioc 0 (n : ℝ)), A.F₀ t = 0 := by
    intro n
    set J' := (Ioc 0 (n : ℝ)).indicator J with hJ'
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hJi : IntegrableOn J (Ioc 0 (n : ℝ)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).1 (R.J_int hn)
    have hJ'i : Integrable J' := (integrable_indicator_iff measurableSet_Ioc).2 hJi
    have hJ0 : ∀ s, 0 ≤ (Ioi 0).indicator J s := indicator_nonneg fun s hs => R.J_nonneg (le_of_lt hs)
    have hJ'0 : ∀ s, 0 ≤ J' s := indicator_nonneg fun s hs => R.J_nonneg hs.1.le
    have hJ'le : ∀ s, J' s ≤ (Ioi 0).indicator J s := fun s => by
      by_cases hs : s ∈ Ioc 0 (n : ℝ)
      · rw [hJ', indicator_of_mem hs, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1)]
      · rw [hJ', indicator_of_notMem hs]; exact hJ0 s
    have h3 : ∀ t, ∫ s, P.past (t - s) * J' s = 0 := fun t => by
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
    have h5 : ∫ x, ∫ t, J' t * P.past (x - t) = 0 := by
      simp only [mul_comm (J' _), h3, integral_zero]
    rw [h5, H.integral_eq] at h4
    have h6 : ∫ s, J' s = 0 := (mul_eq_zero.1 h4.symm).resolve_right hR0.ne'
    rw [hJ', integral_indicator measurableSet_Ioc] at h6
    have h7 := (setIntegral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using R.J_nonneg hs.1.le) hJi).1 h6
    filter_upwards [h7, ae_restrict_mem measurableSet_Ioc] with t ht1 ht2
    obtain ⟨s₀, hs₀, hS⟩ := R.exists_S_lower hP ht2.1
    have h8 : (1 - y t - z t) * F t = 0 := by rw [← R.J_eq t ht2.1.le]; exact ht1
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
theorem state (R : Regular P A y z F J M) (hP : P.Valid) (hA : A.Valid) (hI : A.Infected) (hR : 1 < P.R0) :
    Tendsto (fun t => (1 - y t - z t, z t)) atTop
      (𝓝 (1 / P.R0, P.c * (1 - 1 / P.R0) / (P.c + P.d + P.m))) := by
  obtain ⟨C, κ, H⟩ := hP.exists_decay
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hm := hP.m_nonneg
  have hκ := H.κ_pos
  have hC := H.C_nonneg
  have hM := R.M_nonneg
  have hR0 : 0 < P.R0 := one_pos.trans hR
  obtain ⟨p, hp, hNp⟩ := R.exists_pos H hP hA hI hR0
  obtain ⟨hN1, hN2, hN3, hN4, hN5⟩ := R.N_props H hA
  set N : ℝ → ℝ := fun t => ∫ s, P.past (t - s) * (Ioi 0).indicator J s with hN
  obtain ⟨s₀, hs₀, hS⟩ := R.exists_S_lower hP (half_pos hp)
  have hNF : ∀ t, 0 ≤ t → N t ≤ F t := fun t ht => by linarith [hN5 t ht, hA.F₀_nonneg t ht]
  have hJN : ∀ t, p / 2 ≤ t → s₀ * N t ≤ J t := fun t ht => by
    have ht0 : 0 ≤ t := by linarith
    rw [R.J_eq t ht0]
    exact mul_le_mul (hS t ht) (hNF t ht0) (hN3 t) (R.S_nonneg t ht0)
  obtain ⟨t₁, ht₁, C₁, C₂, hlog⟩ := spread H.integrable H.neg H.nonneg H.le (by rw [H.integral_eq]; exact hR0) hs₀
    hN1.continuous hN3 hN4 (τ := p / 2) (p := p) (fun t ht => by
      have ht0 : 0 ≤ t := by linarith
      have e : N t = ∫ s in 0..t, P.past (t - s) * J s := hN2 t ht0
      rw [e, ← intervalIntegral.integral_const_mul]
      have i1 : IntervalIntegrable (fun s => P.past (t - s) * J s) volume 0 (p / 2) :=
        past_mul_integrable H R.J_meas (by linarith) fun s _ => R.J_bound s
      have i2 : IntervalIntegrable (fun s => P.past (t - s) * J s) volume (p / 2) t :=
        past_mul_integrable H R.J_meas ht fun s _ => R.J_bound s
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      have h1 : 0 ≤ ∫ s in 0..p / 2, P.past (t - s) * J s :=
        intervalIntegral.integral_nonneg (by linarith) fun s hs => mul_nonneg (H.nonneg _) (R.J_nonneg hs.1)
      have h2 : ∫ s in p / 2..t, s₀ * (P.past (t - s) * N s) ≤ ∫ s in p / 2..t, P.past (t - s) * J s := by
        refine intervalIntegral.integral_mono_on ht ((past_mul_integrable H hN1.continuous.measurable ht fun s _ => by
          rw [abs_of_nonneg (hN3 s)]; exact hN4 s).const_mul s₀) i2 fun s hs => ?_
        have := mul_le_mul_of_nonneg_left (hJN s hs.1) (H.nonneg (t - s))
        linarith
      linarith) (by linarith) hNp
  have ht₁0 : 0 < t₁ := by linarith
  have hα0 : 0 < P.c + P.m := by positivity
  have hβ0 : 0 < P.d + P.m := by positivity
  -- everybody can be found in both stages
  have hy : ∀ t, t₁ < t → 0 < y t := fun t ht => by
    refine pos_of_source ((R.dy t (by linarith)).mono ht₁0.le ht.le le_rfl) ht hα0
      (hN1.continuous.const_mul s₀).continuousOn (fun s hs => mul_pos hs₀ (hlog s hs.1).1) (fun s hs => ?_)
      (R.y_nonneg _ ht₁0.le)
    linarith [hJN s (by linarith [hs.1])]
  have hz : ∀ t, t₁ < t → 0 < z t := fun t ht => by
    have h1 : t₁ < (t₁ + t) / 2 := by linarith
    refine pos_of_source ((R.dz t (by linarith)).mono (c := (t₁ + t) / 2) (by linarith) (by linarith) le_rfl)
      (by linarith) hβ0 (R.y_cont.const_mul P.c).continuousOn (fun s hs => mul_pos hc (hy s (h1.trans_le hs.1)))
      (fun s _ => le_rfl) (R.z_nonneg _ (by linarith))
  set a := t₁ + 1 with ha
  have ha0 : 0 < a := by linarith
  have hS1 : ∀ t, a ≤ t → 0 < 1 - y t - z t := fun t ht => hs₀.trans_le (hS t (by linarith))
  have hFpos : ∀ t, a ≤ t → 0 < F t := fun t ht => (hlog t (by linarith)).1.trans_le (hNF t (by linarith))
  refine state_tendsto (a := a) (κ := κ) (C := C / κ / P.R0) (C₁ := -Real.log s₀ + C₁) (C₂ := C₂) (M := M)
    (g := fun u => P.past u / P.R0) (F := F) (J := J)
    (E := fun t => (A.F₀ t + C * M / κ * Real.exp (-(κ * (t - a)))) / P.R0) hc hd hm (by positivity)
    ((div_lt_one hR0).2 hR) (H.integrable.div_const _) (fun u => div_nonneg (H.nonneg u) hR0.le)
    (fun u hu => by simp only [H.neg u hu, zero_div]) hκ (by positivity) (fun u hu => ?_)
    (fun b hb => (R.dS (ha0.le.trans hb)).mono ha0.le hb le_rfl)
    (fun b hb => (R.dz' (ha0.le.trans hb)).mono ha0.le hb le_rfl)
    (fun t ht => ⟨hS1 t ht, by linarith [R.y_nonneg t (by linarith), R.z_nonneg t (by linarith)]⟩)
    (fun t ht => ⟨hz t (by linarith), by linarith [R.y_nonneg t (by linarith), hS1 t ht]⟩)
    (fun t ht => ⟨hFpos t ht, R.F_le t (by linarith)⟩) R.J_meas (fun t ht => R.J_eq t (by linarith)) (fun t ht => ?_)
    ?_ (fun t ht => ?_)
  · obtain ⟨h1, h2, h3⟩ := H.tail hu
    have e : 1 - ∫ v in 0..u, P.past v / P.R0 = (∫ v in Ioi u, P.past v) / P.R0 := by
      rw [intervalIntegral.integral_div, ← h1]; field_simp
    rw [e]
    refine ⟨div_nonneg h2 hR0.le, ?_⟩
    calc _ ≤ C / κ * Real.exp (-(κ * u)) / P.R0 := div_le_div_of_nonneg_right h3 hR0.le
      _ = _ := by ring
  · obtain ⟨h1, h2⟩ := hlog t (by linarith)
    have h3 := Real.log_le_log (mul_pos hs₀ h1) (hJN t (by linarith))
    rw [Real.log_mul hs₀.ne' h1.ne'] at h3
    linarith
  · refine Integrable.div_const (Integrable.add (hA.F₀_integrable.mono_set (Ioi_subset_Ioi ha0.le)) ?_) _
    have h1 := (integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 hκ) a).const_mul (C * M / κ * Real.exp (κ * a))
    refine h1.congr (ae_of_all _ fun t => ?_)
    simp only []
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have ht0 : 0 ≤ t := by linarith
    have i1 : IntervalIntegrable (fun s => P.past (t - s) * J s) volume 0 a :=
      past_mul_integrable H R.J_meas ha0.le fun s _ => R.J_bound s
    have i2 : IntervalIntegrable (fun s => P.past (t - s) * J s) volume a t :=
      past_mul_integrable H R.J_meas ht fun s _ => R.J_bound s
    have e : 1 / P.R0 * F t - ∫ s in a..t, P.past (t - s) / P.R0 * J s =
        (A.F₀ t + ∫ s in 0..a, P.past (t - s) * J s) / P.R0 := by
      have e1 : ∫ s in a..t, P.past (t - s) / P.R0 * J s = (∫ s in a..t, P.past (t - s) * J s) / P.R0 := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      rw [e1, R.F_eq H ht0, ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      ring
    have h1 : 0 ≤ ∫ s in 0..a, P.past (t - s) * J s :=
      intervalIntegral.integral_nonneg ha0.le fun s hs => mul_nonneg (H.nonneg _) (R.J_nonneg hs.1)
    have h2 : ∫ s in 0..a, P.past (t - s) * J s ≤ C * M / κ * Real.exp (-(κ * (t - a))) := by
      have h3 : ∫ s in 0..a, P.past (t - s) * J s ≤
          ∫ s in 0..a, Real.exp (-(κ * (t - a))) * (C * M * Real.exp (-(κ * (a - s)))) := by
        refine intervalIntegral.integral_mono_on ha0.le i1 ((by fun_prop : Continuous fun s =>
          Real.exp (-(κ * (t - a))) * (C * M * Real.exp (-(κ * (a - s))))).intervalIntegrable _ _) fun s hs => ?_
        have h4 := mul_le_mul (H.le_exp (t - s) (by linarith [hs.2])) ((le_abs_self _).trans (R.J_bound s))
          (R.J_nonneg hs.1) (by positivity)
        have e2 : Real.exp (-(κ * (t - s))) = Real.exp (-(κ * (t - a))) * Real.exp (-(κ * (a - s))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e2] at h4
        linarith
      rw [intervalIntegral.integral_const_mul] at h3
      have h5 := mul_le_mul_of_nonneg_left (integral_exp_le' (a := 0) (t := a) hκ (mul_nonneg hC hM))
        (Real.exp_pos (-(κ * (t - a)))).le
      linarith
    rw [e]
    exact ⟨div_nonneg (add_nonneg (hA.F₀_nonneg t ht0) h1) hR0.le, div_le_div_of_nonneg_right (by linarith) hR0.le⟩

/-- The force of infection tends to its value at the equilibrium. -/
theorem force (R : Regular P A y z F J M) (hP : P.Valid) (hA : A.Valid) {ρ y₁ : ℝ} (hρ : 0 < ρ)
    (hS : Tendsto (fun t => 1 - y t - z t) atTop (𝓝 ρ)) (hy : Tendsto y atTop (𝓝 y₁)) :
    Tendsto F atTop (𝓝 ((P.c + P.m) * y₁ / ρ)) := by
  obtain ⟨C, κ, H⟩ := hP.exists_decay
  obtain ⟨hN1, -, hN3, hN4, hN5⟩ := R.N_props H hA
  set N : ℝ → ℝ := fun t => ∫ s, P.past (t - s) * (Ioi 0).indicator J s with hN
  have h1 : Tendsto (fun t => ρ * N t - (P.c + P.m) * y₁) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv (f := y) R.dy hy ?_ ?_
    · exact ((Real.uniformContinuous_const_mul (x := ρ)).comp hN1).sub uniformContinuous_const
    · have h2 : Tendsto (fun t => (1 - y t - z t - ρ) * N t) atTop (𝓝 0) := by
        have h3 : Tendsto (fun t => 1 - y t - z t - ρ) atTop (𝓝 0) := by simpa using hS.sub_const ρ
        refine h3.zero_mul_isBoundedUnder_le ⟨M, ?_⟩
        refine eventually_map.2 (Eventually.of_forall fun t => ?_)
        simp only [Function.comp, Real.norm_eq_abs]
        rw [abs_of_nonneg (hN3 t)]; exact hN4 t
      have h4 : Tendsto (fun t => (1 - y t - z t) * A.F₀ t) atTop (𝓝 0) := by simpa using hS.mul hA.F₀_tendsto
      have h5 : Tendsto (fun t => (P.c + P.m) * (y t - y₁)) atTop (𝓝 0) := by
        simpa using (hy.sub_const y₁).const_mul (P.c + P.m)
      have h6 := (h2.add h4).sub h5
      rw [add_zero, sub_zero] at h6
      refine h6.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [R.J_eq t ht, hN5 t ht]
      ring
  have h2 : Tendsto (fun t => A.F₀ t + ((ρ * N t - (P.c + P.m) * y₁) + (P.c + P.m) * y₁) / ρ) atTop
      (𝓝 (0 + (0 + (P.c + P.m) * y₁) / ρ)) := hA.F₀_tendsto.add ((h1.add_const _).div_const ρ)
  rw [zero_add, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hN5 t ht]
  field_simp
  ring

end Regular

end SIRS.InfectionAge
