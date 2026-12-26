module

public import SIRS.AgeStructure.ExistenceMain
public import SIRS.AgeStructure.LevelsMain
public import SIRS.AgeStructure.LevelStartsStatement

@[expose] public section

/-!
# SIRS with age structure: solutions that settle at each of two stable levels

`level_starts` proves `LevelStartsTheorem`. The step from time `0` to a time `t₀ > 0` is `near_of_start`: along
each cohort the shares change at a bounded rate, so two solutions with close starts are still close shortly after.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

variable {P : Params}

/-- Two solutions whose starts differ by at most `ε` differ by at most `ε' > ε` at some time `t₀ > 0`. -/
theorem near_of_start (hV : P.Valid) {S I R S' I' R' : ℝ → ℝ → ℝ} {S₀ I₀ R₀ S₀' I₀' R₀' : ℝ → ℝ}
    (E : P.IsSolutionAE S I R) (h : P.StartsAt S I R S₀ I₀ R₀)
    (E' : P.IsSolutionAE S' I' R') (h' : P.StartsAt S' I' R' S₀' I₀' R₀')
    {ε ε' : ℝ} (hε : 0 ≤ ε) (hεε : ε < ε') (hn : P.NearStart ε S₀ I₀ R₀ S₀' I₀' R₀') :
    ∃ t > 0, P.Near ε' (S t) (I t) (R t) (S' t) (I' t) (R' t) := by
  obtain ⟨C, hS⟩ := exists_rates hV
  obtain ⟨q, u, H, -, hq0, hu, hs⟩ := exists_mild_startsAt hV hS E
  obtain ⟨q', u', H', -, hq0', hu', hs'⟩ := exists_mild_startsAt hV hS E'
  have hB := hS.bound_nonneg
  set K := C * P.ω + C
  -- the shares at time `0`
  have hq : ∀ x, ‖q x - q' x‖ ≤ ε := by
    intro x
    by_cases hx : x ∈ Ico 0 P.ω
    · obtain ⟨b1, b2, b3⟩ := startsAt_unique h hs hx
      obtain ⟨c1, c2, c3⟩ := startsAt_unique h' hs' hx
      obtain ⟨n1, n2, n3⟩ := hn x hx
      have hp := pop_pos hV hx.2
      have key : ∀ y z : ℝ, |P.pop x * y - P.pop x * z| ≤ ε * P.pop x → |y - z| ≤ ε := fun y z hyz => by
        rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm] at hyz
        exact le_of_mul_le_mul_right hyz hp
      exact shares_norm_le (key _ _ (by rw [b1, c1] at n1; exact n1)) (key _ _ (by rw [b2, c2] at n2; exact n2))
        (key _ _ (by rw [b3, c3] at n3; exact n3))
    · rw [hq0 x hx, hq0' x hx, sub_self, norm_zero]; exact hε
  have hK : 0 < 2 * K + 1 := by linarith
  refine ⟨(ε' - ε) / (2 * K + 1), div_pos (by linarith) hK, fun a ha => ?_⟩
  set t := (ε' - ε) / (2 * K + 1) with ht
  have ht0 : 0 < t := div_pos (by linarith) hK
  have hKt : 2 * K * t ≤ ε' - ε := by
    have : t * (2 * K + 1) = ε' - ε := div_mul_cancel₀ _ hK.ne'
    linarith
  have hd : ‖u t a - u' t a‖ ≤ ε' := by
    have h1 := H.lip_abs hS le_rfl ht0.le (a - t)
    have h2 := H'.lip_abs hS le_rfl ht0.le (a - t)
    rw [sub_zero, sub_add_cancel, abs_of_pos ht0, H.start] at h1
    rw [sub_zero, sub_add_cancel, abs_of_pos ht0, H'.start] at h2
    have h3 : u t a - u' t a = (u t a - q (a - t)) + (q (a - t) - q' (a - t)) - (u' t a - q' (a - t)) := by abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    have h4 := norm_add_le (u t a - q (a - t)) (q (a - t) - q' (a - t))
    linarith [hq (a - t)]
  have hp := pop_nonneg hV a
  have key : ∀ y z : ℝ, |y - z| ≤ ε' → |P.pop a * y - P.pop a * z| ≤ ε' * P.pop a := fun y z hyz => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hp, mul_comm]
    exact mul_le_mul_of_nonneg_right hyz hp
  obtain ⟨a1, a2, a3⟩ := hu t ht0 a ha
  obtain ⟨b1, b2, b3⟩ := hu' t ht0 a ha
  rw [a1, a2, a3, b1, b2, b3]
  exact ⟨key _ _ ((abs_fst_le _).trans hd), key _ _ ((abs_snd_le _).trans hd), key _ _ ((abs_trd_le _).trans hd)⟩

/-- A state at time `0` near an equilibrium that attracts what is near it. -/
theorem attractsStarts (hV : P.Valid) {S' I' R' : ℝ → ℝ} (E' : P.IsEndemicAE S' I' R') {ε ε' : ℝ} (hε : 0 ≤ ε)
    (hεε : ε < ε') (hA : P.AttractsNear ε' S' I' R') : P.AttractsStarts ε S' I' R' := by
  intro S₀ I₀ R₀ h hn
  obtain ⟨S, I, R, E, hs, huniq⟩ := existence P hV S₀ I₀ R₀ h
  have e := (Params.isEquilibriumAE_iff P S' I' R').1 E'.1
  obtain ⟨c1, c2, c3⟩ := e.continuous (max 1 P.ω) (lt_max_of_lt_left one_pos) (le_max_right _ _)
  have hs' : P.StartsAt (fun _ => S') (fun _ => I') (fun _ => R') S' I' R' := by
    intro a ha
    have h1 : Tendsto (fun t => a + t) (𝓝[>] 0) (𝓝[Icc 0 P.ω] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const_add a).tendsto' 0 a (add_zero a)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 ha.2))] with t h2 h3
        have h2 : 0 < t := h2
        have h3 : t < P.ω - a := h3
        exact ⟨by linarith [ha.1], by linarith⟩
    have ha' := Ico_subset_Icc_self ha
    exact ⟨(c1 a ha').tendsto.comp h1, (c2 a ha').tendsto.comp h1, (c3 a ha').tendsto.comp h1⟩
  exact ⟨S, I, R, E, hs, huniq, hA S I R E (near_of_start hV E hs e hs' hε hεε hn)⟩

/-- Near an equilibrium with infection there are other states: move a part of the people to the susceptible. -/
theorem hasOtherStart (hV : P.Valid) {S' I' R' : ℝ → ℝ} (E' : P.IsEndemicAE S' I' R') {ε : ℝ} (hε : 0 < ε) :
    P.HasOtherStart ε S' I' R' := by
  obtain ⟨e, x, hx, hIx⟩ := E'
  have e := (Params.isEquilibriumAE_iff P S' I' R').1 e
  have hm := e.measurable 1 one_pos
  have hn := e.nonneg 1 one_pos
  have ht := e.total 1 one_pos
  have hpm : AEMeasurable P.pop (volume.restrict (Ioo 0 P.ω)) :=
    ((pop_continuousOn hV).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  obtain ⟨θ, h0, h1, h2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧ θ ≤ 1 :=
    ⟨min ε 1, lt_min hε one_pos, min_le_left _ _, min_le_right _ _⟩
  refine ⟨fun a => (1 - θ) * S' a + θ * P.pop a, fun a => (1 - θ) * I' a, fun a => (1 - θ) * R' a,
    ⟨⟨(hm.1.const_mul _).add (hpm.const_mul _), hm.2.1.const_mul _, hm.2.2.const_mul _⟩, fun a ha => ?_,
      fun a ha => ?_⟩, fun a ha => ?_, ?_⟩
  · obtain ⟨n1, n2, n3⟩ := hn a (Ico_subset_Icc_self ha)
    have h3 : 0 ≤ 1 - θ := by linarith
    exact ⟨add_nonneg (mul_nonneg h3 n1) (mul_nonneg h0.le (pop_nonneg hV a)), mul_nonneg h3 n2, mul_nonneg h3 n3⟩
  · have := ht a (Ico_subset_Icc_self ha)
    linear_combination (1 - θ) * this
  · obtain ⟨n1, n2, n3⟩ := hn a (Ico_subset_Icc_self ha)
    have h3 := ht a (Ico_subset_Icc_self ha)
    have key : ∀ y : ℝ, 0 ≤ y → y ≤ P.pop a → θ * y ≤ ε * P.pop a := fun y hy hy' =>
      mul_le_mul h1 hy' hy hε.le
    have k1 := key (P.pop a - S' a) (by linarith) (by linarith)
    have k2 := key _ n2 (by linarith)
    have k3 := key _ n3 (by linarith)
    have p1 := mul_nonneg h0.le (show 0 ≤ P.pop a - S' a by linarith)
    have p2 := mul_nonneg h0.le n2
    have p3 := mul_nonneg h0.le n3
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  · have hc := (e.continuous (max 1 P.ω) (lt_max_of_lt_left one_pos) (le_max_right _ _)).2.1
    have hpos : 0 < ∫ a in 0..P.ω, I' a := intervalIntegral.integral_pos hV.ω_pos hc
      (fun a ha => (hn a (Ioc_subset_Icc_self ha)).2.1) ⟨x, Ioo_subset_Icc_self hx, hIx⟩
    rw [intervalIntegral.integral_const_mul]
    have := mul_pos h0 hpos
    intro h3
    linarith

/-- **Solutions at both levels.** -/
theorem level_starts : LevelStartsTheorem := by
  intro B hB
  obtain ⟨hV, -, -, S₁, I₁, R₁, S₂, I₂, R₂, ⟨e₁, l₁, -, a₁, -⟩, ⟨e₂, l₂, -, a₂, -⟩⟩ := two_levels B hB
  exact ⟨S₁, I₁, R₁, S₂, I₂, R₂,
    ⟨e₁, l₁, fun _ h0 h1 => ⟨attractsStarts hV e₁ h0.le h1 a₁, hasOtherStart hV e₁ h0⟩⟩,
    ⟨e₂, l₂, fun _ h0 h1 => ⟨attractsStarts hV e₂ h0.le h1 a₂, hasOtherStart hV e₂ h0⟩⟩⟩

end SIRS.AgeStructure
