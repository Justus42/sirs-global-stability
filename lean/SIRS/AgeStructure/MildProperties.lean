module

public import SIRS.AgeStructure.Mild
public import SIRS.AgeStructure.Solution

@[expose] public section

/-!
# Properties of the solutions of the integral equation

If each start `q x` consists of shares that are not negative and add up to `1`, so does each `u t a`
(`Mild.mem`). If in addition all are born susceptible, then for `t ≥ ω` the shares are continuous in age
(`Mild.continuousWithinAt`): the force of infection at a fixed age is continuous in time (`Mild.press_continuous`),
and people born at almost the same time then have almost the same shares at each age (Gronwall).
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- Shares that are not negative and add up to `1`. -/
def IsShares (q : Shares) : Prop := 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.1 + q.2.1 + q.2.2 = 1

theorem IsShares.norm_le {q : Shares} (h : IsShares q) : ‖q‖ ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine shares_norm_le ?_ ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith

theorem gronwall {d : ℝ → ℝ} (hd : Continuous d) (h0 : ∀ y, 0 ≤ d y) {E L T : ℝ} (hE : 0 ≤ E) (hL : 0 ≤ L)
    (h : ∀ y ∈ Icc 0 T, d y ≤ E + L * ∫ z in 0..y, d z) {y : ℝ} (hy : y ∈ Icc 0 T) :
    d y ≤ E * Real.exp (L * y) := by
  have hf : ∀ x, HasDerivAt (fun y => E + L * ∫ z in 0..y, d z) (L * d x) x := fun x =>
    ((hd.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul L).const_add E
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun y => E + L * ∫ z in 0..y, d z)
    (f' := fun x => L * d x) (δ := E) (K := L) (ε := 0) (a := 0) (b := T)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
    (by simp [abs_of_nonneg hE]) (fun x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg hL (h0 x)), add_zero]
      exact mul_le_mul_of_nonneg_left ((h x ⟨hx.1, hx.2.le⟩).trans (le_abs_self _)) hL) y hy
  rw [gronwallBound_ε0, sub_zero] at h1
  exact ((h y hy).trans (le_abs_self _)).trans h1

namespace Mild

variable {ω C : ℝ} {g w : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {u : ℝ → ℝ → Shares} {q : ℝ → Shares}

theorem along_integrable (H : Mild ω g w k q u) {c a z : ℝ} (h0 : 0 ≤ c + a) (hz : a ≤ z) :
    IntervalIntegrable (fun s => rhs ω g w k u (c + s) s) volume a z := by
  have h1 := (H.integrable (-c) (c + z) (by linarith)).mono_set (c := c + a) (d := c + z) (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left h0)
  have h2 := h1.comp_add_left c
  simpa only [neg_add_cancel_left, add_sub_cancel_left] using h2

/-- The equation for the people born at time `c`, from age `a` to age `z`. -/
theorem along (H : Mild ω g w k q u) {c a z : ℝ} (h0 : 0 ≤ c + a) (hz : a ≤ z) :
    u (c + z) z = u (c + a) a + ∫ s in a..z, rhs ω g w k u (c + s) s := by
  have h1 := H.eq (-c) (c + z) (by linarith)
  have h2 := H.eq (-c) (c + a) h0
  rw [neg_add_cancel_left] at h1 h2
  have h3 := (H.integrable (-c) (c + z) (by linarith)).mono_set (c := c + a) (d := c + z) (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left h0)
  rw [h1, h2, add_assoc, ← intervalIntegral.integral_add_adjacent_intervals (H.integrable (-c) (c + a) h0) h3,
    ← intervalIntegral.integral_comp_add_left (fun τ => rhs ω g w k u τ (-c + τ)) c]
  simp only [neg_add_cancel_left]

theorem start (H : Mild ω g w k q u) (x : ℝ) : u 0 x = q x := by
  have := H.eq x 0 le_rfl
  simpa using this

theorem deriv (H : Mild ω g w k q u) (π : Shares →L[ℝ] ℝ) {c a b : ℝ} (h0 : 0 ≤ c + a) (hab : a ≤ b) :
    AEDeriv (fun z => π (u (c + z) z)) (fun z => π (rhs ω g w k u (c + z) z)) a b := by
  have hi := H.along_integrable h0 hab
  have h1 : IntervalIntegrable (fun z => π (rhs ω g w k u (c + z) z)) volume a b :=
    ⟨π.integrable_comp hi.1, π.integrable_comp hi.2⟩
  have h2 := (AEDeriv.const (π (u (c + a) a)) a b).add (AEDeriv.integral h1 hab)
  refine (h2.congr_fun hab fun z hz => ?_).congr_deriv fun z => by rw [zero_add]
  rw [H.along h0 hz.1, map_add, π.intervalIntegral_comp_comm (H.along_integrable h0 hz.1)]

/-- The three components as linear maps. -/
noncomputable def fstL : Shares →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
noncomputable def sndL : Shares →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
noncomputable def trdL : Shares →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem deriv_fst (H : Mild ω g w k q u) {c a b : ℝ} (h0 : 0 ≤ c + a) (hab : a ≤ b) :
    AEDeriv (fun z => (u (c + z) z).1) (fun z => (rhs ω g w k u (c + z) z).1) a b := H.deriv fstL h0 hab
theorem deriv_snd (H : Mild ω g w k q u) {c a b : ℝ} (h0 : 0 ≤ c + a) (hab : a ≤ b) :
    AEDeriv (fun z => (u (c + z) z).2.1) (fun z => (rhs ω g w k u (c + z) z).2.1) a b := H.deriv sndL h0 hab
theorem deriv_trd (H : Mild ω g w k q u) {c a b : ℝ} (h0 : 0 ≤ c + a) (hab : a ≤ b) :
    AEDeriv (fun z => (u (c + z) z).2.2) (fun z => (rhs ω g w k u (c + z) z).2.2) a b := H.deriv trdL h0 hab

/-- The shares stay shares. -/
theorem mem (H : Mild ω g w k q u) (S : Rates ω C g w k) (hq : ∀ x, IsShares (q x)) {t : ℝ} (ht : 0 ≤ t)
    (a : ℝ) : IsShares (u t a) := by
  have h0 : 0 ≤ (t - a) + (a - t) := by linarith
  have hab : a - t ≤ a := by linarith
  have e0 : u ((t - a) + (a - t)) (a - t) = q (a - t) := by
    rw [show (t - a) + (a - t) = 0 by ring, H.start]
  have e1 : u ((t - a) + a) a = u t a := by rw [sub_add_cancel]
  obtain ⟨n1, n2, n3, n4⟩ := hq (a - t)
  rw [← e0] at n1 n2 n3 n4
  have d1 := H.deriv_fst h0 hab
  have d2 := H.deriv_snd h0 hab
  have d3 := H.deriv_trd h0 hab
  rw [← e1]
  refine ⟨d1.nonneg_of_neg hab (K := 0) (ae_of_all _ fun z _ hz => ?_) n1,
    d2.nonneg_of_neg hab (K := 0) (ae_of_all _ fun z _ hz => ?_) n2,
    d3.nonneg_of_neg hab (K := 0) (ae_of_all _ fun z _ hz => ?_) n3, ?_⟩
  · have := mul_nonneg (S.hw.nonneg z) (cl_mem (u (t - a + z) z).2.2).1
    simp only [rhs, field, cl_neg hz]; linarith
  · have := mul_nonneg (S.press_mem u (t - a + z) z).1 (cl_mem (u (t - a + z) z).1).1
    simp only [rhs, field, cl_neg hz]; linarith
  · have := mul_nonneg (S.hg.nonneg z) (cl_mem (u (t - a + z) z).2.1).1
    simp only [rhs, field, cl_neg hz]; linarith
  · rw [← n4]
    exact ((d1.add d2).add d3).eq_of_zero hab (ae_of_all _ fun z _ => by simp only [rhs, field]; ring)

theorem lip (H : Mild ω g w k q u) (S : Rates ω C g w k) {c a b : ℝ} (h0 : 0 ≤ c + a) (hab : a ≤ b) :
    ‖u (c + b) b - u (c + a) a‖ ≤ (C * ω + C) * (b - a) := by
  rw [H.along h0 hab, add_sub_cancel_left]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun s => rhs ω g w k u (c + s) s) (C := C * ω + C) fun s _ => S.rhs_norm u _ s
  rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this

theorem lip_abs (H : Mild ω g w k q u) (S : Rates ω C g w k) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (a : ℝ) :
    ‖u t' (a + (t' - t)) - u t a‖ ≤ (C * ω + C) * |t' - t| := by
  rcases le_total t t' with h | h
  · have := H.lip S (c := t - a) (a := a) (b := a + (t' - t)) (by linarith) (by linarith)
    rw [abs_of_nonneg (by linarith)]
    simpa only [sub_add_cancel, add_sub_cancel_left, show t - a + (a + (t' - t)) = t' by ring] using this
  · have := H.lip S (c := t - a) (a := a + (t' - t)) (b := a) (by linarith) (by linarith)
    rw [abs_sub_comm, abs_of_nonneg (by linarith), norm_sub_rev]
    simp only [sub_add_cancel, show t - a + (a + (t' - t)) = t' by ring,
      show a - (a + (t' - t)) = t - t' by ring] at this
    exact this

/-- All are born with the shares `e`. -/
theorem newborn (H : Mild ω g w k q u) (S : Rates ω C g w k) {e : Shares} (hq : ∀ x < 0, q x = e) {t : ℝ}
    (ht : 0 < t) : u t 0 = e := by
  have h1 := H.along (c := t) (a := -t) (z := 0) (by linarith) (by linarith)
  rw [add_zero, add_neg_cancel, H.start, hq _ (by linarith)] at h1
  rw [h1, intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_, intervalIntegral.integral_zero,
    add_zero]
  rw [uIcc_of_le (by linarith)] at hs
  exact S.rhs_out u _ fun h => absurd h.1 (not_lt.2 hs.2)

/-- The force of infection on people of a fixed age is continuous in time. -/
theorem press_continuous (H : Mild ω g w k q u) (S : Rates ω C g w k) (a : ℝ) :
    ContinuousOn (fun t => press ω k u t a) (Ioi 0) := by
  set F : ℝ → ℝ := (Ioo 0 ω).indicator (k a) with hF
  have hk : Measurable (k a) := S.k_measurable.comp measurable_prodMk_left
  have hFi : Integrable F := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 (Integrable.of_bound (C := C)
      hk.aestronglyMeasurable (ae_of_all _ fun σ => ?_))
    rw [Real.norm_of_nonneg (S.k_mem a σ).1]; exact (S.k_mem a σ).2
  have hF0 : ∀ σ, 0 ≤ F σ := fun σ => indicator_nonneg (fun σ _ => (S.k_mem a σ).1) σ
  have hp : ∀ t, press ω k u t a = ∫ σ, F σ * cl (u t σ).2.1 := fun t => by
    rw [press, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [hF, indicator]; split_ifs <;> simp
  have hi : ∀ t > 0, Integrable fun σ => F σ * cl (u t σ).2.1 := fun t ht => by
    refine ((integrable_indicator_iff measurableSet_Ioo).2 (S.press_integrable (H.measurable t ht) a)).congr
      (ae_of_all _ fun σ => ?_)
    simp only [hF, indicator]; split_ifs <;> simp
  set N := ∫ σ, F σ with hN
  have hN0 : 0 ≤ N := integral_nonneg hF0
  have hB := S.bound_nonneg
  intro t ht
  have ht' : 0 < t := ht
  refine Metric.continuousWithinAt_iff.2 fun η hη => ?_
  obtain ⟨δ, hδ, hT⟩ := exists_translate hFi (by positivity : 0 < η / 3)
  set K := N * (C * ω + C) with hK
  have hK0 : 0 ≤ K := mul_nonneg hN0 hB
  refine ⟨min δ (η / 3 / (K + 1)), lt_min hδ (by positivity), fun {t'} (h' : 0 < t') hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  set ε := t' - t with hε
  have hd2 : K * |ε| ≤ η / 3 := by
    have := (le_div_iff₀ (by positivity : 0 < K + 1)).1 (hd.le.trans (min_le_right _ _))
    nlinarith [abs_nonneg ε]
  have i1 := (hi t' h').comp_add_right ε
  have i3 := hFi.comp_add_right ε
  have hpt : ∀ σ, ‖F (σ + ε) * cl (u t' (σ + ε)).2.1 - F σ * cl (u t σ).2.1‖
      ≤ |F (σ + ε) - F σ| + F σ * ((C * ω + C) * |ε|) := fun σ => by
    rw [show F (σ + ε) * cl (u t' (σ + ε)).2.1 - F σ * cl (u t σ).2.1
      = (F (σ + ε) - F σ) * cl (u t' (σ + ε)).2.1 + F σ * (cl (u t' (σ + ε)).2.1 - cl (u t σ).2.1) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cl_mem _).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (cl_mem _).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 σ)]
      refine mul_le_mul_of_nonneg_left ?_ (hF0 σ)
      exact (cl_lip _ _).trans ((abs_snd_le (u t' (σ + ε) - u t σ)).trans (H.lip_abs S ht'.le h'.le σ))
  rw [hp, hp, ← integral_add_right_eq_self (fun σ => F σ * cl (u t' σ).2.1) ε, ← integral_sub i1 (hi t ht')]
  have h1 := norm_integral_le_of_norm_le ((i3.sub hFi).abs.add (hFi.mul_const ((C * ω + C) * |ε|)))
    (ae_of_all _ hpt)
  have h2 : ∫ σ, (|F (σ + ε) - F σ| + F σ * ((C * ω + C) * |ε|))
      = (∫ σ, |F (σ + ε) - F σ|) + N * ((C * ω + C) * |ε|) := by
    have i4 : Integrable fun σ => |F (σ + ε) - F σ| := (i3.sub hFi).abs
    rw [integral_add i4 (hFi.mul_const _), integral_mul_const]
  have h3 := hT ε (hd.trans_le (min_le_left _ _))
  have h4 : N * ((C * ω + C) * |ε|) = K * |ε| := by rw [hK]; ring
  have h5 := h1.trans_eq h2
  rw [Real.norm_eq_abs] at h5
  linarith

/-- People born at the times `c` and `c'` after time `0`: their shares at the same age differ at most by a
constant times the integral of the difference between the forces of infection. -/
theorem cohort_sub (H : Mild ω g w k q u) (S : Rates ω C g w k) {e : Shares} (hq : ∀ x < 0, q x = e)
    {p : ℝ → ℝ → ℝ} (hpm : Measurable (Function.uncurry p)) (hp : ∀ t ≥ 0, ∀ a, press ω k u t a = p t a)
    {c c' y : ℝ} (hc : 0 < c) (hc' : 0 < c') (hy : y ∈ Icc 0 ω) :
    ‖u (c + y) y - u (c' + y) y‖
      ≤ (∫ z in 0..ω, |press ω k u (c + z) z - press ω k u (c' + z) z|)
        * Real.exp (2 * (C * ω + C) * ω) := by
  have hB := S.bound_nonneg
  have hC := S.C_nonneg
  have hω := S.ω_pos.le
  set f : ℝ → ℝ := fun z => |press ω k u (c + z) z - press ω k u (c' + z) z| with hf
  have hfi : IntervalIntegrable f volume 0 ω := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hω]
    have m : ∀ c, Measurable fun z => p (c + z) z := fun c =>
      hpm.comp (by fun_prop : Measurable fun z : ℝ => (c + z, z))
    have hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 ω)) := by
      refine (((m c).sub (m c')).abs.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      simp only [hf, Pi.sub_apply, hp (c + z) (by linarith [hz.1]) z, hp (c' + z) (by linarith [hz.1]) z]
    refine Integrable.of_bound (C := C * ω) hm (ae_of_all _ fun z => ?_)
    obtain ⟨h1, h2⟩ := S.press_mem u (c + z) z
    obtain ⟨h3, h4⟩ := S.press_mem u (c' + z) z
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]; constructor <;> linarith
  -- the difference as a continuous function of all ages
  let D : ℝ → Shares := fun y => u (c + max 0 y) (max 0 y) - u (c' + max 0 y) (max 0 y)
  have hcont : ∀ c > 0, Continuous fun y => u (c + max 0 y) (max 0 y) := fun c hc => by
    have : LipschitzWith (Real.toNNReal (C * ω + C)) fun y => u (c + max 0 y) (max 0 y) := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      rw [Real.coe_toNNReal _ hB, Real.dist_eq, dist_eq_norm]
      have h1 := H.lip_abs S (t := c + max 0 z) (t' := c + max 0 y)
        (by linarith [le_max_left 0 z]) (by linarith [le_max_left 0 y]) (max 0 z)
      rw [show max 0 z + (c + max 0 y - (c + max 0 z)) = max 0 y by ring,
        show c + max 0 y - (c + max 0 z) = max 0 y - max 0 z by ring] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB)
      refine (abs_max_sub_max_le_max 0 y 0 z).trans ?_
      rw [sub_self, abs_zero]; exact max_le (abs_nonneg _) le_rfl
    exact this.continuous
  have hD : Continuous fun y => ‖D y‖ := ((hcont c hc).sub (hcont c' hc')).norm
  have hDe : ∀ y, 0 ≤ y → D y = u (c + y) y - u (c' + y) y := fun y h => by simp only [D, max_eq_right h]
  set E := ∫ z in 0..ω, f z with hE
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hω fun z _ => abs_nonneg _
  have key : ∀ y ∈ Icc 0 ω, ‖D y‖ ≤ E + 2 * (C * ω + C) * ∫ z in 0..y, ‖D z‖ := by
    intro y hy
    have hc0 : 0 ≤ c + 0 := by linarith
    have hc0' : 0 ≤ c' + 0 := by linarith
    have hsub : uIcc 0 y ⊆ uIcc 0 ω := by
      rw [uIcc_of_le hy.1, uIcc_of_le hω]; exact Icc_subset_Icc_right hy.2
    rw [hDe y hy.1, H.along hc0 hy.1, H.along hc0' hy.1, add_zero, add_zero, H.newborn S hq hc,
      H.newborn S hq hc', add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (H.along_integrable hc0 hy.1) (H.along_integrable hc0' hy.1)]
    have hi2 := (hD.intervalIntegrable (μ := volume) 0 y).const_mul (2 * (C * ω + C))
    refine (intervalIntegral.norm_integral_le_of_norm_le hy.1 (g := fun z => f z + 2 * (C * ω + C) * ‖D z‖)
      (ae_of_all _ fun z hz => ?_) ((hfi.mono_set hsub).add hi2)).trans ?_
    · have h1 := field_lip (p' := press ω k u (c' + z) z) (S.press_mem u (c + z) z)
        ⟨S.hg.nonneg z, S.hg.le z⟩ ⟨S.hw.nonneg z, S.hw.le z⟩ (le_refl ‖u (c + z) z - u (c' + z) z‖)
      refine h1.trans ?_
      rw [hDe z hz.1.le]
      have h2 := mul_nonneg (mul_nonneg hC hω) (norm_nonneg (u (c + z) z - u (c' + z) z))
      simp only [hf]; linarith
    · rw [intervalIntegral.integral_add (hfi.mono_set hsub) hi2, intervalIntegral.integral_const_mul]
      refine add_le_add ?_ le_rfl
      exact intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2 (ae_of_all _ fun z => abs_nonneg _) hfi
  have := gronwall hD (fun _ => norm_nonneg _) hE0 (by linarith : 0 ≤ 2 * (C * ω + C)) key hy
  rw [hDe y hy.1] at this
  refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hE0)
  exact mul_le_mul_of_nonneg_left hy.2 (by linarith)

/-- When all have been born after time `0`, the shares are continuous in age. -/
theorem continuousWithinAt (H : Mild ω g w k q u) (S : Rates ω C g w k) {e : Shares} (hq : ∀ x < 0, q x = e)
    {p : ℝ → ℝ → ℝ} (hpm : Measurable (Function.uncurry p)) (hp : ∀ t ≥ 0, ∀ a, press ω k u t a = p t a)
    {t a : ℝ} (ht : ω ≤ t) (ha : a ∈ Ico 0 ω) : ContinuousWithinAt (u t) (Ico 0 ω) a := by
  have hω := S.ω_pos.le
  have hB := S.bound_nonneg
  have hc : 0 < t - a := by linarith [ha.2]
  -- the forces of infection converge in the mean
  have h1 : Tendsto (fun x => ∫ z in 0..ω, |press ω k u (t - x + z) z - press ω k u (t - a + z) z|)
      (𝓝[Ico 0 ω] a) (𝓝 0) := by
    have m : ∀ c, Measurable fun z => p (c + z) z := fun c =>
      hpm.comp (by fun_prop : Measurable fun z : ℝ => (c + z, z))
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := ω)
      (l := 𝓝[Ico 0 ω] a) (F := fun x z => |press ω k u (t - x + z) z - press ω k u (t - a + z) z|)
      (f := fun _ => 0) (fun _ => C * ω) ?_ ?_ intervalIntegrable_const ?_
    · simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine (((m (t - x)).sub (m (t - a))).abs.aestronglyMeasurable).congr ?_
      rw [uIoc_of_le hω]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      simp only [Pi.sub_apply, hp (t - x + z) (by linarith [hz.1, hx.2]) z,
        hp (t - a + z) (by linarith [hz.1, ha.2]) z]
    · refine Eventually.of_forall fun x => ae_of_all _ fun z _ => ?_
      obtain ⟨h1, h2⟩ := S.press_mem u (t - x + z) z
      obtain ⟨h3, h4⟩ := S.press_mem u (t - a + z) z
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]; constructor <;> linarith
    · refine ae_of_all _ fun z hz => ?_
      rw [uIoc_of_le hω] at hz
      have hz0 : 0 < t - a + z := by linarith [hz.1]
      have h2 := ((H.press_continuous S z).continuousAt (Ioi_mem_nhds hz0)).tendsto
      have h3 : Tendsto (fun x => t - x + z) (𝓝[Ico 0 ω] a) (𝓝 (t - a + z)) :=
        ((by fun_prop : Continuous fun x : ℝ => t - x + z).tendsto a).mono_left nhdsWithin_le_nhds
      have h4 := ((h2.comp h3).sub_const (press ω k u (t - a + z) z)).abs
      simpa using h4
  have h5 : Tendsto (fun x : ℝ => (C * ω + C) * |x - a|) (𝓝[Ico 0 ω] a) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => (C * ω + C) * |x - a|) (𝓝 a) (𝓝 ((C * ω + C) * |a - a|)) :=
      (by fun_prop : Continuous fun x : ℝ => (C * ω + C) * |x - a|).tendsto a
    rw [sub_self, abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h6 := (h1.mul_const (Real.exp (2 * (C * ω + C) * ω))).add h5
  rw [zero_mul, add_zero] at h6
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h6
  filter_upwards [self_mem_nhdsWithin] with x hx
  have k1 := H.cohort_sub S hq hpm hp (c := t - x) (c' := t - a) (y := x) (by linarith [hx.2]) hc
    ⟨hx.1, hx.2.le⟩
  have k2 := H.lip_abs S (t := t) (t' := t - a + x) (by linarith) (by linarith [hx.1]) a
  rw [show a + (t - a + x - t) = x by ring, show t - a + x - t = x - a by ring] at k2
  rw [sub_add_cancel] at k1
  calc ‖u t x - u t a‖ = ‖(u t x - u (t - a + x) x) + (u (t - a + x) x - u t a)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add k1 k2)

end Mild

end SIRS.AgeStructure
