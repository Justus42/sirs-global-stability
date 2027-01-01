module

public import SIRS.MixedProtection.Kernel
public import SIRS.GammaProtection.SmallShape

@[expose] public section

/-!
# Those protected after the infectious stage

Among all who get protection after the infectious stage, the probability of being still protected is a sum `expSum` of exponentials with
coefficients that are not negative. So it is logarithmically convex, and `GammaProtection.small_shape_bound` applies. `later_bound` is the
result for a course that starts with any numbers `u i a` at time `a`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.AgeStructure SIRS.InfectionAge SIRS.GammaProtection

variable {n : ℕ} {q g : Fin n → ℝ}

/-- A sum of exponentials, from time `0` on. -/
noncomputable def expSum (q g : Fin n → ℝ) (u : ℝ) : ℝ := ∑ i, q i * expo (g i) u

theorem expSum_eq {u : ℝ} (hu : 0 ≤ u) : expSum q g u = ∑ i, q i * Real.exp (-(g i * u)) :=
  Finset.sum_congr rfl fun i _ => by rw [expo_eq hu]

theorem expSum_law (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hg : ∀ i, 0 < g i) :
    ∃ C l, Law (expSum (fun i => q i * g i) g) (expSum q g) (∑ i, q i * (1 / g i)) C l := by
  obtain ⟨l, hl, hlg⟩ : ∃ l > 0, ∀ i, l ≤ g i := by
    rcases isEmpty_or_nonempty (Fin n) with he | he
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min g
      exact ⟨g i₀, hg i₀, hi₀⟩
  have D := fun i => expo_decays hl (hlg i)
  have hk := fun i => expo_ker (hg i)
  refine ⟨1, l, fun u => ?_, fun u hu => ?_, ?_, ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u => ?_, fun u hu => ?_, hl, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hq i) (hg i).le) ((D i).nonneg u)
  · exact Finset.sum_eq_zero fun i _ => by rw [expo_neg hu, mul_zero]
  · exact integrable_finsetSum _ fun i _ => (D i).integrable.const_mul _
  · refine (by fun_prop : Continuous fun u => ∑ i, q i * g i * Real.exp (-(g i * u))).continuousOn.congr fun u hu => ?_
    exact expSum_eq (le_of_lt hu)
  · rw [expSum_eq hu.le]
    refine Finset.sum_pos' (fun i _ => by have := hq i; have := (hg i).le; positivity) ?_
    by_contra! hno
    have h0 : ∀ i, q i = 0 := fun i => by
      refine le_antisymm (not_lt.1 fun h => ?_) (hq i)
      have h1 := hno i (Finset.mem_univ i)
      have := hg i
      have : 0 < q i * g i * Real.exp (-(g i * u)) := by positivity
      linarith
    simp [h0] at hq1
  · exact Finset.sum_eq_zero fun i _ => by rw [expo_neg hu, mul_zero]
  · simp only [expSum]
    rw [intervalIntegral.integral_finsetSum fun i _ => ((D i).integrable.const_mul _).intervalIntegrable, ← hq1,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (hk i).K_eq u hu
    rw [intervalIntegral.integral_const_mul] at h1
    rw [intervalIntegral.integral_const_mul]
    linear_combination q i * h1
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i) ((D i).nonneg u)
  · rw [← hq1, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq i)
    simpa using (D i).le_exp u hu
  · simp only [expSum]
    rw [integral_finsetSum _ fun i _ => (D i).integrable.const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, expo_integral (hg i)]

/-- **Logarithmic convexity.** -/
theorem expSum_logConvex (hq : ∀ i, 0 ≤ q i) (s t h : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hh : 0 ≤ h) :
    expSum q g (s + h) * expSum q g t ≤ expSum q g (t + h) * expSum q g s := by
  rw [expSum_eq (by linarith), expSum_eq (by linarith), expSum_eq (by linarith), expSum_eq hs, Finset.sum_mul_sum, Finset.sum_mul_sum]
  set A : Fin n → Fin n → ℝ := fun i j => q i * Real.exp (-(g i * (t + h))) * (q j * Real.exp (-(g j * s))) -
    q i * Real.exp (-(g i * (s + h))) * (q j * Real.exp (-(g j * t))) with hA
  have h1 : ∀ i j, 0 ≤ A i j + A j i := fun i j => by
    have e1 : ∀ x : ℝ, Real.exp (-(x * (t + h))) = Real.exp (-(x * s)) * Real.exp (-(x * (t - s))) * Real.exp (-(x * h)) := fun x => by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : ∀ x : ℝ, Real.exp (-(x * (s + h))) = Real.exp (-(x * s)) * Real.exp (-(x * h)) := fun x => by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : ∀ x : ℝ, Real.exp (-(x * t)) = Real.exp (-(x * s)) * Real.exp (-(x * (t - s))) := fun x => by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : A i j + A j i = q i * q j * (Real.exp (-(g i * s)) * Real.exp (-(g j * s))) *
        ((Real.exp (-(g i * (t - s))) - Real.exp (-(g j * (t - s)))) * (Real.exp (-(g i * h)) - Real.exp (-(g j * h)))) := by
      simp only [hA, e1, e2, e3]; ring
    rw [e4]
    refine mul_nonneg (mul_nonneg (mul_nonneg (hq i) (hq j)) (by positivity)) ?_
    have hm : ∀ {x y d : ℝ}, 0 ≤ d → x ≤ y → Real.exp (-(y * d)) ≤ Real.exp (-(x * d)) := fun hd hxy =>
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hxy hd))
    rcases le_total (g i) (g j) with h2 | h2
    · exact mul_nonneg (sub_nonneg.2 (hm (sub_nonneg.2 hst) h2)) (sub_nonneg.2 (hm hh h2))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm (sub_nonneg.2 hst) h2)) (sub_nonpos.2 (hm hh h2))
  have h2 : 0 ≤ ∑ i, ∑ j, (A i j + A j i) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h1 i j
  have h3 : ∑ i, ∑ j, (A i j + A j i) = 2 * ∑ i, ∑ j, A i j := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => A j i)]; ring
  rw [h3] at h2
  simp only [hA, Finset.sum_sub_distrib] at h2
  linarith

/-- Variation of constants. -/
theorem solution {u y : ℝ → ℝ} {c a t : ℝ} (hat : a ≤ t) (hu : AEDeriv u (fun s => c * (y s - u s)) a t) :
    u t = Real.exp (-(c * (t - a))) * u a + c * ∫ s in a..t, Real.exp (-(c * (t - s))) * y s := by
  have h1 := (hu.mul ((AEDeriv.id_mul c a t).exp hat)).integral_eq hat
  have h2 : ∀ s, Real.exp (-(c * (t - s))) = Real.exp (-(c * t)) * Real.exp (c * s) := fun s => by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : ∫ s in a..t, Real.exp (-(c * (t - s))) * y s = Real.exp (-(c * t)) * ∫ s in a..t, Real.exp (c * s) * y s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by simp only [h2]; ring
  have h4 : ∫ s in a..t, (c * (y s - u s) * Real.exp (c * s) + u s * (Real.exp (c * s) * c)) =
      c * ∫ s in a..t, Real.exp (c * s) * y s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [h4] at h1
  have h5 : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
  rw [h3, h2 a]
  linear_combination (-Real.exp (-(c * t))) * h1 - u t * h5

/-- `b / (1 - z) - 1`, continued beyond `1 - δ` by a constant, is bounded, and its primitive is convex. -/
theorem exists_clip {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) : ∃ φ Φ : ℝ → ℝ, ∃ A, Continuous φ ∧ (∀ u v, Φ u - Φ v ≤ φ u * (u - v)) ∧
    Φ 0 = 0 ∧ (∀ u, |φ u| ≤ A) ∧ ∀ z ≤ 1 - δ, φ z = b / (1 - z) - 1 := by
  have hmax : ∀ z, 0 < max (1 - z) δ := fun z => lt_max_of_lt_right hδ
  set φ : ℝ → ℝ := fun z => b / max (1 - z) δ - 1 with hφ
  have hφc : Continuous φ := (continuous_const.div (by fun_prop) fun z => (hmax z).ne').sub continuous_const
  have hφm : Monotone φ := fun u w huw => sub_le_sub_right (div_le_div_of_nonneg_left hb.le (hmax w)
    (max_le_max (by linarith) le_rfl)) _
  have hi : ∀ u w, IntervalIntegrable φ volume u w := fun u w => hφc.intervalIntegrable u w
  refine ⟨φ, fun u => ∫ w in 0..u, φ w, b / δ + 1, hφc, fun u w => ?_, by simp, fun u => ?_, fun z hz => ?_⟩
  · simp only
    rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
    rcases le_total w u with h | h
    · have := intervalIntegral.integral_mono_on h (hi w u) intervalIntegrable_const fun q hq => hφm hq.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := intervalIntegral.integral_mono_on h intervalIntegrable_const (hi u w) fun q hq => hφm hq.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]
      linarith
  · have h1 : 0 ≤ b / max (1 - u) δ := div_nonneg hb.le (hmax u).le
    have h2 : b / max (1 - u) δ ≤ b / δ := div_le_div_of_nonneg_left hb.le hδ (le_max_right _ _)
    simp only [hφ]
    rw [abs_le]
    constructor <;> linarith
  · simp only [hφ]; rw [max_eq_left (by linarith)]

/-- **Those protected after the infectious stage do not feed energy into the system for ever.** -/
theorem later_bound {p : Fin n → ℝ} {κ a b δ Y : ℝ} {y : ℝ → ℝ} {u : Fin n → ℝ → ℝ} (hp : ∀ i, 0 ≤ p i) (hσ : 0 < ∑ i, p i)
    (hg : ∀ i, 0 < g i) (hκ : 0 < κ) (hb : 0 < b) (hδ : 0 < δ) (hy : Continuous y) (hy0 : ∀ t, a ≤ t → 0 ≤ y t ∧ y t ≤ Y)
    (hu0 : ∀ i, 0 ≤ u i a) (hu : ∀ i t, a ≤ t → AEDeriv (u i) (fun t => g i * (y t - u i t)) a t)
    (hZ : ∀ t, a ≤ t → ∑ i, p i * (κ / g i) * u i t ≤ 1 - δ) :
    ∃ K, ∀ t, a ≤ t → -K ≤ ∫ s in a..t, (b / (1 - ∑ i, p i * (κ / g i) * u i s) - 1) *
      (y s - (∑ i, p i * (κ / g i) * u i s) / ∑ i, p i * (κ / g i)) := by
  obtain ⟨φ, Φ, A, hφc, hΦ, hΦ0, hφA, hφe⟩ := exists_clip hb hδ
  set σ := ∑ i, p i with hσd
  set q : Fin n → ℝ := fun i => p i / σ with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i => div_nonneg (hp i) hσ.le
  have hq1 : ∑ i, q i = 1 := by simp only [hq]; rw [← Finset.sum_div, ← hσd, div_self hσ.ne']
  obtain ⟨C, l, L⟩ := expSum_law hq0 hq1 hg
  set T := ∑ i, q i * (1 / g i) with hTd
  have hT : 0 < T := L.T_pos
  have hθ : ∑ i, p i * (κ / g i) = κ * σ * T := by
    rw [hTd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hq]; field_simp
  rw [hθ]
  set Z : ℝ → ℝ := fun t => ∑ i, p i * (κ / g i) * u i t with hZd
  set x : ℝ → ℝ := fun s => κ * σ * y (a + s) with hx
  have hxc : Continuous x := by fun_prop
  have hx0 : ∀ s, 0 ≤ s → 0 ≤ x s ∧ x s ≤ κ * σ * Y := fun s hs => by
    obtain ⟨h1, h2⟩ := hy0 (a + s) (by linarith)
    exact ⟨by positivity, mul_le_mul_of_nonneg_left h2 (by positivity)⟩
  set W : ℝ → ℝ := fun t => ∫ s in 0..t, expSum q g (t - s) * x s with hW
  set E : ℝ → ℝ := fun t => ∑ i, p i * (κ / g i) * u i a * Real.exp (-(g i * t)) with hE
  have hc0 : ∀ i, 0 ≤ p i * (κ / g i) * u i a := fun i =>
    mul_nonneg (mul_nonneg (hp i) (div_pos hκ (hg i)).le) (hu0 i)
  have hE0 : ∀ t, 0 ≤ E t := fun t => Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (Real.exp_pos _).le
  have hEc : Continuous E := by fun_prop
  -- the course splits into what was there at time `a` and what came after
  have hsplit : ∀ t, 0 ≤ t → Z (a + t) = E t + W t := fun t ht => by
    have h1 : W t = ∑ i, p i * κ * ∫ s in 0..t, Real.exp (-(g i * (t - s))) * y (a + s) := by
      simp only [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum fun i _ => (by fun_prop : Continuous fun s =>
        p i * κ * (Real.exp (-(g i * (t - s))) * y (a + s))).intervalIntegrable _ _]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      rw [expSum_eq (by linarith [hs.2]), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hq, hx]; field_simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [solution (by linarith) (hu i (a + t) (by linarith))]
    have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := t) (fun s => Real.exp (-(g i * (a + t - s))) * y s) a
    rw [add_zero] at h2
    rw [← h2, show a + t - a = t by ring]
    simp only [show ∀ s, a + t - (a + s) = t - s from fun s => by ring]
    have := (hg i).ne'
    field_simp
  have hW0 : ∀ t, 0 ≤ t → 0 ≤ W t := fun t ht => intervalIntegral.integral_nonneg ht fun s hs =>
    mul_nonneg (L.P_nonneg _) (hx0 s hs.1).1
  obtain ⟨K, hK⟩ := small_shape_bound L (expSum_logConvex hq0) hφc hΦ hΦ0 hφA hxc hx0 (Z := W) fun t _ => rfl
  -- what was there at time `a` has a finite effect
  set c := b / δ ^ 2 / T with hc
  have hc00 : 0 ≤ c := by positivity
  have hEi : ∀ t, 0 ≤ t → ∫ s in 0..t, E s ≤ ∑ i, p i * (κ / g i) * u i a * (1 / g i) := fun t ht => by
    simp only [hE]
    rw [intervalIntegral.integral_finsetSum fun i _ => (by fun_prop : Continuous fun s =>
      p i * (κ / g i) * u i a * Real.exp (-(g i * s))).intervalIntegrable _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hc0 i)
    have h1 := (expo_ker (hg i)).K_eq t ht
    have h2 : ∫ s in 0..t, g i * expo (g i) s = g i * ∫ s in 0..t, Real.exp (-(g i * s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      rw [expo_eq hs.1]
    rw [h2, expo_eq ht] at h1
    rw [le_div_iff₀ (hg i)]
    linarith [Real.exp_pos (-(g i * t))]
  have hpt : ∀ s, 0 ≤ s → φ (W s) * (x s - W s / T) - c * E s ≤
      κ * σ * ((b / (1 - Z (a + s)) - 1) * (y (a + s) - Z (a + s) / (κ * σ * T))) := fun s hs => by
    have h1 := hsplit s hs
    have h2 := hZ (a + s) (by linarith)
    have h2' : Z (a + s) ≤ 1 - δ := h2
    have h3 := hE0 s
    have h4 := hW0 s hs
    have h5 := (hx0 s hs).1
    rw [hφe (W s) (by linarith)]
    have e1 : κ * σ * ((b / (1 - Z (a + s)) - 1) * (y (a + s) - Z (a + s) / (κ * σ * T))) =
        (b / (1 - Z (a + s)) - 1) * (x s - Z (a + s) / T) := by simp only [hx]; field_simp
    rw [e1]
    generalize Z (a + s) = z at *
    generalize W s = w at *
    generalize x s = ξ at *
    generalize E s = ε at *
    have hz : 0 < 1 - z := by linarith
    have hw : 0 < 1 - w := by linarith
    have h6 : b / (1 - w) ≤ b / (1 - z) := div_le_div_of_nonneg_left hb.le hz (by linarith)
    have h7 : (b / (1 - z) - 1) * z - (b / (1 - w) - 1) * w = b * ε / ((1 - z) * (1 - w)) - ε := by
      have : ε = z - w := by linarith
      rw [this]; field_simp; ring
    have h8 : b * ε / ((1 - z) * (1 - w)) ≤ b * ε / δ ^ 2 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hδ.le hz.le
    have h9 : ((b / (1 - z) - 1) * z - (b / (1 - w) - 1) * w) / T ≤ c * ε := by
      rw [h7, hc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT]
      have : b / δ ^ 2 * ε = b * ε / δ ^ 2 := by ring
      linarith
    have h10 := mul_le_mul_of_nonneg_right h6 h5
    have e2 : ((b / (1 - z) - 1) * z - (b / (1 - w) - 1) * w) / T = (b / (1 - z) - 1) * (z / T) - (b / (1 - w) - 1) * (w / T) := by ring
    rw [e2] at h9
    linarith
  have hk : 0 < κ * σ := by positivity
  refine ⟨(K + c * ∑ i, p i * (κ / g i) * u i a * (1 / g i)) / (κ * σ), fun t ht => ?_⟩
  have hs : 0 ≤ t - a := by linarith
  have hZc : ContinuousOn Z (Icc a t) := continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((hu i t ht).continuousOn ht)
  have hZc' : ContinuousOn (fun s => Z (a + s)) (Icc 0 (t - a)) := hZc.comp (by fun_prop) fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hWc : ContinuousOn W (Icc 0 (t - a)) := (hZc'.sub hEc.continuousOn).congr fun s hs => by
    change W s = Z (a + s) - E s; linarith [hsplit s hs.1]
  have i1 : IntervalIntegrable (fun s => φ (W s) * (x s - W s / T)) volume 0 (t - a) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs]
    exact (hφc.comp_continuousOn hWc).mul (hxc.continuousOn.sub (hWc.div_const _))
  have i2 : IntervalIntegrable (fun s => c * E s) volume 0 (t - a) := (hEc.const_mul c).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s => κ * σ * ((b / (1 - Z (a + s)) - 1) * (y (a + s) - Z (a + s) / (κ * σ * T)))) volume 0
      (t - a) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs]
    refine continuousOn_const.mul (((continuousOn_const.div (continuousOn_const.sub hZc') fun s hs h0 => ?_).sub continuousOn_const).mul
      ((by fun_prop : Continuous fun s => y (a + s)).continuousOn.sub (hZc'.div_const _)))
    have h1 : Z (a + s) ≤ 1 - δ := hZ (a + s) (by linarith [hs.1])
    have h2 : 1 - Z (a + s) = 0 := h0
    linarith
  have h1 := intervalIntegral.integral_mono_on hs (i1.sub i2) i3 fun s hs => hpt s hs.1
  have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := t - a)
    (fun s => (b / (1 - Z s) - 1) * (y s - Z s / (κ * σ * T))) a
  rw [add_zero, add_sub_cancel] at h2
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h2] at h1
  have h3 := hK (t - a) hs
  have h4 := mul_le_mul_of_nonneg_left (hEi (t - a) hs) hc00
  rw [neg_le, ← neg_le_neg_iff, neg_neg, ← neg_div, div_le_iff₀ hk]
  linarith

end SIRS.MixedProtection
