module

public import SIRS.InfectionAge.Convergence
public import SIRS.InfectionNetwork.Existence

@[expose] public section

/-!
# The infection reaches every city, and it decays at most exponentially

`Feeds τ A B` says that from time `τ` on `B` is at least a positive multiple of the convolution of `A` with some
infectivity. This relation is transitive, and in an irreducible network it holds between the forces of infection of
any two cities, in particular from every city to itself, along a round trip. So `spread` in
`SIRS/InfectionAge/Spread.lean` applies to every city.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionNetwork

open SIRS.AgeStructure SIRS.InfectionAge

/-- An integral over an interval as an integral over all times. -/
theorem interval_eq_integral {g : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t) (h : ∀ s ∉ Ioc a t, g s = 0) :
    ∫ s in a..t, g s = ∫ s, g s := by
  rw [intervalIntegral.integral_of_le hat, setIntegral_eq_integral_of_forall_compl_eq_zero h]

/-- Two convolutions one after the other are the convolution with the convolution. -/
theorem conv_conv {k k' f : ℝ → ℝ} {C : ℝ} (hk : Integrable k) (hk0 : ∀ u, 0 ≤ k u) (hC : ∀ u, k u ≤ C)
    (hk' : Integrable k') (hf : Integrable f) (t : ℝ) :
    ∫ s, k (t - s) * ∫ r, k' (s - r) * f r = ∫ r, (∫ u, k (t - r - u) * k' u) * f r := by
  have H : Integrable (fun p : ℝ × ℝ => k (t - p.1) * (f p.2 * k' (p.1 - p.2))) (volume.prod volume) := by
    have h1 := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk' (μ := volume) (ν := volume)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    refine h1.bdd_mul (c := C) ?_ (ae_of_all _ fun p => ?_)
    · exact (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((quasiMeasurePreserving_sub_left_of_right_invariant volume t).comp Measure.quasiMeasurePreserving_fst))
    · rw [Real.norm_of_nonneg (hk0 _)]; exact hC _
  have hswap := integral_integral_swap (f := fun s r => k (t - s) * (f r * k' (s - r))) H
  calc ∫ s, k (t - s) * ∫ r, k' (s - r) * f r = ∫ s, ∫ r, k (t - s) * (f r * k' (s - r)) := by
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        simp only [← integral_const_mul, mul_comm (f _)]
    _ = ∫ r, ∫ s, k (t - s) * (f r * k' (s - r)) := hswap
    _ = ∫ r, (∫ u, k (t - r - u) * k' u) * f r := by
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        simp only []
        rw [← integral_mul_const, ← integral_sub_right_eq_self (fun u => k (t - r - u) * k' u * f r) r]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        simp only []
        rw [show t - r - (s - r) = t - s by ring]
        ring

/-- If `J` is not zero at almost every time after `τ`, some of these infections infect others. -/
theorem exists_conv_pos {k J : ℝ → ℝ} {M τ : ℝ} (hk : Integrable k) (h0 : ∀ u < 0, k u = 0) (hk0 : ∀ u, 0 ≤ k u)
    (hpos : 0 < ∫ u, k u) (hJm : Measurable J) (hJb : ∀ t, |J t| ≤ M) (hJ0 : ∀ t, τ ≤ t → 0 ≤ J t)
    (hne : ¬ ∀ᵐ t ∂volume.restrict (Ioi τ), J t = 0) : ∃ p > τ, 0 < ∫ s in τ..p, k (p - s) * J s := by
  by_contra! hno
  refine hne ?_
  have hM : 0 ≤ M := (abs_nonneg _).trans (hJb 0)
  have h3 : Ioi τ = ⋃ m : ℕ, Ioc τ (τ + m) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun ht => (exists_nat_ge (t - τ)).imp fun m hm => ⟨ht, by linarith⟩, fun ⟨m, h⟩ => h.1⟩
  rw [h3, ae_restrict_iUnion_iff]
  intro m
  have hm : τ ≤ τ + m := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hJi : IntegrableOn J (Ioc τ (τ + m)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).1
    (intervalIntegrable_of_bounded hJm hm fun t _ => hJb t)
  set f := (Ioc τ (τ + m)).indicator J with hf
  have hfi : Integrable f := (integrable_indicator_iff measurableSet_Ioc).2 hJi
  have hf0 : ∀ s, 0 ≤ f s := indicator_nonneg fun s hs => hJ0 s hs.1.le
  have hfb : ∀ s, |f s| ≤ M := fun s => by
    by_cases hs : s ∈ Ioc τ (τ + m)
    · rw [hf, indicator_of_mem hs]; exact hJb s
    · rw [hf, indicator_of_notMem hs, abs_zero]; exact hM
  have hconv : ∀ t, ∫ s, k (t - s) * f s = 0 := fun t => by
    refine le_antisymm ?_ (integral_nonneg fun s => mul_nonneg (hk0 _) (hf0 s))
    rcases le_or_gt t τ with ht | ht
    · refine le_of_eq (integral_eq_zero_of_ae (ae_of_all _ fun s => ?_))
      by_cases hs : s ∈ Ioc τ (τ + m)
      · simp [h0 (t - s) (by linarith [hs.1])]
      · simp [hf, indicator_of_notMem hs]
    · rw [← interval_eq_integral ht.le fun s hs => ?_]
      · refine le_trans (intervalIntegral.integral_mono_on ht.le
          (conv_integrable hk hfi.aestronglyMeasurable hfb t).intervalIntegrable
          (conv_integrable hk hJm.aestronglyMeasurable hJb t).intervalIntegrable fun s hs => ?_) (hno t ht)
        by_cases hs' : s ∈ Ioc τ (τ + m)
        · rw [hf, indicator_of_mem hs']
        · rw [hf, indicator_of_notMem hs', mul_zero]
          exact mul_nonneg (hk0 _) (hJ0 s hs.1)
      · by_cases hs' : s ∈ Ioc τ (τ + m)
        · rw [h0 (t - s) (by by_contra! h; exact hs ⟨hs'.1, by linarith⟩), zero_mul]
        · rw [hf, indicator_of_notMem hs', mul_zero]
  have h4 := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hfi hk (μ := volume) (ν := volume)
  simp only [convolution_def, ContinuousLinearMap.mul_apply'] at h4
  have h5 : ∫ x, ∫ t, f t * k (x - t) = 0 := by simp only [mul_comm (f _), hconv, integral_zero]
  rw [h5] at h4
  have h6 : ∫ s, f s = 0 := (mul_eq_zero.1 h4.symm).resolve_right hpos.ne'
  rw [hf, integral_indicator measurableSet_Ioc] at h6
  exact (setIntegral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hJ0 s hs.1.le) hJi).1 h6

/-- From time `τ` on, `B` is at least a positive multiple of the convolution of `A` with some infectivity. -/
def Feeds (τ : ℝ) (A B : ℝ → ℝ) : Prop :=
  ∃ k : ℝ → ℝ, ∃ C q : ℝ, 0 < q ∧ Integrable k ∧ (∀ u < 0, k u = 0) ∧ (∀ u, 0 ≤ k u) ∧ (∀ u, k u ≤ C) ∧
    0 < ∫ u, k u ∧ ∀ t, τ ≤ t → q * ∫ s in τ..t, k (t - s) * A s ≤ B t

theorem Feeds.trans {τ M : ℝ} {A B D : ℝ → ℝ} (h1 : Feeds τ A B) (h2 : Feeds τ B D) (hA : Continuous A)
    (hA0 : ∀ s, 0 ≤ A s) (hAM : ∀ s, A s ≤ M) (hB : Continuous B) (hB0 : ∀ s, 0 ≤ B s) (hBM : ∀ s, B s ≤ M) :
    Feeds τ A D := by
  obtain ⟨k', C', q', hq', hk', h0', hk0', hC', hpos', h1⟩ := h1
  obtain ⟨k, C, q, hq, hk, h0, hk0, hC, hpos, h2⟩ := h2
  have hM : 0 ≤ M := (hA0 0).trans (hAM 0)
  have hC0 : 0 ≤ C := (hk0 0).trans (hC 0)
  have hKi := hk'.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk (μ := volume)
  have hKe : ∀ x, (convolution k' k (ContinuousLinearMap.mul ℝ ℝ) volume) x = ∫ u, k (x - u) * k' u := fun x => by
    simp only [convolution_def, ContinuousLinearMap.mul_apply', mul_comm]
  have hint := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hk' hk (μ := volume) (ν := volume)
  simp only [ContinuousLinearMap.mul_apply'] at hint
  simp only [hKe] at hint
  refine ⟨fun x => ∫ u, k (x - u) * k' u, C * ∫ u, k' u, q * q', mul_pos hq hq', hKi.congr (ae_of_all _ hKe),
    fun x hx => integral_eq_zero_of_ae (ae_of_all _ fun u => ?_),
    fun x => integral_nonneg fun u => mul_nonneg (hk0 _) (hk0' _), fun x => ?_, ?_, fun t ht => ?_⟩
  · rcases lt_or_ge u 0 with h | h
    · simp [h0' u h]
    · simp [h0 (x - u) (by linarith)]
  · rw [← integral_const_mul]
    refine integral_mono (conv_integrable (M := C') hk hk'.aestronglyMeasurable (fun u => ?_) x) (hk'.const_mul C)
      fun u => mul_le_mul_of_nonneg_right (hC _) (hk0' u)
    rw [abs_of_nonneg (hk0' u)]; exact hC' u
  · rw [hint]; exact mul_pos hpos' hpos
  · set f := (Ioc τ t).indicator A with hf
    have hfi : Integrable f := (integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 (hA.intervalIntegrable _ _))
    have e1 : ∫ r in τ..t, (∫ u, k (t - r - u) * k' u) * A r = ∫ r, (∫ u, k (t - r - u) * k' u) * f r := by
      rw [← interval_eq_integral ht fun r hr => by rw [hf, indicator_of_notMem hr, mul_zero]]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
      rw [uIoc_of_le ht] at hr
      rw [hf, indicator_of_mem hr]
    have e2 : ∀ s ∈ Icc τ t, ∫ r, k' (s - r) * f r = ∫ r in τ..s, k' (s - r) * A r := fun s hs => by
      rw [← interval_eq_integral hs.1 fun r hr => ?_]
      · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
        rw [uIoc_of_le hs.1] at hr
        rw [hf, indicator_of_mem (show r ∈ Ioc τ t from ⟨hr.1, hr.2.trans hs.2⟩)]
      · by_cases hr' : r ∈ Ioc τ t
        · rw [h0' (s - r) (by by_contra! h; exact hr ⟨hr'.1, by linarith⟩), zero_mul]
        · rw [hf, indicator_of_notMem hr', mul_zero]
    have e3 : ∫ s in τ..t, k (t - s) * ∫ r, k' (s - r) * f r = ∫ s, k (t - s) * ∫ r, k' (s - r) * f r := by
      refine interval_eq_integral ht fun s hs => ?_
      rcases le_or_gt s τ with h | h
      · have : ∫ r, k' (s - r) * f r = 0 := integral_eq_zero_of_ae (ae_of_all _ fun r => by
          by_cases hr' : r ∈ Ioc τ t
          · simp [h0' (s - r) (by linarith [hr'.1])]
          · simp [hf, indicator_of_notMem hr'])
        rw [this, mul_zero]
      · rw [h0 (t - s) (by by_contra! h'; exact hs ⟨h, by linarith⟩), zero_mul]
    have hfM : ∀ s, |f s| ≤ M := fun s => by
      by_cases hs : s ∈ Ioc τ t
      · rw [hf, indicator_of_mem hs, abs_of_nonneg (hA0 s)]; exact hAM s
      · rw [hf, indicator_of_notMem hs, abs_zero]; exact hM
    have hg : Continuous fun s => ∫ r, k' (s - r) * f r :=
      (uniformContinuous_conv hk' hfi.aestronglyMeasurable hfM).continuous
    rw [e1, ← conv_conv hk hk0 hC hk' hfi t, ← e3]
    refine le_trans ?_ (h2 t ht)
    rw [mul_assoc, ← intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht ?_
      (conv_integrable hk hB.aestronglyMeasurable (M := M) (fun s => by rw [abs_of_nonneg (hB0 s)]; exact hBM s)
        t).intervalIntegrable fun s hs => ?_) hq.le
    · exact ((hk.comp_sub_left t).intervalIntegrable.mul_continuousOn hg.continuousOn).const_mul q'
    · rw [e2 s hs]
      have := mul_le_mul_of_nonneg_left (h1 s hs.1) (hk0 (t - s))
      linarith

/-- Whoever is fed by something positive becomes positive. -/
theorem Feeds.exists_pos {τ M p : ℝ} {A B : ℝ → ℝ} (h : Feeds τ A B) (hA : Continuous A) (hA0 : ∀ s, 0 ≤ A s)
    (hAM : ∀ s, A s ≤ M) (hp : τ < p) (hAp : 0 < A p) : ∃ p' > τ, 0 < B p' := by
  obtain ⟨k, C, q, hq, hk, h0, hk0, hC, hpos, h⟩ := h
  obtain ⟨p', hp', h1⟩ := exists_conv_pos (J := A) (M := M) (τ := τ) hk h0 hk0 hpos hA.measurable
    (fun s => by rw [abs_of_nonneg (hA0 s)]; exact hAM s) (fun s _ => hA0 s) fun hz => by
      have h2 : ∀ᵐ t, t ∈ Ioi τ → A t = 0 := (ae_restrict_iff' measurableSet_Ioi).1 hz
      have h3 : 0 < volume (Ioi τ ∩ A ⁻¹' Ioi 0) :=
        (isOpen_Ioi.inter (isOpen_Ioi.preimage hA)).measure_pos volume ⟨p, hp, hAp⟩
      refine h3.ne' (measure_mono_null (fun t ht => ?_) h2)
      exact fun h4 => (show 0 < A t from ht.2).ne' (h4 ht.1)
  exact ⟨p', hp', (mul_pos hq h1).trans_le (h p' hp'.le)⟩

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_pos_le {n : ℕ} {f : Fin n → ℝ} (h : ∀ i, 0 < f i) : ∃ ε > 0, ∀ i, ε ≤ f i := by
  have h0 : ∀ i, 0 ≤ 1 / f i := fun i => (one_div_pos.2 (h i)).le
  have hK : 0 < 1 + ∑ i, 1 / f i := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => h0 i)
  refine ⟨1 / (1 + ∑ i, 1 / f i), one_div_pos.2 hK, fun i => (one_div_le (h i) hK).1 ?_⟩
  linarith [Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)]

variable {n : ℕ}

/-- The force of infection in city `i` by those infected after time `0`, for all times. -/
noncomputable def Net.inflow (N : Net (Fin n)) (J : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ j, ∫ s, (N.link i j).past (t - s) * (Ioi 0).indicator (J j) s

namespace Regular

variable {N : Net (Fin n)} {A : Start (Fin n)} {y z F J : Fin n → ℝ → ℝ} {M C κ : ℝ}

theorem inflow_props (R : Regular N A y z F J M) (H : ∀ i j, (N.link i j).Decay C κ) (hA : ∀ i, (A i).Valid)
    (i : Fin n) : UniformContinuous (N.inflow J i) ∧ (∀ t, 0 ≤ N.inflow J i t) ∧ (∀ t, N.inflow J i t ≤ M) ∧
      (∀ t, 0 ≤ t → F i t = (A i).F₀ t + N.inflow J i t) ∧
      ∀ j t, 0 ≤ t → ∫ s in 0..t, (N.link i j).past (t - s) * J j s ≤ N.inflow J i t := by
  have hJ0 : ∀ j t, 0 ≤ t → 0 ≤ J j t := fun j t ht => (R.city j).J_nonneg ht
  have hM : 0 ≤ M := (R.city i).M_nonneg
  have h1 : ∀ j t, 0 ≤ t → ∫ s, (N.link i j).past (t - s) * (Ioi 0).indicator (J j) s =
      ∫ s in 0..t, (N.link i j).past (t - s) * J j s := fun j t ht => (conv_eq (H i j).neg (J j) ht).symm
  have h0 : ∀ j t, 0 ≤ ∫ s, (N.link i j).past (t - s) * (Ioi 0).indicator (J j) s := fun j t =>
    integral_nonneg fun s => mul_nonneg ((H i j).nonneg _) (indicator_nonneg (fun s hs => hJ0 j s (le_of_lt hs)) s)
  have h2 : ∀ t, 0 ≤ t → F i t = (A i).F₀ t + N.inflow J i t := fun t ht => by
    rw [R.F_eq i t ht, Net.inflow]
    simp only [h1 _ t ht]
  refine ⟨?_, fun t => Finset.sum_nonneg fun j _ => h0 j t, fun t => ?_, h2, fun j t ht => ?_⟩
  · unfold Net.inflow
    refine Finset.uniformContinuous_sum _ fun j _ => uniformContinuous_conv (H i j).integrable
      ((R.city j).J_meas.indicator measurableSet_Ioi).aestronglyMeasurable (M := M) fun s => ?_
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs]; exact (R.city j).J_bound s
    · rw [indicator_of_notMem hs, abs_zero]; exact hM
  · rcases le_or_gt 0 t with ht | ht
    · linarith [h2 t ht, (hA i).F₀_nonneg t ht, (R.city i).F_le t ht]
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ => integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)) hM
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · have h3 : (0 : ℝ) < s := hs
        simp [(H i j).neg (t - s) (by linarith)]
      · simp [indicator_of_notMem hs]
  · rw [← h1 j t ht]
    exact Finset.single_le_sum (fun j _ => h0 j t) (Finset.mem_univ j)

/-- In every city the infection is present from some time on, and decays at most exponentially. -/
theorem spread (R : Regular N A y z F J M) (hN : N.Valid) (hA : ∀ i, (A i).Valid) (hK : N.nextGen.IsIrreducible)
    (hI : ∃ i, (A i).Infected) : ∃ t₁ > 0, ∃ C₁ C₂ : ℝ, ∀ i t, t₁ ≤ t → 0 < 1 - y i t - z i t ∧ 0 < z i t ∧
      0 < F i t ∧ -Real.log (J i t) ≤ C₁ + C₂ * t := by
  obtain ⟨C, κ, hC, hκ, H⟩ := hN.exists_decay
  have hV := fun i => R.inflow_props H hA i
  have hJ0 : ∀ j t, 0 ≤ t → 0 ≤ J j t := fun j t ht => (R.city j).J_nonneg ht
  have hint : ∀ i j, ∫ u, (N.link i j).past u = N.nextGen i j := fun i j => (H i j).integral_eq
  let _ := Matrix.toQuiver N.nextGen
  -- the infection reaches some city by an infection after time `0`
  obtain ⟨i₁, p, hp, hVp⟩ : ∃ i₁, ∃ p > 0, 0 < N.inflow J i₁ p := by
    obtain ⟨i₀, hi₀⟩ := hI
    have hne : ¬ ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), J i₀ t = 0 := fun hz => hi₀ (by
      filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with t ht1 ht2
      have ht0 : 0 < t := ht2
      obtain ⟨s₀, hs₀, hS⟩ := (R.city i₀).exists_S_lower (hN.city i₀) ht0
      have h8 : (1 - y i₀ t - z i₀ t) * F i₀ t = 0 := by rw [← (R.city i₀).J_eq t ht0.le]; exact ht1
      have h9 : F i₀ t = 0 := (mul_eq_zero.1 h8).resolve_left (hs₀.trans_le (hS t le_rfl)).ne'
      linarith [(hV i₀).2.2.2.1 t ht0.le, (hV i₀).2.1 t, (hA i₀).F₀_nonneg t ht0.le])
    obtain ⟨i₁, hi₁⟩ : ∃ i₁, 0 < N.nextGen i₁ i₀ := by
      obtain ⟨q, hq⟩ := hK.connected i₀ i₀
      cases q with
      | nil => exact absurd hq (lt_irrefl 0)
      | cons _ a => exact ⟨_, a.down⟩
    obtain ⟨p, hp, h1⟩ := exists_conv_pos (H i₁ i₀).integrable (H i₁ i₀).neg (H i₁ i₀).nonneg
      (by rw [hint]; exact hi₁) (R.city i₀).J_meas (R.city i₀).J_bound (hJ0 i₀) hne
    exact ⟨i₁, p, hp, h1.trans_le ((hV i₁).2.2.2.2 i₀ p hp.le)⟩
  set τ := p / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  choose s₁ hs₁ hS₁ using fun i => (R.city i).exists_S_lower (hN.city i) hτ0
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_pos_le hs₁
  have hS : ∀ i t, τ ≤ t → s₀ ≤ 1 - y i t - z i t := fun i t ht => (hs₀' i).trans (hS₁ i t ht)
  have hVF : ∀ i t, 0 ≤ t → N.inflow J i t ≤ F i t := fun i t ht => by
    linarith [(hV i).2.2.2.1 t ht, (hA i).F₀_nonneg t ht]
  have hJV : ∀ i t, τ ≤ t → s₀ * N.inflow J i t ≤ J i t := fun i t ht => by
    have ht0 : 0 ≤ t := by linarith
    rw [(R.city i).J_eq t ht0]
    exact mul_le_mul (hS i t ht) (hVF i t ht0) ((hV i).2.1 t) ((R.city i).S_nonneg t ht0)
  have hedge : ∀ i j, 0 < N.nextGen i j → Feeds τ (N.inflow J j) (N.inflow J i) := fun i j hij => by
    refine ⟨(N.link i j).past, C, s₀, hs₀, (H i j).integrable, (H i j).neg, (H i j).nonneg, (H i j).le,
      by rw [hint]; exact hij, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := by linarith
    refine le_trans ?_ ((hV i).2.2.2.2 j t ht0)
    have i1 : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable (fun s => (N.link i j).past (t - s) * J j s) volume a b :=
      fun hab => past_mul_integrable (H i j) (R.city j).J_meas hab fun s _ => (R.city j).J_bound s
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1 hτ0.le) (i1 ht), ← intervalIntegral.integral_const_mul]
    have h1 : 0 ≤ ∫ s in 0..τ, (N.link i j).past (t - s) * J j s :=
      intervalIntegral.integral_nonneg hτ0.le fun s hs => mul_nonneg ((H i j).nonneg _) (hJ0 j s hs.1)
    have h2 : ∫ s in τ..t, s₀ * ((N.link i j).past (t - s) * N.inflow J j s) ≤
        ∫ s in τ..t, (N.link i j).past (t - s) * J j s := by
      refine intervalIntegral.integral_mono_on ht ((past_mul_integrable (H i j) (hV j).1.continuous.measurable ht
        fun s _ => by rw [abs_of_nonneg ((hV j).2.1 s)]; exact (hV j).2.2.1 s).const_mul s₀) (i1 ht) fun s hs => ?_
      have := mul_le_mul_of_nonneg_left (hJV j s hs.1) ((H i j).nonneg (t - s))
      linarith
    linarith
  have hpath : ∀ i j (q : Quiver.Path i j), 0 < q.length → Feeds τ (N.inflow J j) (N.inflow J i) := by
    intro i j q
    induction q with
    | nil => exact fun h => absurd h (lt_irrefl 0)
    | @cons b c q a ih =>
      intro _
      rcases Nat.eq_zero_or_pos q.length with h | h
      · obtain rfl := Quiver.Path.eq_of_length_zero q h
        exact hedge _ _ a.down
      · exact (hedge _ _ a.down).trans (ih h) (hV c).1.continuous (hV c).2.1 (hV c).2.2.1 (hV b).1.continuous
          (hV b).2.1 (hV b).2.2.1
  have hall : ∀ i j, Feeds τ (N.inflow J j) (N.inflow J i) := fun i j => by
    obtain ⟨q, hq⟩ := hK.connected i j
    exact hpath i j q hq
  have hcity : ∀ i, ∃ t₁ ≥ τ, ∃ C₁ C₂ : ℝ, ∀ t, t₁ ≤ t → 0 < N.inflow J i t ∧ -Real.log (N.inflow J i t) ≤ C₁ + C₂ * t := by
    intro i
    obtain ⟨p', hp', h1⟩ := (hall i i₁).exists_pos (hV i₁).1.continuous (hV i₁).2.1 (hV i₁).2.2.1
      (show τ < p by linarith) hVp
    obtain ⟨k, C', q, hq, hk, h0, hk0, hC', hpos, h⟩ := hall i i
    exact InfectionAge.spread hk h0 hk0 hC' hpos hq (hV i).1.continuous (hV i).2.1 (hV i).2.2.1 h hp' h1
  choose t₁ ht₁ C₁ C₂ hlog using hcity
  have hsum : ∀ i, t₁ i ≤ ∑ i, t₁ i := fun i =>
    Finset.single_le_sum (fun i _ => hτ0.le.trans (ht₁ i)) (Finset.mem_univ i)
  have hsum0 : 0 ≤ ∑ i, t₁ i := Finset.sum_nonneg fun i _ => hτ0.le.trans (ht₁ i)
  have hyp : ∀ i t, ∑ i, t₁ i < t → 0 < y i t := fun i t ht => by
    refine pos_of_source (((R.city i).dy t (by linarith)).mono hsum0 ht.le le_rfl) ht
      (add_pos_of_pos_of_nonneg (hN i i).c_pos (hN i i).m_nonneg)
      ((hV i).1.continuous.const_mul s₀).continuousOn
      (fun s hs => mul_pos hs₀ (hlog i s ((hsum i).trans hs.1)).1) (fun s hs => ?_) ((R.city i).y_nonneg _ hsum0)
    exact sub_le_sub_right (hJV i s ((ht₁ i).trans ((hsum i).trans hs.1.le))) _
  refine ⟨∑ i, t₁ i + 1, by linarith, -Real.log s₀ + ∑ i, |C₁ i|, ∑ i, |C₂ i|, fun i t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t₁ i ≤ t := by linarith [hsum i]
  have ht2 : τ ≤ t := (ht₁ i).trans ht1
  obtain ⟨h1, h2⟩ := hlog i t ht1
  refine ⟨hs₀.trans_le (hS i t ht2), ?_, h1.trans_le (hVF i t ht0), ?_⟩
  · have h3 : ∑ i, t₁ i < (∑ i, t₁ i + t) / 2 := by linarith
    exact pos_of_source (((R.city i).dz t ht0).mono (c := (∑ i, t₁ i + t) / 2) (by linarith) (by linarith) le_rfl)
      (by linarith) (add_pos_of_pos_of_nonneg (hN i i).d_pos (hN i i).m_nonneg)
      ((R.city i).y_cont.const_mul (N.c i)).continuousOn
      (fun s hs => mul_pos (hN i i).c_pos (hyp i s (h3.trans_le hs.1))) (fun s _ => le_rfl)
      ((R.city i).z_nonneg _ (by linarith))
  · have h3 := Real.log_le_log (mul_pos hs₀ h1) (hJV i t ht2)
    rw [Real.log_mul hs₀.ne' h1.ne'] at h3
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C₁ i)) (Finset.mem_univ i))
    have h5 := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C₂ i)) (Finset.mem_univ i))) ht0
    linarith

end Regular

end SIRS.InfectionNetwork
