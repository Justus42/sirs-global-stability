module

public import SIRS.InfectionNetwork.Main
public import SIRS.InfectionResponse.Response

@[expose] public section

/-!
# Every start has exactly one course, with responses

As in `SIRS/InfectionNetwork/Existence.lean`, with `g i (F i)` in the place of `F i` in the equations of city `i`. Every city is a
course for one population whose people infect nobody, with the whole force `ext (N.g i) (F i t)` coming from outside. The
new estimate is that `g i` is Lipschitz with constant `r i`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionResponse

open SIRS.AgeStructure SIRS.InfectionAge

variable {n : ℕ} {N : Net (Fin n)} {A : InfectionNetwork.Start (Fin n)}

/-- A course that is regular on the whole real line. -/
structure Regular (N : Net (Fin n)) (A : InfectionNetwork.Start (Fin n)) (y z F J : Fin n → ℝ → ℝ) (M : ℝ) : Prop where
  city : ∀ i, InfectionAge.Regular (N.net.city i) ⟨(A i).y₀, (A i).z₀, fun t => ext (N.g i) (F i t)⟩ (y i) (z i)
    (fun t => ext (N.g i) (F i t)) (J i) M
  F_meas : ∀ i, Measurable (F i)
  F_nonneg : ∀ i t, 0 ≤ t → 0 ≤ F i t
  F_le : ∀ i t, 0 ≤ t → F i t ≤ M
  F_eq : ∀ i t, 0 ≤ t → F i t = (A i).F₀ t + ∑ j, ∫ s in 0..t, (N.net.link i j).past (t - s) * J j s

/-- The regular course is a course. -/
theorem Regular.course {y z F J : Fin n → ℝ → ℝ} {M : ℝ} (R : Regular N A y z F J M) (hN : N.Valid) :
    IsCourse N A y z F := by
  obtain ⟨C, κ, -, -, H⟩ := hN.net.exists_decay
  refine ⟨fun i => (R.city i).course.y_continuous, fun i => (R.city i).course.z_continuous, R.F_meas, R.F_nonneg,
    fun i T => ⟨M, fun t ht => R.F_le i t ht.1⟩, fun i t ht => ?_, fun i => (R.city i).course.z_eq, fun i t ht => ?_⟩
  · refine ((R.city i).course.y_eq t ht).trans (congrArg _ (intervalIntegral.integral_congr fun s hs => ?_))
    rw [uIcc_of_le ht] at hs
    simp only [ext_eq (R.F_nonneg i s hs.1)]
    rfl
  · rw [R.F_eq i t ht]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(H i j).past_integral _ ht]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [(R.city j).J_eq s hs.1, ext_eq (R.F_nonneg j s hs.1)]

theorem exists_regular (hN : N.Valid) (hA : ∀ i, (A i).Valid) :
    ∃ y z F J : Fin n → ℝ → ℝ, ∃ M, Regular N A y z F J M := by
  obtain ⟨C, κ, hC, hκ, H⟩ := hN.net.exists_decay
  choose C₀ hC₀ using fun i => (hA i).F₀_bounded
  have hc : ∀ i, 0 < N.net.c i := fun i => (hN.net i i).c_pos
  have hd : ∀ i, 0 < N.net.d i := fun i => (hN.net i i).d_pos
  have hm : ∀ i, 0 ≤ N.net.m i := fun i => (hN.net i i).m_nonneg
  have hα0 : ∀ i, 0 < N.net.c i + N.net.m i := fun i => add_pos_of_pos_of_nonneg (hc i) (hm i)
  have hβ0 : ∀ i, 0 < N.net.d i + N.net.m i := fun i => add_pos_of_pos_of_nonneg (hd i) (hm i)
  have hb0 : ∀ i, 0 ≤ C * (1 + (N.net.c i + N.net.m i) / κ) := fun i => by have := hα0 i; positivity
  have hr0 : ∀ i, 0 ≤ N.r i := fun i => (hN.response i).slope_pos.le
  have hrs : ∀ i, N.r i ≤ ∑ i, N.r i := fun i => Finset.single_le_sum (fun i _ => hr0 i) (Finset.mem_univ i)
  have hrs0 : 0 ≤ ∑ i, N.r i := Finset.sum_nonneg fun i _ => hr0 i
  -- `M₀` bounds the forces of infection, `M` also the rates at which people are infected
  set M₀ := ∑ i, |C₀ i| + ∑ i, C * (1 + (N.net.c i + N.net.m i) / κ) with hM₀
  have hM₀0 : 0 ≤ M₀ := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun i _ => hb0 i)
  set M := M₀ + (∑ i, N.r i) * M₀ with hM
  have hM0 : 0 ≤ M := by positivity
  have hM₀M : M₀ ≤ M := le_add_of_nonneg_right (by positivity)
  have hext : ∀ i x, 0 ≤ x → x ≤ M₀ → 0 ≤ ext (N.g i) x ∧ ext (N.g i) x ≤ M := fun i x h0 h1 => by
    refine ⟨(hN.response i).ext_nonneg x, ?_⟩
    rw [ext_eq h0]
    refine ((hN.response i).le_slope h0).trans ?_
    have := mul_le_mul (hrs i) h1 h0 hrs0
    linarith
  let Y : Fin n → (ℝ → ℝ) → ℝ → ℝ := fun i J => relax (N.net.c i + N.net.m i) (A i).y₀ J
  let Z : Fin n → (ℝ → ℝ) → ℝ → ℝ := fun i J => relax (N.net.d i + N.net.m i) (A i).z₀ fun t => N.net.c i * Y i J t
  let V : Fin n → Fin n → (ℝ → ℝ) → ℝ → ℝ := fun i j J t => ∫ s, (N.net.link i j).past (t - s) * (Ioi 0).indicator J s
  let G : (ℝ → Fin n → ℝ) → Fin n → ℝ → ℝ := fun J i t => (A i).F₀ t + ∑ j, V i j (fun s => J s j) t
  let Ψ : (ℝ → Fin n → ℝ) → ℝ → Fin n → ℝ := fun J t i =>
    clip 1 (1 - Y i (fun s => J s i) t - Z i (fun s => J s i) t) * ext (N.g i) (clip M₀ (G J i t))
  have hJm : ∀ {J : ℝ → Fin n → ℝ}, Measurable J → ∀ i, Measurable fun s => J s i := fun hJ i =>
    measurable_pi_iff.1 hJ i
  have hJb : ∀ {J : ℝ → Fin n → ℝ}, (∀ t, ‖J t‖ ≤ M) → ∀ i t, ‖J t i‖ ≤ M := fun hb i t =>
    (norm_le_pi_norm _ i).trans (hb t)
  have hii : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → ∀ a b, IntervalIntegrable J volume a b := by
    intro J hJ hb a b
    rcases le_total a b with h | h
    · exact intervalIntegrable_of_bounded hJ h fun t _ => hb t
    · exact (intervalIntegrable_of_bounded hJ h fun t _ => hb t).symm
  have hYc : ∀ i, ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (Y i J) := fun i _ hJ hb =>
    relax_continuous (hii hJ hb)
  have hZc : ∀ i, ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (Z i J) := fun i _ hJ hb =>
    relax_continuous fun a b => ((hYc i hJ hb).const_mul (N.net.c i)).intervalIntegrable a b
  have hVc : ∀ i j, ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (V i j J) := fun i j {J} hJ hb =>
    (uniformContinuous_conv (H i j).integrable (hJ.indicator measurableSet_Ioi).aestronglyMeasurable (M := M) fun s => by
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hs]; exact hb s
      · rw [indicator_of_notMem hs, abs_zero]; exact hM0).continuous
  have hVe : ∀ i j (J : ℝ → ℝ) {t : ℝ}, 0 ≤ t → V i j J t = ∫ s in 0..t, (N.net.link i j).past (t - s) * J s :=
    fun i j J t ht => (conv_eq (H i j).neg J ht).symm
  have hGm : ∀ {J : ℝ → Fin n → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → ∀ i, Measurable (G J i) := fun hJ hb i =>
    (hA i).F₀_measurable.add (Finset.measurable_fun_sum _ fun j _ => (hVc i j (hJm hJ j) (hJb hb j)).measurable)
  have hclip : ∀ M' : ℝ, Continuous (clip M') := fun M' => by unfold clip; fun_prop
  -- the difference of two courses
  set L := ∑ i, M * (1 + N.net.c i / (N.net.d i + N.net.m i)) + (∑ i, N.r i) * ∑ _i : Fin n, C with hL
  have hq0 : ∀ i, 0 ≤ M * (1 + N.net.c i / (N.net.d i + N.net.m i)) := fun i => by
    have := hc i; have := hβ0 i; positivity
  have hL0 : 0 ≤ L := add_nonneg (Finset.sum_nonneg fun i _ => hq0 i) (mul_nonneg hrs0 (Finset.sum_nonneg fun _ _ => hC))
  have hlip : ∀ J J' : ℝ → Fin n → ℝ, Measurable J → Measurable J' → (∀ t, ‖J t‖ ≤ M) → (∀ t, ‖J' t‖ ≤ M) →
      ∀ t, 0 ≤ t → ‖Ψ J t - Ψ J' t‖ ≤ L * ∫ s in 0..t, ‖J s - J' s‖ := by
    intro J J' hJ hJ' hb hb' t ht
    have hdi : ∀ a b, IntervalIntegrable (fun s => ‖J s - J' s‖) volume a b := fun a b => by
      rcases le_total a b with h | h
      · exact (intervalIntegrable_of_bounded (hJ.sub hJ') h (M := M + M) fun s _ =>
          (norm_sub_le _ _).trans (add_le_add (hb s) (hb' s))).norm
      · exact (intervalIntegrable_of_bounded (hJ.sub hJ') h (M := M + M) fun s _ =>
          (norm_sub_le _ _).trans (add_le_add (hb s) (hb' s))).norm.symm
    set I := ∫ s in 0..t, ‖J s - J' s‖ with hI
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
    have hcomp : ∀ i s, |J s i - J' s i| ≤ ‖J s - J' s‖ := fun i s => norm_le_pi_norm (J s - J' s) i
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL0 hI0)).2 fun i => ?_
    have h6 : |clip 1 (1 - Y i (fun s => J s i) t - Z i (fun s => J s i) t) -
        clip 1 (1 - Y i (fun s => J' s i) t - Z i (fun s => J' s i) t)| ≤ (1 + N.net.c i / (N.net.d i + N.net.m i)) * I := by
      refine (clip_lip _ _ _).trans (InfectionNetwork.relax_pair_sub_le ht (hα0 i) (hβ0 i) (hc i) (fun s hs => ?_)
        (fun s _ => hii (hJm hJ i) (hJb hb i) _ _) (fun s _ => hii (hJm hJ' i) (hJb hb' i) _ _)
        (((hYc i (hJm hJ i) (hJb hb i)).const_mul _).intervalIntegrable _ _)
        (((hYc i (hJm hJ' i) (hJb hb' i)).const_mul _).intervalIntegrable _ _))
      refine (intervalIntegral.integral_mono_on hs.1
        ((hii (hJm hJ i) (hJb hb i) _ _).sub (hii (hJm hJ' i) (hJb hb' i) _ _)).abs (hdi _ _) fun r _ => hcomp i r).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ => norm_nonneg _) (hdi _ _)
    have h3 : |G J i t - G J' i t| ≤ (∑ _i : Fin n, C) * I := by
      simp only [G]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [hVe i j _ ht, hVe i j _ ht, ← intervalIntegral.integral_sub
        (past_mul_integrable (H i j) (hJm hJ j) ht fun s _ => hJb hb j s)
        (past_mul_integrable (H i j) (hJm hJ' j) ht fun s _ => hJb hb' j s), hI,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le
        (f := fun s => (N.net.link i j).past (t - s) * J s j - (N.net.link i j).past (t - s) * J' s j) ht
        (ae_of_all _ fun s _ => ?_) ((hdi _ _).const_mul C)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((H i j).nonneg _)]
      exact mul_le_mul ((H i j).le _) (hcomp j s) (abs_nonneg _) hC
    have h4' := clip_mem hM₀0 (G J i t)
    have h4 := hext i _ h4'.1 h4'.2
    have h5 := clip_mem zero_le_one (1 - Y i (fun s => J' s i) t - Z i (fun s => J' s i) t)
    refine (abs_mul_sub_mul_le (M := M) (by rw [abs_of_nonneg h4.1]; exact h4.2)
      (by rw [abs_of_nonneg h5.1]; exact h5.2)).trans ?_
    have h7 : |ext (N.g i) (clip M₀ (G J i t)) - ext (N.g i) (clip M₀ (G J' i t))| ≤
        (∑ i, N.r i) * ((∑ _i : Fin n, C) * I) :=
      ((hN.response i).ext_lip _ _).trans (mul_le_mul (hrs i) ((clip_lip M₀ (G J i t) (G J' i t)).trans h3)
        (abs_nonneg _) hrs0)
    have h8 := mul_le_mul_of_nonneg_left h6 hM0
    have h9 := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hq0 i) (Finset.mem_univ i)) hI0
    rw [hL, add_mul]
    linarith
  obtain ⟨J, hJ, hb, hfix⟩ := exists_volterra (E := Fin n → ℝ) (Ψ := Ψ) (M := M) hL0
    (fun J hJ hb => measurable_pi_iff.2 fun i => (((hclip 1).measurable.comp
      ((continuous_const.sub (hYc i (hJm hJ i) (hJb hb i))).sub (hZc i (hJm hJ i) (hJb hb i))).measurable)).mul
        ((hN.response i).ext_measurable.comp ((hclip M₀).measurable.comp (hGm hJ hb i))))
    (fun J _ _ t => (pi_norm_le_iff_of_nonneg hM0).2 fun i => by
      have h4' := clip_mem hM₀0 (G J i t)
      have h4 := hext i _ h4'.1 h4'.2
      have h5 := clip_mem zero_le_one (1 - Y i (fun s => J s i) t - Z i (fun s => J s i) t)
      rw [Real.norm_of_nonneg (mul_nonneg h5.1 h4.1)]
      exact (mul_le_of_le_one_left h4.1 h5.2).trans h4.2) hlip hM0
  -- nothing was cut off
  have hfix' : ∀ i t, 0 ≤ t → J t i = clip 1 (1 - Y i (fun s => J s i) t - Z i (fun s => J s i) t) *
      ext (N.g i) (clip M₀ (G J i t)) :=
    fun i t ht => congrFun (hfix t ht) i
  have hJ0 : ∀ i t, 0 ≤ t → 0 ≤ J t i := fun i t ht => by
    rw [hfix' i t ht]; exact mul_nonneg (clip_mem zero_le_one _).1 ((hN.response i).ext_nonneg _)
  have hy0 : ∀ i t, 0 ≤ t → 0 ≤ Y i (fun s => J s i) t := fun i t ht =>
    relax_nonneg ht (hA i).y₀_nonneg fun s hs => hJ0 i s hs.1
  have hz0 : ∀ i t, 0 ≤ t → 0 ≤ Z i (fun s => J s i) t := fun i t ht =>
    relax_nonneg ht (hA i).z₀_nonneg fun s hs => mul_nonneg (hc i).le (hy0 i s hs.1)
  have hdy : ∀ i T, 0 ≤ T → AEDeriv (Y i fun s => J s i)
      (fun t => J t i - (N.net.c i + N.net.m i) * Y i (fun s => J s i) t) 0 T := fun i T hT =>
    relax_deriv hT (hii (hJm hJ i) (hJb hb i) _ _)
  have hdz : ∀ i T, 0 ≤ T → AEDeriv (Z i fun s => J s i)
      (fun t => N.net.c i * Y i (fun s => J s i) t - (N.net.d i + N.net.m i) * Z i (fun s => J s i) t) 0 T := fun i T hT =>
    relax_deriv hT (((hYc i (hJm hJ i) (hJb hb i)).const_mul (N.net.c i)).intervalIntegrable _ _)
  have hS0 : ∀ i t, 0 ≤ t → 0 ≤ 1 - Y i (fun s => J s i) t - Z i (fun s => J s i) t := fun i t ht => by
    have hdS := ((AEDeriv.const 1 0 t).sub (hdy i t ht)).sub (hdz i t ht)
    refine AEDeriv.nonneg_of_neg (f := fun t => 1 - Y i (fun s => J s i) t - Z i (fun s => J s i) t) hdS ht (K := 0)
      (ae_of_all _ fun s hs hneg => ?_) ?_
    · have h1 : J s i = 0 := by rw [hfix' i s hs.1.le, clip_neg hneg.le, zero_mul]
      have h2 := mul_nonneg (hm i) (hy0 i s hs.1.le)
      have h3 := mul_nonneg (hβ0 i).le (hz0 i s hs.1.le)
      rw [h1]
      linarith
    · simp only [Y, Z, relax_zero]; linarith [(hA i).sum_le_one]
  have hG : ∀ i t, 0 ≤ t → 0 ≤ G J i t ∧ G J i t ≤ M₀ := fun i t ht => by
    simp only [G, hVe i _ _ ht]
    refine ⟨add_nonneg ((hA i).F₀_nonneg t ht) (Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg ht
      fun s hs => mul_nonneg ((H i j).nonneg _) (hJ0 j s hs.1)), add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)⟩
    · exact ((hC₀ i t ht).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (C₀ i)) (Finset.mem_univ i))
    · exact force_bound (H i j) ht (hα0 j).le (hii (hJm hJ j) (hJb hb j) _ _) (fun s hs => hJ0 j s hs.1) (hdy j t ht)
        (fun s hs => ⟨hy0 j s hs.1, by linarith [hS0 j s hs.1, hz0 j s hs.1]⟩)
        (past_mul_integrable (H i j) (hJm hJ j) ht fun s _ => hJb hb j s)
  have hJeq : ∀ i t, 0 ≤ t → J t i = (1 - Y i (fun s => J s i) t - Z i (fun s => J s i) t) * ext (N.g i) (G J i t) := fun i t ht => by
    conv_lhs => rw [hfix' i t ht]
    rw [clip_eq (hS0 i t ht) (by linarith [hy0 i t ht, hz0 i t ht]), clip_eq (hG i t ht).1 (hG i t ht).2]
  refine ⟨fun i => Y i fun s => J s i, fun i => Z i fun s => J s i, fun i => G J i, fun i t => J t i, M, fun i =>
    ⟨⟨(hYc i (hJm hJ i) (hJb hb i)).continuousOn, (hZc i (hJm hJ i) (hJb hb i)).continuousOn, (hN.response i).ext_measurable.comp (hGm hJ hb i),
      fun T => ⟨M, fun t ht => by
        have h1 := hext i _ (hG i t ht.1).1 (hG i t ht.1).2
        simp only [abs_of_nonneg h1.1, h1.2]⟩, fun t ht => ?_,
      fun t ht => ?_, fun t _ => ?_⟩, hYc i (hJm hJ i) (hJb hb i), hZc i (hJm hJ i) (hJb hb i), hJm hJ i, hJb hb i,
      hJeq i, hy0 i, hz0 i, hS0 i, fun t ht => (hext i _ (hG i t ht).1 (hG i t ht).2).1,
      fun t ht => (hext i _ (hG i t ht).1 (hG i t ht).2).2, hdy i, hdz i⟩, hGm hJ hb, fun i t ht => (hG i t ht).1,
      fun i t ht => (hG i t ht).2.trans hM₀M, fun i t ht => ?_⟩
  · have h1 := (hdy i t ht).integral_eq ht
    have h2 : ∫ s in 0..t, ((1 - Y i (fun s => J s i) s - Z i (fun s => J s i) s) * ext (N.g i) (G J i s) -
        (N.net.c i + N.net.m i) * Y i (fun s => J s i) s) = ∫ s in 0..t, (J s i - (N.net.c i + N.net.m i) * Y i (fun s => J s i) s) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs
        simp only [hJeq i s hs.1]
    change _ = (A i).y₀ + ∫ s in 0..t, ((1 - Y i (fun s => J s i) s - Z i (fun s => J s i) s) * ext (N.g i) (G J i s) -
        (N.net.c i + N.net.m i) * Y i (fun s => J s i) s)
    rw [h2, h1]
    simp only [Y, relax_zero]; ring
  · change _ = (A i).z₀ + ∫ s in 0..t, (N.net.c i * Y i (fun s => J s i) s - (N.net.d i + N.net.m i) * Z i (fun s => J s i) s)
    rw [(hdz i t ht).integral_eq ht]
    simp only [Z, relax_zero]; ring
  · simp [InfectionAge.Params.kernel, InfectionNetwork.Net.city]
  · simp only [G, hVe i _ _ ht]

/-- The equations of a course in terms of `ext`. -/
theorem IsCourse.equations (hN : N.Valid) {y z F : Fin n → ℝ → ℝ} (h : IsCourse N A y z F) (i : Fin n) :
    (∀ t, 0 ≤ t → y i t = (A i).y₀ + ∫ s in 0..t, ((1 - y i s - z i s) * ext (N.g i) (F i s) -
      (N.net.c i + N.net.m i) * y i s)) ∧
    (∀ t, 0 ≤ t → F i t = (A i).F₀ t + ∑ j, ∫ s in 0..t, (N.net.link i j).kernel (t - s) *
      ((1 - y j s - z j s) * ext (N.g j) (F j s))) ∧
    Measurable (fun s => ext (N.g i) (F i s)) ∧ ∀ T, ∃ B, ∀ s ∈ Icc 0 T, |ext (N.g i) (F i s)| ≤ B := by
  refine ⟨fun t ht => (h.y_eq i t ht).trans (congrArg _ (intervalIntegral.integral_congr fun s hs => ?_)),
    fun t ht => (h.F_eq i t ht).trans (congrArg _ (Finset.sum_congr rfl fun j _ =>
      intervalIntegral.integral_congr fun s hs => ?_)), (hN.response i).ext_measurable.comp (h.F_measurable i),
    fun T => ?_⟩
  · rw [uIcc_of_le ht] at hs
    simp only [ext_eq (h.F_nonneg i s hs.1)]
  · rw [uIcc_of_le ht] at hs
    simp only [ext_eq (h.F_nonneg j s hs.1)]
  · obtain ⟨B, hB⟩ := h.F_bounded i T
    refine ⟨N.r i * B, fun s hs => ?_⟩
    have h0 := h.F_nonneg i s hs.1
    rw [abs_of_nonneg ((hN.response i).ext_nonneg _), ext_eq h0]
    exact ((hN.response i).le_slope h0).trans (mul_le_mul_of_nonneg_left (hB s hs) (hN.response i).slope_pos.le)

/-- Uniqueness. -/
theorem IsCourse.eqOn (hN : N.Valid) {y z F y' z' F' : Fin n → ℝ → ℝ} (h : IsCourse N A y z F)
    (h' : IsCourse N A y' z' F') (i : Fin n) :
    EqOn (y' i) (y i) (Ici 0) ∧ EqOn (z' i) (z i) (Ici 0) ∧ EqOn (F' i) (F i) (Ici 0) := by
  obtain ⟨C, κ, hC, hκ, H⟩ := hN.net.exists_decay
  have hc : ∀ i, 0 < N.net.c i := fun i => (hN.net i i).c_pos
  have hα0 : ∀ i, 0 < N.net.c i + N.net.m i := fun i => add_pos_of_pos_of_nonneg (hc i) (hN.net i i).m_nonneg
  have hβ0 : ∀ i, 0 < N.net.d i + N.net.m i := fun i => add_pos_of_pos_of_nonneg (hN.net i i).d_pos (hN.net i i).m_nonneg
  -- facts about one city of one course
  have key : ∀ {y z F : Fin n → ℝ → ℝ}, IsCourse N A y z F → ∀ i T, 0 ≤ T →
      IntervalIntegrable (fun s => (1 - y i s - z i s) * ext (N.g i) (F i s)) volume 0 T ∧
      y i T = relax (N.net.c i + N.net.m i) (A i).y₀ (fun s => (1 - y i s - z i s) * ext (N.g i) (F i s)) T ∧
      IntervalIntegrable (fun s => N.net.c i * y i s) volume 0 T ∧
      z i T = relax (N.net.d i + N.net.m i) (A i).z₀ (fun s => N.net.c i * y i s) T ∧
      ∃ B ≥ 0, ∀ s ∈ Icc 0 T, |1 - y i s - z i s| ≤ B := by
    intro y z F h i T hT
    have hsub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
    have hy := (h.y_continuous i).mono hsub
    have hz := (h.z_continuous i).mono hsub
    obtain ⟨hye, -, hFm, hFb⟩ := h.equations hN i
    obtain ⟨B, hB⟩ := hFb T
    have hF : IntervalIntegrable (fun s => ext (N.g i) (F i s)) volume 0 T := intervalIntegrable_of_bounded hFm hT hB
    have hJ : IntervalIntegrable (fun s => (1 - y i s - z i s) * ext (N.g i) (F i s)) volume 0 T :=
      hF.continuousOn_mul ((continuousOn_const.sub hy).sub hz)
    have hy1 : IntervalIntegrable (fun s => (N.net.c i + N.net.m i) * y i s) volume 0 T := (hy.intervalIntegrable).const_mul _
    have hy2 : IntervalIntegrable (fun s => N.net.c i * y i s) volume 0 T := (hy.intervalIntegrable).const_mul _
    have hz1 : IntervalIntegrable (fun s => (N.net.d i + N.net.m i) * z i s) volume 0 T := (hz.intervalIntegrable).const_mul _
    refine ⟨hJ, eq_relax hT hJ ?_ ?_, hy2, eq_relax hT hy2 ?_ ?_, ?_⟩
    · refine (((AEDeriv.const (A i).y₀ 0 T).add (AEDeriv.integral (hJ.sub hy1) hT)).congr_fun hT fun t ht =>
        (hye t ht.1).symm).congr_deriv fun t => by simp
    · simpa using hye 0 le_rfl
    · refine (((AEDeriv.const (A i).z₀ 0 T).add (AEDeriv.integral (hy2.sub hz1) hT)).congr_fun hT fun t ht =>
        (h.z_eq i t ht.1).symm).congr_deriv fun t => by simp
    · simpa using h.z_eq i 0 le_rfl
    · rw [uIcc_of_le hT] at hy hz
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_const (c := (1 : ℝ))).sub hy |>.sub hz)
      exact ⟨max B 0, le_max_right _ _, fun s hs => (hB s hs).trans (le_max_left _ _)⟩
  set w : Fin n → ℝ → ℝ := fun i t => |(1 - y i t - z i t) * ext (N.g i) (F i t) - (1 - y' i t - z' i t) * ext (N.g i) (F' i t)| with hw
  have hw0 : ∀ i t, 0 ≤ w i t := fun _ _ => abs_nonneg _
  have hzero : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T, ∑ i, w i t = 0 := by
    intro T hT
    choose B hB using fun i => (h.equations hN i).2.2.2 T
    choose B' hB'0 hB' using fun i => (key h' i T hT).2.2.2.2
    have hB0 : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (hB i 0 ⟨le_rfl, hT⟩)
    have hdi : ∀ i, IntervalIntegrable (w i) volume 0 T := fun i => ((key h i T hT).1.sub (key h' i T hT).1).abs
    have hdS : IntervalIntegrable (fun t => ∑ i, w i t) volume 0 T := by
      have := IntervalIntegrable.sum Finset.univ fun i _ => hdi i
      simpa only [Finset.sum_fn] using this
    refine fun t ht => eq_zero_of_le_integral (w := fun t => ∑ i, w i t)
      (L := ∑ i, ((1 + N.net.c i / (N.net.d i + N.net.m i)) * B i + B' i * (N.r i * C))) hdS (fun _ _ => Finset.sum_nonneg fun i _ => hw0 i _)
      (fun t ht => ?_) ht
    set I := ∫ s in 0..t, ∑ i, w i s with hI
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hdt : IntervalIntegrable (fun s => ∑ i, w i s) volume 0 t := hdS.mono_set hsub
    have hwi : ∀ i, ∫ s in 0..t, w i s ≤ I := fun i =>
      intervalIntegral.integral_mono_on ht.1 ((hdi i).mono_set hsub) hdt fun s _ =>
        Finset.single_le_sum (fun i _ => hw0 i s) (Finset.mem_univ i)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨j1, e1, i1, e2, -⟩ := key h i t ht.1
    obtain ⟨j2, e3, i2, e4, -⟩ := key h' i t ht.1
    have h4 : |(1 - y i t - z i t) - (1 - y' i t - z' i t)| ≤ (1 + N.net.c i / (N.net.d i + N.net.m i)) * I := by
      have r1 : EqOn (fun s => N.net.c i * y i s)
          (fun s => N.net.c i * relax (N.net.c i + N.net.m i) (A i).y₀ (fun s => (1 - y i s - z i s) * ext (N.g i) (F i s)) s) (Icc 0 t) :=
        fun s hs => by simp only [← (key h i s hs.1).2.1]
      have r2 : EqOn (fun s => N.net.c i * y' i s)
          (fun s => N.net.c i * relax (N.net.c i + N.net.m i) (A i).y₀ (fun s => (1 - y' i s - z' i s) * ext (N.g i) (F' i s)) s) (Icc 0 t) :=
        fun s hs => by simp only [← (key h' i s hs.1).2.1]
      have r3 : ∀ {f g : ℝ → ℝ}, EqOn f g (Icc 0 t) →
          relax (N.net.d i + N.net.m i) (A i).z₀ f t = relax (N.net.d i + N.net.m i) (A i).z₀ g t := fun e => by
        rw [relax, relax]
        congr 2
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1] at hs
        simp only [e hs]
      have r4 : ∀ {f g : ℝ → ℝ}, EqOn f g (Icc 0 t) → IntervalIntegrable f volume 0 t → IntervalIntegrable g volume 0 t :=
        fun e hf => hf.congr (by
          rw [uIoc_of_le ht.1]
          exact fun s hs => e (Ioc_subset_Icc_self hs))
      rw [e2, e4, r3 r1, r3 r2, e1, e3]
      refine InfectionNetwork.relax_pair_sub_le ht.1 (hα0 i) (hβ0 i) (hc i) (fun s hs => ?_) (fun s hs => (key h i s hs.1).1)
        (fun s hs => (key h' i s hs.1).1) (r4 r1 i1) (r4 r2 i2)
      exact (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ => abs_nonneg _)
        ((hdi i).mono_set hsub)).trans (hwi i)
    have hmul : ∀ j, ∀ {J : ℝ → ℝ}, IntervalIntegrable J volume 0 t →
        IntervalIntegrable (fun s => (N.net.link i j).past (t - s) * J s) volume 0 t := fun j J hJ => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hJ ⊢
      exact hJ.bdd_mul (c := C) ((H i j).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun s => by
          change ‖(N.net.link i j).past (t - s)‖ ≤ C
          rw [Real.norm_of_nonneg ((H i j).nonneg _)]; exact (H i j).le _)
    have h3 : |F i t - F' i t| ≤ C * I := by
      have e : C * I = ∑ j, ∫ s in 0..t, C * w j s := by
        rw [hI, intervalIntegral.integral_finsetSum fun j _ => (hdi j).mono_set hsub, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_const_mul _ _).symm
      rw [(h.equations hN i).2.1 t ht.1, (h'.equations hN i).2.1 t ht.1, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [(H i j).past_integral _ ht.1, (H i j).past_integral _ ht.1,
        ← intervalIntegral.integral_sub (hmul j (key h j t ht.1).1) (hmul j (key h' j t ht.1).1)]
      refine intervalIntegral.norm_integral_le_of_norm_le (f := fun s =>
        (N.net.link i j).past (t - s) * ((1 - y j s - z j s) * ext (N.g j) (F j s)) -
          (N.net.link i j).past (t - s) * ((1 - y' j s - z' j s) * ext (N.g j) (F' j s))) ht.1 (ae_of_all _ fun s _ => ?_)
        (((hdi j).mono_set hsub).const_mul C)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((H i j).nonneg _)]
      exact mul_le_mul_of_nonneg_right ((H i j).le _) (abs_nonneg _)
    have e : (1 - y i t - z i t) * ext (N.g i) (F i t) - (1 - y' i t - z' i t) * ext (N.g i) (F' i t) =
        ((1 - y i t - z i t) - (1 - y' i t - z' i t)) * ext (N.g i) (F i t) + (1 - y' i t - z' i t) *
          (ext (N.g i) (F i t) - ext (N.g i) (F' i t)) := by ring
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun _ _ => Finset.sum_nonneg fun i _ => hw0 i _
    have h3' : |ext (N.g i) (F i t) - ext (N.g i) (F' i t)| ≤ N.r i * (C * I) :=
      ((hN.response i).ext_lip _ _).trans (mul_le_mul_of_nonneg_left h3 (hN.response i).slope_pos.le)
    simp only [hw]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h5 : 0 ≤ (1 + N.net.c i / (N.net.d i + N.net.m i)) * I := (abs_nonneg _).trans h4
    calc _ ≤ (1 + N.net.c i / (N.net.d i + N.net.m i)) * I * B i + B' i * (N.r i * (C * I)) :=
          add_le_add (mul_le_mul h4 (hB i t ht) (abs_nonneg _) h5)
            (mul_le_mul (hB' i t ht) h3' (abs_nonneg _) (hB'0 i))
      _ = _ := by ring
  have hJJ : ∀ i t, 0 ≤ t → ∀ s ∈ uIcc 0 t, (1 - y' i s - z' i s) * ext (N.g i) (F' i s) = (1 - y i s - z i s) * ext (N.g i) (F i s) :=
    fun i t ht s hs => by
      rw [uIcc_of_le ht] at hs
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw0 i s).1 (hzero t ht s hs) i (Finset.mem_univ i)
      exact (sub_eq_zero.1 (abs_eq_zero.1 h1)).symm
  have hyy : EqOn (y' i) (y i) (Ici 0) := fun t ht => by
    rw [(key h i t ht).2.1, (key h' i t ht).2.1, relax, relax]
    congr 2
    exact intervalIntegral.integral_congr fun s hs => by simp only [hJJ i t ht s hs]
  refine ⟨hyy, fun t ht => ?_, fun t ht => ?_⟩
  · rw [(key h i t ht).2.2.2.1, (key h' i t ht).2.2.2.1, relax, relax]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hyy hs.1]
  · rw [(h.equations hN i).2.1 t ht, (h'.equations hN i).2.1 t ht]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact intervalIntegral.integral_congr fun s hs => by simp only [hJJ j t ht s hs]

end SIRS.InfectionResponse
