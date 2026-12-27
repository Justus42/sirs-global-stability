module

public import SIRS.InfectionAge.Volterra
public import SIRS.InfectionAge.Kernel

@[expose] public section

/-!
# Every start has exactly one course

`Regular P A y z F J M`: `y`, `z`, `F` is a course, `J = (1 - y - z) * F` from time `0` on, all fractions are nonnegative, `F ≤ M`,
and all functions are regular on the whole real line. `exists_regular` constructs it, `IsCourse.eqOn` is uniqueness.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

open SIRS.AgeStructure

/-- `x` moved into `[0, M]`. -/
def clip (M x : ℝ) : ℝ := max 0 (min M x)

theorem clip_mem {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ clip M x ∧ clip M x ≤ M :=
  ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

theorem clip_eq {M x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ M) : clip M x = x := by
  rw [clip, min_eq_right h1, max_eq_right h0]

theorem clip_neg {M x : ℝ} (h : x ≤ 0) : clip M x = 0 := max_eq_left ((min_le_right _ _).trans h)

theorem clip_lip (M x y : ℝ) : |clip M x - clip M y| ≤ |x - y| := by
  have h1 := abs_max_sub_max_le_max 0 (min M x) 0 (min M y)
  have h2 := abs_min_sub_min_le_max M x M y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min M x - min M y))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h2
  exact h1.trans h2

theorem relax_sub_le_of_le {β z₀ T D : ℝ} {f f' : ℝ → ℝ} (hT : 0 ≤ T) (hβ : 0 < β)
    (hf : IntervalIntegrable f volume 0 T) (hf' : IntervalIntegrable f' volume 0 T) (hD : 0 ≤ D)
    (h : ∀ t ∈ Icc 0 T, |f t - f' t| ≤ D) : |relax β z₀ f T - relax β z₀ f' T| ≤ D / β := by
  have h1 := (relax_deriv (α := β) (y₀ := z₀) hT hf).sub (relax_deriv (α := β) (y₀ := z₀) hT hf')
  have e : β * (D / β) = D := by field_simp
  have h2 := ((AEDeriv.const (D / β) 0 T).sub h1).nonneg_of_nonneg hT (K := β) (ae_of_all _ fun t ht => by
    have := (abs_le.1 (h t ⟨ht.1.le, ht.2.le⟩)).2
    linarith) (by simp only [relax_zero]; rw [sub_self, sub_zero]; positivity)
  have h3 := ((AEDeriv.const (D / β) 0 T).add h1).nonneg_of_nonneg hT (K := β) (ae_of_all _ fun t ht => by
    have := (abs_le.1 (h t ⟨ht.1.le, ht.2.le⟩)).1
    linarith) (by simp only [relax_zero]; rw [sub_self, add_zero]; positivity)
  rw [abs_le]
  constructor <;> linarith

variable {P : Params} {A : Start}

/-- A course that is regular on the whole real line. -/
structure Regular (P : Params) (A : Start) (y z F J : ℝ → ℝ) (M : ℝ) : Prop where
  course : IsCourse P A y z F
  y_cont : Continuous y
  z_cont : Continuous z
  J_meas : Measurable J
  J_bound : ∀ t, |J t| ≤ M
  J_eq : ∀ t, 0 ≤ t → J t = (1 - y t - z t) * F t
  y_nonneg : ∀ t, 0 ≤ t → 0 ≤ y t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ z t
  S_nonneg : ∀ t, 0 ≤ t → 0 ≤ 1 - y t - z t
  F_nonneg : ∀ t, 0 ≤ t → 0 ≤ F t
  F_le : ∀ t, 0 ≤ t → F t ≤ M
  dy : ∀ T, 0 ≤ T → AEDeriv y (fun t => J t - (P.c + P.m) * y t) 0 T
  dz : ∀ T, 0 ≤ T → AEDeriv z (fun t => P.c * y t - (P.d + P.m) * z t) 0 T

/-- The force of infection by those infected after time `0` is bounded, because at most everybody is in the first stage. -/
theorem force_bound {C κ α t : ℝ} {J y : ℝ → ℝ} (H : P.Decay C κ) (ht : 0 ≤ t) (hα : 0 ≤ α)
    (hJ : IntervalIntegrable J volume 0 t) (hJ0 : ∀ s ∈ Icc 0 t, 0 ≤ J s)
    (hy : AEDeriv y (fun t => J t - α * y t) 0 t) (hy0 : ∀ s ∈ Icc 0 t, 0 ≤ y s ∧ y s ≤ 1)
    (hi : IntervalIntegrable (fun s => P.past (t - s) * J s) volume 0 t) :
    ∫ s in 0..t, P.past (t - s) * J s ≤ C * (1 + α / κ) := by
  have hκ := H.κ_pos
  have h1 := hy.sub (relax_deriv (α := κ) (y₀ := 0) ht hJ)
  have h2 := (h1.add (AEDeriv.const (α / κ) 0 t)).nonneg_of_nonneg ht (K := κ) (ae_of_all _ fun s hs => by
    obtain ⟨h3, h4⟩ := hy0 s ⟨hs.1.le, hs.2.le⟩
    have e : κ * (α / κ) = α := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h4 hα
    have h6 := mul_nonneg hκ.le h3
    linarith) (by
      rw [relax_zero, sub_zero]
      exact add_nonneg (hy0 0 ⟨le_rfl, ht⟩).1 (by positivity))
  have h3 : ∫ s in 0..t, P.past (t - s) * J s ≤ ∫ s in 0..t, C * (Real.exp (-κ * t) * (Real.exp (κ * s) * J s)) := by
    refine intervalIntegral.integral_mono_on ht hi (((exp_mul_integrable hJ).const_mul _).const_mul _) fun s hs => ?_
    have h4 := mul_le_mul_of_nonneg_right (H.le_exp (t - s) (by linarith [hs.2])) (hJ0 s hs)
    rw [show -(κ * (t - s)) = -κ * t + κ * s by ring, Real.exp_add] at h4
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
  have h4 : Real.exp (-κ * t) * ∫ s in 0..t, Real.exp (κ * s) * J s = relax κ 0 J t := by rw [relax, zero_add]
  rw [h4] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (by linarith [(hy0 t ⟨ht, le_rfl⟩).2]) H.C_nonneg)

theorem past_mul_integrable {C κ M t a b : ℝ} (H : P.Decay C κ) {J : ℝ → ℝ} (hJ : Measurable J) (hab : a ≤ b)
    (hM : ∀ s ∈ Icc a b, |J s| ≤ M) : IntervalIntegrable (fun s => P.past (t - s) * J s) volume a b := by
  refine intervalIntegrable_of_bounded ((H.measurable.comp (measurable_const.sub measurable_id)).mul hJ)
    (M := C * M) hab fun s hs => ?_
  simp only [Function.comp, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (by rw [abs_of_nonneg (H.nonneg _)]; exact H.le _) (hM s hs) (abs_nonneg _) H.C_nonneg

theorem abs_mul_sub_mul_le {a a' b b' M : ℝ} (hb : |b| ≤ M) (ha : |a'| ≤ 1) :
    |a * b - a' * b'| ≤ M * |a - a'| + |b - b'| := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left hb (abs_nonneg (a - a'))
  have h2 := mul_le_mul_of_nonneg_right ha (abs_nonneg (b - b'))
  linarith

theorem exists_regular (hP : P.Valid) (hA : A.Valid) : ∃ y z F J : ℝ → ℝ, ∃ M, Regular P A y z F J M := by
  obtain ⟨C, κ, H⟩ := hP.exists_decay
  obtain ⟨C₀, hC₀⟩ := hA.F₀_bounded
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hm := hP.m_nonneg
  have hκ := H.κ_pos
  have hC := H.C_nonneg
  set α := P.c + P.m with hα
  set β := P.d + P.m with hβ
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  set M := |C₀| + C * (1 + α / κ) with hM
  have hM0 : 0 ≤ M := by positivity
  let Y : (ℝ → ℝ) → ℝ → ℝ := fun J => relax α A.y₀ J
  let Z : (ℝ → ℝ) → ℝ → ℝ := fun J => relax β A.z₀ fun t => P.c * Y J t
  let N : (ℝ → ℝ) → ℝ → ℝ := fun J t => ∫ s, P.past (t - s) * (Ioi 0).indicator J s
  let G : (ℝ → ℝ) → ℝ → ℝ := fun J t => A.F₀ t + N J t
  let Ψ : (ℝ → ℝ) → ℝ → ℝ := fun J t => clip 1 (1 - Y J t - Z J t) * clip M (G J t)
  have hii : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → ∀ a b, IntervalIntegrable J volume a b := by
    intro J hJ hb a b
    rcases le_total a b with h | h
    · exact intervalIntegrable_of_bounded hJ h fun t _ => hb t
    · exact (intervalIntegrable_of_bounded hJ h fun t _ => hb t).symm
  have hYc : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (Y J) := fun hJ hb =>
    relax_continuous (hii hJ hb)
  have hZc : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (Z J) := fun hJ hb =>
    relax_continuous fun a b => ((hYc hJ hb).const_mul P.c).intervalIntegrable a b
  have hNc : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (N J) := fun {J} hJ hb =>
    (uniformContinuous_conv H.integrable (hJ.indicator measurableSet_Ioi).aestronglyMeasurable (M := M) fun s => by
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hs]; exact hb s
      · rw [indicator_of_notMem hs, abs_zero]; exact hM0).continuous
  have hNe : ∀ (J : ℝ → ℝ) {t : ℝ}, 0 ≤ t → N J t = ∫ s in 0..t, P.past (t - s) * J s := fun J t ht =>
    (conv_eq H.neg J ht).symm
  have hGm : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Measurable (G J) := fun hJ hb =>
    hA.F₀_measurable.add (hNc hJ hb).measurable
  have hclip : ∀ M' : ℝ, Continuous (clip M') := fun M' => by unfold clip; fun_prop
  -- the difference of two courses
  have hlip : ∀ J J' : ℝ → ℝ, Measurable J → Measurable J' → (∀ t, ‖J t‖ ≤ M) → (∀ t, ‖J' t‖ ≤ M) → ∀ t, 0 ≤ t →
      ‖Ψ J t - Ψ J' t‖ ≤ (M * (1 + P.c / β) + C) * ∫ s in 0..t, ‖J s - J' s‖ := by
    intro J J' hJ hJ' hb hb' t ht
    have hdi : ∀ a b, IntervalIntegrable (fun s => |J s - J' s|) volume a b := fun a b =>
      ((hii hJ hb a b).sub (hii hJ' hb' a b)).abs
    set I := ∫ s in 0..t, |J s - J' s| with hI
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht fun _ _ => abs_nonneg _
    have h1 : ∀ s ∈ Icc 0 t, |Y J s - Y J' s| ≤ I := fun s hs =>
      (relax_sub_le hs.1 hα0.le (hii hJ hb _ _) (hii hJ' hb' _ _)).trans
        (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ => abs_nonneg _) (hdi _ _))
    have h2 : |Z J t - Z J' t| ≤ P.c * I / β :=
      relax_sub_le_of_le ht hβ0 (((hYc hJ hb).const_mul P.c).intervalIntegrable _ _)
        (((hYc hJ' hb').const_mul P.c).intervalIntegrable _ _) (by positivity) fun s hs => by
          rw [← mul_sub, abs_mul, abs_of_pos hc]
          exact mul_le_mul_of_nonneg_left (h1 s hs) hc.le
    have h3 : |G J t - G J' t| ≤ C * I := by
      simp only [G]
      rw [add_sub_add_left_eq_sub, hNe J ht, hNe J' ht, ← intervalIntegral.integral_sub
        (past_mul_integrable H hJ ht fun s _ => hb s) (past_mul_integrable H hJ' ht fun s _ => hb' s),
        hI, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le (f := fun s => P.past (t - s) * J s - P.past (t - s) * J' s) ht
        (ae_of_all _ fun s _ => ?_) ((hdi _ _).const_mul C)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.nonneg _)]
      exact mul_le_mul_of_nonneg_right (H.le _) (abs_nonneg _)
    have h4 := clip_mem hM0 (G J t)
    have h5 := clip_mem zero_le_one (1 - Y J' t - Z J' t)
    refine (abs_mul_sub_mul_le (M := M) (by rw [abs_of_nonneg h4.1]; exact h4.2)
      (by rw [abs_of_nonneg h5.1]; exact h5.2)).trans ?_
    have h6 : |clip 1 (1 - Y J t - Z J t) - clip 1 (1 - Y J' t - Z J' t)| ≤ I + P.c * I / β := by
      refine (clip_lip _ _ _).trans ?_
      have e : 1 - Y J t - Z J t - (1 - Y J' t - Z J' t) = -(Y J t - Y J' t) - (Z J t - Z J' t) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      exact add_le_add (h1 t ⟨ht, le_rfl⟩) h2
    have h7 := (clip_lip M (G J t) (G J' t)).trans h3
    have h8 := mul_le_mul_of_nonneg_left h6 hM0
    calc _ ≤ M * (I + P.c * I / β) + C * I := add_le_add h8 h7
      _ = _ := by rw [hI]; simp only [Real.norm_eq_abs]; ring
  obtain ⟨J, hJ, hb, hfix⟩ := exists_volterra (E := ℝ) (Ψ := Ψ) (M := M) (by positivity)
    (fun J hJ hb => (((hclip 1).measurable.comp
      ((continuous_const.sub (hYc hJ hb)).sub (hZc hJ hb)).measurable)).mul ((hclip M).measurable.comp (hGm hJ hb)))
    (fun J _ _ t => by
      have h4 := clip_mem hM0 (G J t)
      have h5 := clip_mem zero_le_one (1 - Y J t - Z J t)
      rw [Real.norm_of_nonneg (mul_nonneg h5.1 h4.1)]
      exact (mul_le_of_le_one_left h4.1 h5.2).trans h4.2) hlip hM0
  -- nothing was cut off
  have hJ0 : ∀ t, 0 ≤ t → 0 ≤ J t := fun t ht => by
    rw [hfix t ht]; exact mul_nonneg (clip_mem zero_le_one _).1 (clip_mem hM0 _).1
  have hy0 : ∀ t, 0 ≤ t → 0 ≤ Y J t := fun t ht => relax_nonneg ht hA.y₀_nonneg fun s hs => hJ0 s hs.1
  have hz0 : ∀ t, 0 ≤ t → 0 ≤ Z J t := fun t ht =>
    relax_nonneg ht hA.z₀_nonneg fun s hs => mul_nonneg hc.le (hy0 s hs.1)
  have hdy : ∀ T, 0 ≤ T → AEDeriv (Y J) (fun t => J t - α * Y J t) 0 T := fun T hT => relax_deriv hT (hii hJ hb _ _)
  have hdz : ∀ T, 0 ≤ T → AEDeriv (Z J) (fun t => P.c * Y J t - β * Z J t) 0 T := fun T hT =>
    relax_deriv hT (((hYc hJ hb).const_mul P.c).intervalIntegrable _ _)
  have hS0 : ∀ t, 0 ≤ t → 0 ≤ 1 - Y J t - Z J t := fun t ht => by
    have hdS := ((AEDeriv.const 1 0 t).sub (hdy t ht)).sub (hdz t ht)
    refine AEDeriv.nonneg_of_neg (f := fun t => 1 - Y J t - Z J t) hdS ht (K := 0) (ae_of_all _ fun s hs hneg => ?_) ?_
    · have h1 : J s = 0 := by rw [hfix s hs.1.le]; simp only [Ψ]; rw [clip_neg hneg.le, zero_mul]
      have h2 := mul_nonneg hm (hy0 s hs.1.le)
      have h3 := mul_nonneg hβ0.le (hz0 s hs.1.le)
      have e : α * Y J s = P.c * Y J s + P.m * Y J s := by rw [hα]; ring
      rw [h1, e]
      linarith
    · simp only [Y, Z, relax_zero]; linarith [hA.sum_le_one]
  have hG : ∀ t, 0 ≤ t → 0 ≤ G J t ∧ G J t ≤ M := fun t ht => by
    simp only [G]
    rw [hNe J ht]
    refine ⟨add_nonneg (hA.F₀_nonneg t ht) (intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (H.nonneg _) (hJ0 s hs.1)), add_le_add ((hC₀ t ht).trans (le_abs_self _)) ?_⟩
    exact force_bound H ht hα0.le (hii hJ hb _ _) (fun s hs => hJ0 s hs.1) (hdy t ht)
      (fun s hs => ⟨hy0 s hs.1, by linarith [hS0 s hs.1, hz0 s hs.1]⟩) (past_mul_integrable H hJ ht fun s _ => hb s)
  have hJeq : ∀ t, 0 ≤ t → J t = (1 - Y J t - Z J t) * G J t := fun t ht => by
    conv_lhs => rw [hfix t ht]
    simp only [Ψ]
    rw [clip_eq (hS0 t ht) (by linarith [hy0 t ht, hz0 t ht]), clip_eq (hG t ht).1 (hG t ht).2]
  refine ⟨Y J, Z J, G J, J, M, ⟨(hYc hJ hb).continuousOn, (hZc hJ hb).continuousOn, hGm hJ hb,
    fun T => ⟨M, fun t ht => by rw [abs_of_nonneg (hG t ht.1).1]; exact (hG t ht.1).2⟩, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩, hYc hJ hb, hZc hJ hb, hJ, hb, hJeq, hy0, hz0, hS0, fun t ht => (hG t ht).1, fun t ht => (hG t ht).2,
    hdy, hdz⟩
  · have h1 := (hdy t ht).integral_eq ht
    have h2 : ∫ s in 0..t, ((1 - Y J s - Z J s) * G J s - α * Y J s) = ∫ s in 0..t, (J s - α * Y J s) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs
        simp only [hJeq s hs.1]
    rw [h2, h1]
    simp only [Y, relax_zero]; ring
  · rw [(hdz t ht).integral_eq ht]
    simp only [Z, relax_zero]; ring
  · simp only [G]
    rw [hNe J ht, H.past_integral _ ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have := hJeq s hs.1
    simp only [G] at this
    rw [← this]

/-- Uniqueness. -/
theorem IsCourse.eqOn (hP : P.Valid) {y z F y' z' F' : ℝ → ℝ} (h : IsCourse P A y z F) (h' : IsCourse P A y' z' F') :
    EqOn y' y (Ici 0) ∧ EqOn z' z (Ici 0) ∧ EqOn F' F (Ici 0) := by
  obtain ⟨C, κ, H⟩ := hP.exists_decay
  have hc := hP.c_pos
  have hC := H.C_nonneg
  have hα0 : 0 < P.c + P.m := by have := hP.m_nonneg; positivity
  have hβ0 : 0 < P.d + P.m := by have := hP.m_nonneg; have := hP.d_pos; positivity
  -- facts about one course
  have key : ∀ {y z F : ℝ → ℝ}, IsCourse P A y z F → ∀ T, 0 ≤ T →
      IntervalIntegrable (fun s => (1 - y s - z s) * F s) volume 0 T ∧
      y T = relax (P.c + P.m) A.y₀ (fun s => (1 - y s - z s) * F s) T ∧
      IntervalIntegrable (fun s => P.c * y s) volume 0 T ∧ z T = relax (P.d + P.m) A.z₀ (fun s => P.c * y s) T ∧
      ∃ B ≥ 0, ∀ s ∈ Icc 0 T, |1 - y s - z s| ≤ B := by
    intro y z F h T hT
    have hsub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
    have hy := h.y_continuous.mono hsub
    have hz := h.z_continuous.mono hsub
    obtain ⟨B, hB⟩ := h.F_bounded T
    have hF : IntervalIntegrable F volume 0 T := intervalIntegrable_of_bounded h.F_measurable hT hB
    have hJ : IntervalIntegrable (fun s => (1 - y s - z s) * F s) volume 0 T :=
      hF.continuousOn_mul ((continuousOn_const.sub hy).sub hz)
    have hy1 : IntervalIntegrable (fun s => (P.c + P.m) * y s) volume 0 T :=
      (hy.intervalIntegrable).const_mul _
    have hy2 : IntervalIntegrable (fun s => P.c * y s) volume 0 T := (hy.intervalIntegrable).const_mul _
    have hz1 : IntervalIntegrable (fun s => (P.d + P.m) * z s) volume 0 T := (hz.intervalIntegrable).const_mul _
    refine ⟨hJ, eq_relax hT hJ ?_ ?_, hy2, eq_relax hT hy2 ?_ ?_, ?_⟩
    · refine (((AEDeriv.const A.y₀ 0 T).add (AEDeriv.integral (hJ.sub hy1) hT)).congr_fun hT fun t ht =>
        (h.y_eq t ht.1).symm).congr_deriv fun t => by simp
    · simpa using h.y_eq 0 le_rfl
    · refine (((AEDeriv.const A.z₀ 0 T).add (AEDeriv.integral (hy2.sub hz1) hT)).congr_fun hT fun t ht =>
        (h.z_eq t ht.1).symm).congr_deriv fun t => by simp
    · simpa using h.z_eq 0 le_rfl
    · rw [uIcc_of_le hT] at hy hz
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_const (c := (1 : ℝ))).sub hy |>.sub hz)
      exact ⟨max B 0, le_max_right _ _, fun s hs => (hB s hs).trans (le_max_left _ _)⟩
  have hzero : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T, |(1 - y t - z t) * F t - (1 - y' t - z' t) * F' t| = 0 := by
    intro T hT
    obtain ⟨hJ, -, -, -, -⟩ := key h T hT
    obtain ⟨hJ', -, -, -, B', hB'0, hB'⟩ := key h' T hT
    obtain ⟨B, hB⟩ := h.F_bounded T
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
    have hdi := (hJ.sub hJ').abs
    refine fun t ht => eq_zero_of_le_integral (w := fun t => |(1 - y t - z t) * F t - (1 - y' t - z' t) * F' t|)
      (L := B * (1 + P.c / (P.d + P.m)) + B' * C) hdi (fun _ _ => abs_nonneg _) (fun t ht => ?_) ht
    set I := ∫ s in 0..t, |(1 - y s - z s) * F s - (1 - y' s - z' s) * F' s| with hI
    have hdt : IntervalIntegrable (fun s => |(1 - y s - z s) * F s - (1 - y' s - z' s) * F' s|) volume 0 t :=
      hdi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _
    have h1 : ∀ s ∈ Icc 0 t, |y s - y' s| ≤ I := fun s hs => by
      obtain ⟨i1, e1, -⟩ := key h s hs.1
      obtain ⟨i2, e2, -⟩ := key h' s hs.1
      rw [e1, e2]
      exact (relax_sub_le hs.1 hα0.le i1 i2).trans
        (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ => abs_nonneg _) hdt)
    obtain ⟨j1, -, i1, e1, -⟩ := key h t ht.1
    obtain ⟨j2, -, i2, e2, -⟩ := key h' t ht.1
    have h2 : |z t - z' t| ≤ P.c * I / (P.d + P.m) := by
      rw [e1, e2]
      refine relax_sub_le_of_le ht.1 hβ0 i1 i2 (by positivity) fun s hs => ?_
      rw [← mul_sub, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (h1 s hs) hc.le
    have hmul : ∀ {J : ℝ → ℝ}, IntervalIntegrable J volume 0 t →
        IntervalIntegrable (fun s => P.past (t - s) * J s) volume 0 t := fun hJ => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hJ ⊢
      exact hJ.bdd_mul (c := C) (H.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun s => by
          change ‖P.past (t - s)‖ ≤ C
          rw [Real.norm_of_nonneg (H.nonneg _)]; exact H.le _)
    have h3 : |F t - F' t| ≤ C * I := by
      rw [h.F_eq t ht.1, h'.F_eq t ht.1, add_sub_add_left_eq_sub, H.past_integral _ ht.1, H.past_integral _ ht.1,
        ← intervalIntegral.integral_sub (hmul j1) (hmul j2), hI, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le (f := fun s => P.past (t - s) * ((1 - y s - z s) * F s) -
        P.past (t - s) * ((1 - y' s - z' s) * F' s)) ht.1 (ae_of_all _ fun s _ => ?_) (hdt.const_mul C)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.nonneg _)]
      exact mul_le_mul_of_nonneg_right (H.le _) (abs_nonneg _)
    have e : (1 - y t - z t) * F t - (1 - y' t - z' t) * F' t =
        (-(y t - y' t) - (z t - z' t)) * F t + (1 - y' t - z' t) * (F t - F' t) := by ring
    have h4 : |-(y t - y' t) - (z t - z' t)| ≤ I + P.c * I / (P.d + P.m) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      exact add_le_add (h1 t ⟨ht.1, le_rfl⟩) h2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ (I + P.c * I / (P.d + P.m)) * B + B' * (C * I) :=
          add_le_add (mul_le_mul h4 (hB t ht) (abs_nonneg _) (by positivity))
            (mul_le_mul (hB' t ht) h3 (abs_nonneg _) hB'0)
      _ = _ := by ring
  have hJJ : ∀ t, 0 ≤ t → ∀ s ∈ uIcc 0 t, (1 - y' s - z' s) * F' s = (1 - y s - z s) * F s := fun t ht s hs => by
    rw [uIcc_of_le ht] at hs
    exact (sub_eq_zero.1 (abs_eq_zero.1 (hzero t ht s hs))).symm
  have hyy : EqOn y' y (Ici 0) := fun t ht => by
    rw [(key h t ht).2.1, (key h' t ht).2.1, relax, relax]
    congr 2
    exact intervalIntegral.integral_congr fun s hs => by simp only [hJJ t ht s hs]
  refine ⟨hyy, fun t ht => ?_, fun t ht => ?_⟩
  · rw [(key h t ht).2.2.2.1, (key h' t ht).2.2.2.1, relax, relax]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hyy hs.1]
  · rw [h.F_eq t ht, h'.F_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun s hs => by simp only [hJJ t ht s hs]

end SIRS.InfectionAge
