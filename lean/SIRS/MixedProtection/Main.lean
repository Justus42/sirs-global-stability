module

public import SIRS.MixedProtection.Energy

@[expose] public section

/-!
# SIRS with mixed times of protection: the proofs

`exactlyOneCourse`, `settling`, `oneEquilibrium`, `ordinaryEquations`, `shareSuffices`, `exampleInNumbers` and `exampleTheorem` prove the
statements of the same name in `Statement.lean`; `meanDurations` is in `Protection.lean`.

`share_le`, `shareSuffices_grouped`, `shareSuffices`, `exampleInNumbers` and `example₁_six` are taken from the check of the statement by
another session, `pruefungen/schutzverlauf-mischungen-lean-aussage/code/Check2.lean.txt`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.FixedProtection SIRS.ProtectionSpread SIRS.AgeStructure SIRS.InfectionAge SIRS.GammaProtection

variable {n : ℕ}

theorem Params.Valid.law_cut {P : Params n} (h : P.Valid) : ∃ C l, Law P.dens (cut P.stillProtected) P.duration C l := by
  rw [Params.cut_still]; exact h.law

theorem exactlyOneCourse : ExactlyOneCourse := by
  intro n P h lam hl J₀ hJ
  obtain ⟨C, l, L⟩ := h.law_cut
  obtain ⟨j, S, F, B, M, C', R, H, hj⟩ := past_regular L hl hJ
  have hc := isCourse R L H hj
  exact ⟨S, F, hc, fun t ht => ⟨R.S_nonneg t ht, R.S_le_one L t, R.F_nonneg H t⟩, fun S' F' h' => course_unique L hl hc h'⟩

theorem settling : Settling := by
  intro n P h lam hl hR hR10 hlong J₀ hJ hI S F hc
  obtain ⟨C, l, L⟩ := h.law_cut
  have hT := L.T_pos
  have hR0 : 0 < GammaProtection.R0 lam := one_pos.trans hR
  have hJ0 : 0 < (1 - 1 / GammaProtection.R0 lam) / P.duration := div_pos (by rw [sub_pos, div_lt_one hR0]; exact hR) hT
  refine settles_of_gap L hl hR hJ hI hc fun {j S F B M C' a s₀} Rg H ha hs₀ hS => ?_
  have hj : P.duration * (s₀ / 2 / P.duration) = s₀ / 2 := by field_simp
  have hpos : ∀ x ∈ Icc (s₀ / 2) 1, 0 < x / (1 / GammaProtection.R0 lam) := fun x hx =>
    div_pos (by linarith [hx.1]) (by positivity)
  rw [Params.cut_still] at L Rg ⊢
  refine ⟨s₀ / 2 / P.duration, by positivity, hj.le, _, ?_, fun x hx => mul_nonneg hJ0.le (gain_nonneg (hpos x hx)),
    fun x hx h0 => ?_, gap h L Rg hR hR10 hlong hs₀ hS (by positivity) hj.le⟩
  · exact continuousOn_const.mul (gain_continuousOn.comp (by fun_prop) hpos)
  · have h1 := eq_one_of_gain (hpos x hx) ((mul_eq_zero.1 h0).resolve_left hJ0.ne')
    rwa [div_eq_one_iff_eq (by positivity)] at h1

theorem oneEquilibrium : OneEquilibrium := by
  intro n P h lam hl hR R S₁ F₁
  obtain ⟨C, l, L⟩ := h.law_cut
  have hR0 : 0 < GammaProtection.R0 lam := one_pos.trans hR
  have hT := L.T_pos
  have hS : 0 < S₁ := by positivity
  have hF : 0 < F₁ := div_pos (by linarith) hT
  obtain ⟨h1, h2, -⟩ := (constant_state (S := S₁) (F := F₁) hT hR).2 ⟨rfl, rfl⟩
  exact ⟨hS, hF, fun S F => constant_state hT hR, constant_isPast L (by positivity) (by linarith),
    constant_infected L hl hR0 (by positivity), constant_course L hl h1 h2⟩

theorem exampleTheorem : ExampleTheorem := by
  intro n P h R hR τ hτ
  obtain ⟨C, l, L⟩ := h.law_cut
  exact exists_example L hR hτ

/-! ## The usual equations -/

/-- The derivative of `conv K x` wherever `x` is continuous. -/
theorem Ker.hasDerivAt {K k : ℝ → ℝ} {A : ℝ} (H : Ker K k A) {x : ℝ → ℝ} {M t : ℝ} (hx : Measurable x) (hM : ∀ s, |x s| ≤ M)
    (hc : ContinuousAt x t) : HasDerivAt (conv K x) (A * x t - conv k x t) t := by
  have hk := (conv_uc H.k_int hx hM).continuous
  have h1 : IntervalIntegrable (fun s => A * x s - conv k x s) volume (t - 1) t :=
    ((intervalIntegrable_of_bounded hx (by linarith) fun s _ => hM s).const_mul A).sub (hk.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_hasDerivAt_right h1
    ((hx.const_mul A).sub hk.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousAt_const.mul hc).sub hk.continuousAt)
  refine (h2.const_add (conv K x (t - 1))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show t - 1 < t by linarith)] with s hs
  rw [← H.balance hx hM hs.le]; ring

theorem ordinaryEquations : OrdinaryEquations := by
  intro n P h lam hl J₀ hJ S F hc y z
  obtain ⟨C, l, L⟩ := h.law_cut
  obtain ⟨j, S₁, F₁, B, M, C', R, H, hj⟩ := past_regular L hl hJ
  obtain ⟨eS, eF⟩ := course_unique L hl (isCourse R L H hj) hc
  have hκ := h.rate_pos
  have hE := expo_ker hκ
  have hL := fun i => later_ker hκ (h.ends i)
  have hLn : ∀ i w, 0 ≤ later (P.c + P.m) (P.γ i + P.m) w := fun i w =>
    indicator_nonneg (fun w hw => laterFun_nonneg (P.c + P.m) (P.γ i + P.m) hw) w
  -- the sums over all infections are convolutions
  have key : ∀ {q q' : ℝ → ℝ}, Integrable q → (∀ u < 0, q u = 0) → (∀ u, 0 ≤ u → q u = q' u) → ∀ t, 0 ≤ t →
      sumOver q' J₀ S F t = conv q j t := by
    intro q q' hq h0 he t ht
    rw [sumOver, conv_split h0 hq R.j_meas R.j_abs ht]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
      have hu' : u < 0 := hu
      simp only [he (t - u) (by linarith), hj u hu]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      simp only [he (t - s) (by linarith [hs.2]), R.j_eq s hs.1, eS hs.1, eF hs.1]
  have hy : ∀ t, 0 ≤ t → y t = conv (expo (P.c + P.m)) j t :=
    key hE.K_int hE.K_neg fun u hu => by rw [expo_eq hu]; congr 1; ring
  have hz : ∀ i t, 0 ≤ t → z i t = P.c * P.w i * conv (later (P.c + P.m) (P.γ i + P.m)) j t := fun i t ht => by
    rw [show z i t = sumOver (fun a => P.w i * P.laterProtected i a) J₀ S F t from rfl,
      key (q := fun u => P.c * P.w i * later (P.c + P.m) (P.γ i + P.m) u) ((hL i).K_int.const_mul _)
        (fun u hu => by simp only [later_neg hu, mul_zero])
        (fun u hu => by rw [Params.laterProtected_eq i hu]; ring) t ht, conv, conv, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun s => by ring)
  have hS : ∀ t, 0 ≤ t → S t = 1 - y t - ∑ i, z i t := fun t ht => by
    have h1 := R.S_eq t
    rw [Params.cut_still, conv_still h R.j_meas R.j_abs t] at h1
    rw [eS ht, h1, hy t ht, Finset.sum_congr rfl fun i _ => hz i t ht]; ring
  intro t ht
  have hnear : ∀ᶠ s in 𝓝 t, 0 ≤ s := by filter_upwards [lt_mem_nhds ht] with s hs using hs.le
  have hjc : ContinuousAt j t := by
    refine ((R.S_uc L).continuous.mul (R.F_uc H).continuous).continuousAt.congr ?_
    filter_upwards [hnear] with s hs using (R.j_eq s hs).symm
  have hjt : j t = S t * F t := by rw [R.j_eq t ht.le, eS ht.le, eF ht.le]
  have dy : HasDerivAt y (S t * F t - (P.c + P.m) * y t) t := by
    refine ((hE.hasDerivAt R.j_meas R.j_abs hjc).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hnear] with s hs using hy s hs
    · rw [hjt, hy t ht.le, one_mul, conv, conv, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun s => by ring)
  have dz : ∀ i, HasDerivAt (z i) (P.c * P.w i * y t - (P.γ i + P.m) * z i t) t := fun i => by
    refine ((((hL i).hasDerivAt R.j_meas R.j_abs hjc).const_mul (P.c * P.w i)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hnear] with s hs using hz i s hs
    · have e : conv (fun u => (P.γ i + P.m) * later (P.c + P.m) (P.γ i + P.m) u - expo (P.c + P.m) u) j t =
          (P.γ i + P.m) * conv (later (P.c + P.m) (P.γ i + P.m)) j t - conv (expo (P.c + P.m)) j t := by
        simp only [conv]
        rw [← integral_const_mul, ← integral_sub
          ((conv_integrable (hL i).K_int R.j_meas.aestronglyMeasurable R.j_abs t).const_mul _)
          (conv_integrable hE.K_int R.j_meas.aestronglyMeasurable R.j_abs t)]
        exact integral_congr_ae (ae_of_all _ fun w => by ring)
      rw [e, hy t ht.le, hz i t ht.le]; ring
  refine ⟨?_, fun i => ?_, hS t ht.le, dy, dz, ?_⟩
  · rw [hy t ht.le]; exact conv_nonneg (expo_decays hκ le_rfl).nonneg R.j_nonneg t
  · rw [hz i t ht.le]; exact mul_nonneg (h.cw_nonneg i) (conv_nonneg (hLn i) R.j_nonneg t)
  · have h1 : HasDerivAt (fun t => 1 - y t - ∑ i, z i t) (0 - (S t * F t - (P.c + P.m) * y t) -
        ∑ i, (P.c * P.w i * y t - (P.γ i + P.m) * z i t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub dy).sub (HasDerivAt.fun_sum fun i _ => dz i)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hnear] with s hs using hS s hs
    · have h2 := hS t ht.le
      simp only [Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      linear_combination P.m * h2

/-! ## The condition -/

/-- The mean duration is at least (share of all types with the smallest rate) * (their duration). -/
theorem share_le (P : Params n) (hP : P.Valid) (k : Fin n) :
    (∑ i with P.γ i = P.γ k, P.c / (P.c + P.m) * P.w i) * P.groupDuration k ≤ P.duration := by
  obtain ⟨hc, hm, hw, hs, hγ, he⟩ := hP
  have hcm : 0 < P.c + P.m := by linarith
  have hp1 : P.c / (P.c + P.m) ≤ 1 := by rw [div_le_one hcm]; linarith
  have hp0 : 0 ≤ P.c / (P.c + P.m) := by positivity
  have hW : ∑ i with P.γ i = P.γ k, P.c / (P.c + P.m) * P.w i ≤ 1 := by
    calc _ ≤ ∑ i, P.c / (P.c + P.m) * P.w i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => mul_nonneg hp0 (hw i)
      _ = P.c / (P.c + P.m) * ∑ i, P.w i := by rw [Finset.mul_sum]
      _ ≤ 1 := by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hw i]
  have h2 : (∑ i with P.γ i = P.γ k, P.c / (P.c + P.m) * P.w i) * (1 / (P.γ k + P.m)) ≤
      ∑ i, P.c / (P.c + P.m) * P.w i * (1 / (P.γ i + P.m)) := by
    rw [Finset.sum_mul]
    calc _ = ∑ i with P.γ i = P.γ k, P.c / (P.c + P.m) * P.w i * (1 / (P.γ i + P.m)) :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          mul_nonneg (mul_nonneg hp0 (hw i)) (one_div_pos.2 (he i)).le
  have hA : 0 < 1 / (P.c + P.m) := by positivity
  unfold Params.groupDuration Params.duration
  nlinarith

/-- `ShareSuffices`: all types with the smallest rate count together, for instance those protected for life
and those who have died of the disease. -/
theorem shareSuffices_grouped (P : Params n) (hP : P.Valid) (R : ℝ) (hR : 1 < R) (k : Fin n)
    (hk : ∀ i, 0 < P.w i → P.γ k ≤ P.γ i)
    (h : (R - 1) / (R + 8) ≤ ∑ i with P.γ i = P.γ k, P.c / (P.c + P.m) * P.w i) : P.LongestBounded R := by
  intro i hi
  have hs := share_le P hP k
  obtain ⟨hc, hm, hw, -, hγ, he⟩ := hP
  have hcm : 0 < P.c + P.m := by linarith
  set q := ∑ i with P.γ i = P.γ k, P.c / (P.c + P.m) * P.w i
  have hτk : 0 < P.groupDuration k := add_pos (one_div_pos.2 hcm) (one_div_pos.2 (he k))
  have hq : 0 < q := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) h
  have hT : 0 < P.duration := lt_of_lt_of_le (mul_pos hq hτk) hs
  have hτ : P.groupDuration i ≤ P.groupDuration k := by
    unfold Params.groupDuration
    have := one_div_le_one_div_of_le (he k) (add_le_add_left (hk i hi) P.m)
    linarith
  have h1 : P.groupDuration i / P.duration ≤ 1 / q := by
    rw [div_le_div_iff₀ hT hq]; nlinarith
  have h2 : 1 / q ≤ (R + 8) / (R - 1) := by
    rw [div_le_iff₀ (by linarith)] at h
    rw [div_le_div_iff₀ hq (by linarith)]; linarith
  have h3 : ((R + 8) / (R - 1) - 1) * (R - 1) = 9 := by field_simp [show R - 1 ≠ 0 by linarith]; ring
  nlinarith

theorem shareSuffices : ShareSuffices := fun _ P hP R hR k hk h => shareSuffices_grouped P hP R hR k hk h

theorem exampleInNumbers : ExampleInNumbers := by
  refine ⟨⟨by norm_num [example₁], by norm_num [example₁], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> norm_num [example₁]
  · norm_num [example₁, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [example₁]
  · intro i; fin_cases i <;> norm_num [example₁]
  · intro R h1 h5 i _
    fin_cases i <;> norm_num [example₁, Params.groupDuration, Params.duration, Fin.sum_univ_two] <;> linarith

/-- The condition is not empty: it fails for `example₁` at `R = 6`. -/
theorem example₁_six : ¬ example₁.LongestBounded 6 := by
  intro h
  have := h 0 (by norm_num [example₁])
  norm_num [example₁, Params.groupDuration, Params.duration, Fin.sum_univ_two] at this

end SIRS.MixedProtection
